import CompCert4Lean.Allocator.Complete.FixedKinds
import CompCert4Lean.Allocator.Complete.XTLBuildWF
import CompCert4Lean.Allocator.Complete.BuiltinFacts
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.MoveSideProof

/-!
# No non-entry instruction mentions an incoming-slot variable (I-b)

Variables fixed to `Incoming` slots are made only by the final `fixedPairs (loc_parameters …)` of
`buildXTL`, after its block loop; every variable of a loop-built block is older and fixed only to
a register or an `Outgoing` slot (`buildXTL_noInc`). Dead-code elimination keeps a subset of each
instruction's variables (`eliminateInstruction_vars`), and spill rounds add only unfixed
variables (`insertSpills_varsG`, through `SpillTraversal.insertSpills_runs`), so the final
function of a trace has `MoveSideProof.IncomingFacts` (`incomingFacts`).
-/

namespace CompCert4Lean.Allocator.Complete.IncomingProof
open CompCert4Lean.Allocator.Complete XTLFixed FixedKinds SpillPreserve
open Common.AST Backend Backend.Locations X86.Machregs Lib.Maps

def NonInc (l : loc) : Prop := ∀ o ty, l ≠ .S .Incoming o ty

/-- No variable of `v` is fixed to an incoming slot. -/
def NI (v : Array Variable) : Prop := ∀ i l, fixedAt v i = some l → NonInc l

def JI (s : BuildState) : Prop := BInv s ∧ NI s.variables

theorem ni_push {v : Array Variable} (h : NI v) (x : Variable) (hx : ∀ l, x.fixed = some l → NonInc l) :
    NI (v.push x) := by
  intro i l hi
  by_cases hlt : i < v.size
  · rw [fixedAt_push_lt hlt] at hi; exact h i l hi
  · have hle := fixedAt_lt hi
    simp at hle
    have : i = v.size := by omega
    subst this
    rw [fixedAt_push_size] at hi
    exact hx l hi

theorem pres_fixedI (l : loc) (hl : NonInc l) : Pres JI (fixed l) := by
  unfold Pres
  intro s hs a s' h
  refine ⟨?_, ?_⟩
  · have := pres_fixed l; unfold Pres at this; exact this s hs.1 a s' h
  · rcases fixed_vars l s hs.1 h with h1 | h1 <;> rw [h1]
    · exact hs.2
    · exact ni_push hs.2 _ (fun l' he => by cases he; exact hl)

theorem pres_freshI (t : typ) : Pres JI (fresh t) := by
  have hb := pres_fresh t
  unfold Pres at hb ⊢
  intro s hs a s' h
  refine ⟨hb s hs.1 a s' h, ?_⟩
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact ni_push hs.2 _ (fun l he => by cases he)

theorem pres_fixedPairsI (L : List (rpair loc)) (hL : ∀ l, .One l ∈ L → NonInc l) :
    Pres JI (fixedPairs L) := by
  unfold fixedPairs
  suffices ∀ L' : List (rpair loc), (∀ p ∈ L', p ∈ L) → Pres JI (L'.mapM fun
      | .One location => fixed location
      | .Twolong _ _ => throw "split-long calling convention is outside the x86-64 profile") from
    this L (fun _ h => h)
  intro L' hsub
  induction L' with
  | nil => simpa [List.mapM_nil] using pres_pure JI ([] : List Nat)
  | cons p L' ih =>
      rw [List.mapM_cons]
      refine pres_bind ?_ fun b => pres_bind (ih fun q hq => hsub q (.tail _ hq)) fun _ => pres_pure _ _
      split
      · exact pres_fixedI _ (hL _ (hsub _ (.head _)))
      · exact pres_throw _ _

theorem pres_resultLocationI (sg : signature) : Pres JI (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pres_parallelI (a b : List Nat) : Pres JI (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres JI (match a, b with
      | [], [] => pure []
      | [_], [_] => liftM (moveList a b)
      | _, _ => do
        let x ← fresh Tint
        let y ← fresh Tfloat
        pure [XInstruction.parmove a b x y] : BuildM (List XInstruction)) := by
    intro _
    split
    · exact pres_pure _ _
    · exact pres_monadLift _ _
    · exact pres_bind (pres_freshI _) fun _ => pres_bind (pres_freshI _) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

theorem arguments_nonInc (cfg : Config.CompilerConfig) (sg : signature) :
    ∀ l, .One l ∈ X86.Conventions1.loc_arguments cfg sg → NonInc l := by
  intro l hl o ty he
  have := X86.Conventions1.loc_arguments_acceptable cfg sg _ hl
  subst he
  exact this

theorem pres_makeBlockI cfg sg types ranges info ins :
    Pres JI (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  repeat (first
    | (intro _)
    | (dsimp only)
    | with_reducible apply pres_freshI
    | (with_reducible apply pres_fixedPairsI; apply arguments_nonInc)
    | with_reducible apply pres_resultLocationI
    | with_reducible apply pres_parallelI
    | with_reducible apply pres_monadLift
    | with_reducible apply pres_lift
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_bind
    | with_reducible apply pres_ite
    | split)


def NotInc (V : Array Variable) (v : Nat) : Prop := ∀ ofs ty, fixedAt V v ≠ some (.S .Incoming ofs ty)

theorem run_bind_ok {σ α β : Type} {m : StateT σ (Except String) α} {k : α → StateT σ (Except String) β}
    {s : σ} {b : β} {s' : σ} (h : (m >>= k).run s = .ok (b, s')) :
    ∃ a s1, m.run s = .ok (a, s1) ∧ (k a).run s1 = .ok (b, s') := by
  simp only [StateT.run_bind] at h
  cases hr : m.run s with
  | error e => rw [hr] at h; cases h
  | ok r => rw [hr] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem pres_of_run {σ α : Type} {I : σ → Prop} {m : StateT σ (Except String) α} {s : σ} {a : α}
    {s' : σ} (h : m.run s = .ok (a, s')) (hs : I s) (hp : Pres I m) : I s' := by
  rw [pres_unfold] at hp; exact hp s hs a s' h

theorem fixedAt_extends {a b : Array Variable} (h : Extends a b) {v : Nat} (hv : v < a.size) :
    fixedAt b v = fixedAt a v := by
  unfold fixedAt; rw [h.2 v hv]

theorem buildXTL_noInc {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {X : XFunction} (hwt : RTLtyping.wt_function cfg source types)
    (h : buildXTL cfg source types = .ok X) :
    ∀ k b, X.blocks[k]? = some b → k ≠ X.entry → ∀ x ∈ b.instructions, ∀ v ∈ instrVars x,
      NotInc X.variables v := by
  have hclosed := cfgClosed_of_wt cfg source types hwt
  obtain ⟨entryIndex, hsplit⟩ := splitLiveRanges_eq source types hclosed
  have hfacts := splitRanges_spec source types (PTree.elements source.fn_code).toArray
    (compactIndices (PTree.elements source.fn_code).toArray) entryIndex
  have hwtI := instruction_wt cfg source types hwt
  have hV := splitLiveRanges_ext hsplit
  unfold buildXTL at h
  rw [hsplit] at h
  simp only [bind, Except.bind] at h
  generalize hI : (PTree.elements source.fn_code).toArray = instructions at hfacts hwtI h hV
  generalize hR : (splitRanges source types instructions (compactIndices instructions) entryIndex) = split
    at hfacts h hV
  obtain ⟨ranges, parameters⟩ := split
  simp only at hfacts h hV
  split at h
  · cases h
  rename_i a hx
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hx
  obtain ⟨blocks1, s1, hloop, hrest⟩ := run_bind_ok hx
  have hs0 : BuildAt ranges.variables
      { variables := ranges.variables, fixedLocations := some fixedMachineLocations } :=
    ⟨⟨fun locations h pair hpair => by
      cases h; exact Nat.lt_of_lt_of_le (fixedMachineLocations_bound pair hpair) hfacts.ok.machine,
      hfacts.ok.machine⟩, Extends.refl _⟩
  have hsize : [:instructions.size].size = instructions.size := by
    simp [Std.Legacy.Range.size]
  have hL : LoopInv ranges instructions.size blocks1 s1 := by
    refine Outcome.of_ok (allowed := []) (Q := fun (r : Array XBlock × BuildState) => LoopInv ranges instructions.size r.1 r.2)
      ((SOutcome.mono (P' := fun s => s = BuildState.mk ranges.variables (some fixedMachineLocations))
        (SOutcome.forIn'_range' (LoopInv ranges) [:instructions.size].size 0 #[] _ ?_)
        (fun s h => h ▸ ⟨hs0, rfl, by simp⟩) (fun _ h => h) (fun _ _ h => by
          rw [Nat.zero_add, hsize] at h; exact h)) _ rfl) hloop
    intro i hi b
    have hi' : i < instructions.size := by
      simp only [List.mem_range'] at hi; simp [Std.Legacy.Range.size] at hi; omega
    refine SOutcome.of_forall fun s hs => ?_
    have hfact := hfacts.facts i hi'
    refine SOutcome.bind (SOutcome.mono (makeBlock_spec cfg source types ranges (entryOf ranges i)
      instructions[i].2 hfacts.ok (hfacts.ok.entryOf i)
      (fun r hr => hfacts.uses i _ (hfact.1 r hr)) (fun r hr => hfact.2.1 r hr) (hwtI i (hI ▸ hi'))
      s.variables hs.1.2) (fun _ h => h ▸ hs.1.self) (fun _ h => h) fun _ _ h => h) fun code => ?_
    refine SOutcome.pure fun s' h => ⟨_, rfl, h.1.mono hs.1.2, by simp [hs.2.1], fun k hk => ?_⟩
    rw [Array.getElem_push]
    split
    · rename_i hk'
      obtain ⟨h1, h2, h3⟩ := hs.2.2 k hk'
      exact ⟨h1, h2, h3.mono h.1.2⟩
    · rename_i hk'
      have := hs.2.1
      have : k = i := by simp at hk; omega
      subst this
      exact ⟨rfl, rfl, h.2⟩
  have hJ0 : JI { variables := ranges.variables, fixedLocations := some fixedMachineLocations } := by
    refine ⟨binv_init hV, ?_⟩
    intro i l hi
    rw [fixedAt_ext hV, fixedAt_initialVars] at hi
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hi
    intro o ty he; cases he
  have hJ1 : JI s1 := pres_of_run hloop hJ0
    (pres_forIn' _ _ _ fun _ _ _ => pres_bind (pres_makeBlockI ..) fun _ => pres_pure _ _)
  obtain ⟨locs, hfl, -⟩ := hJ1.1
  have hE : Extends s1.variables st.variables := by
    refine (pres_of_run hrest ⟨⟨locs, hfl⟩, Extends.refl _⟩ ?_ : BuiltinFacts.PreI s1.variables st).2
    split
    · exact pres_bind (BuiltinFacts.pre_fixedPairs _ _) fun _ =>
        pres_bind (BuiltinFacts.pre_parallel _ _ _) fun _ => pres_pure _ _
    · exact pres_throw _ _
  split at hrest
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, Except.bind, bind] at hrest
  obtain ⟨_, s2, -, hrest⟩ := run_bind_ok hrest
  obtain ⟨_, s3, -, hrest⟩ := run_bind_ok hrest
  simp only [StateT.run_pure, Except.ok.injEq, Prod.mk.injEq] at hrest
  obtain ⟨rfl, rfl⟩ := hrest
  intro k b hk hke x hx v hv
  obtain ⟨hL1, hL2, hL3⟩ := hL
  simp only [Array.size_push, Array.size_modify, Nat.add_sub_cancel] at hke hk ⊢
  have hkl : k < blocks1.size := by
    have := (Array.getElem?_eq_some_iff.mp hk).1
    simp at this; omega
  rw [Array.getElem?_push_lt (by simpa using hkl), Option.some.injEq, Array.getElem_modify] at hk
  have hb1 : ∃ b1, blocks1[k]? = some b1 ∧ b.instructions = b1.instructions := by
    rw [Array.getElem?_eq_getElem hkl]
    split at hk <;> (subst hk; exact ⟨_, rfl, rfl⟩)
  obtain ⟨b1, hb1, hins⟩ := hb1
  rw [Array.getElem?_eq_getElem hkl] at hb1; cases hb1
  have hwf := (hL3 k hkl).2.2 x (hins ▸ hx)
  have hvlt : v < s1.variables.size := hwf.1.1 v hv
  intro ofs ty hfix
  rw [fixedAt_extends hE hvlt] at hfix
  exact hJ1.2 v _ hfix ofs ty rfl



theorem eliminateInstruction_vars (F : XFunction) (x : XInstruction) (after : IndexSet) :
    ∀ y ∈ eliminateInstruction F x after, ∀ v ∈ instrVars y, v ∈ instrVars x := by
  cases x
  case parmove ss ds t1 t2 =>
    have hp : ∀ p ∈ (ss.zip ds).filter (fun (pair : Nat × Nat) =>
        after.contains pair.2 || fixedStack F pair.1), p.1 ∈ ss ∧ p.2 ∈ ds := by
      intro p hp
      exact List.of_mem_zip (List.mem_filter.mp hp).1
    simp only [eliminateInstruction]
    split
    · intro y hy; cases hy
    · rename_i a b hab
      have := hp (a, b) (by rw [hab]; exact List.mem_cons_self)
      intro y hy v hv
      simp only [List.mem_singleton] at hy; subst hy
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [instrVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hv with rfl | rfl
      · exact .inl (.inl this.1)
      · exact .inl (.inr this.2)
    · intro y hy v hv
      simp only [List.mem_singleton] at hy; subst hy
      simp only [instrVars, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hv ⊢
      rcases hv with (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩) | rfl | rfl
      · exact .inl (.inl (hp p hp').1)
      · exact .inl (.inr (hp p hp').2)
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      simp only [eliminateInstruction]
      intro y hy v hv
      simp only [List.mem_singleton] at hy; subst hy
      simp only [instrVars, List.mem_append] at hv ⊢
      rcases hv with hv | hv
      · obtain ⟨a, ha, hva⟩ := NoFP0.mem_params_args hv
        exact .inl (NoFP0.mem_params_args' (NoFP0.keepDebug_sub _ _ _ a ha) hva)
      · exact .inr hv
    all_goals (simp only [eliminateInstruction]; intro y hy v hv; simp at hy; subst hy; exact hv)
  all_goals simp only [eliminateInstruction]
  all_goals first
    | (intro y hy v hv; simp at hy; subst hy; exact hv)
    | (split
       · intro y hy v hv; simp at hy; subst hy; exact hv
       · intro y hy; cases hy)


/-! ## Spill rounds: a variable predicate closed under fresh variables -/

section
variable (G : Nat → Prop) (N : Nat) (Q : XInstruction → Prop)

/-- The spill state: at least `N` variables, every remembered temporary satisfies `G`, and the
emitted code satisfies `Q`. -/
def KS (s : SpillState) : Prop :=
  N ≤ s.variables.size ∧ (∀ e ∈ s.equations, G e.temporary) ∧ CodeP Q s

/-- A run from `KS` keeps `KS` and returns a value satisfying `R`. -/
def PR {α : Type} (m : SpillM α) (R : α → Prop) : Prop :=
  ∀ s, KS G N Q s → ∀ a s', m.run s = .ok (a, s') → KS G N Q s' ∧ R a

variable {G N Q}

theorem PR.pure {α : Type} {R : α → Prop} {a : α} (h : R a) : PR G N Q (pure a : SpillM α) R := by
  intro s hs b s' hr
  simp only [StateT.run_pure] at hr
  cases hr; exact ⟨hs, h⟩

theorem PR.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {R1 : α → Prop} {R : β → Prop}
    (hm : PR G N Q m R1) (hk : ∀ a, R1 a → PR G N Q (k a) R) : PR G N Q (m >>= k) R := by
  intro s hs b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
      rw [hr] at h
      obtain ⟨h1, h2⟩ := hm s hs r.1 r.2 hr
      exact hk r.1 h2 r.2 h1 b s' h

theorem PR.seq {β : Type} {m : SpillM PUnit} {k : SpillM β} {R : β → Prop}
    (hm : PR G N Q m (fun _ => True)) (hk : PR G N Q k R) : PR G N Q (m >>= fun _ => k) R :=
  hm.bind fun _ _ => hk

theorem PR.mono {α : Type} {m : SpillM α} {R R' : α → Prop} (h : PR G N Q m R)
    (hr : ∀ a, R a → R' a) : PR G N Q m R' := fun s hs a s' hrun =>
  ⟨(h s hs a s' hrun).1, hr a (h s hs a s' hrun).2⟩

theorem PR.throw {α : Type} (msg : String) (R : α → Prop) : PR G N Q (throw msg : SpillM α) R := by
  intro s _ a s' h; cases h

theorem PR.map {α β : Type} {m : SpillM α} {R : α → Prop} (g : α → β) (h : PR G N Q m R) :
    PR G N Q (g <$> m) (fun b => ∃ a, R a ∧ b = g a) := by
  intro s hs b s' hr
  simp only [Functor.map, StateT.map, StateT.run] at hr
  cases hp : m s with
  | error e => rw [hp] at hr; cases hr
  | ok p =>
    rw [hp] at hr
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨(h s hs p.1 p.2 hp).1, p.1, (h s hs p.1 p.2 hp).2, rfl⟩

theorem PR.modify (f : SpillState → SpillState) (hf : ∀ s, KS G N Q s → KS G N Q (f s)) :
    PR G N Q (modify f : SpillM Unit) (fun _ => True) := by
  intro s hs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Pure.pure,
    Except.pure, Except.ok.injEq] at h
  cases h; exact ⟨hf s hs, trivial⟩

theorem PR.get : PR G N Q (get : SpillM SpillState) (fun s => KS G N Q s) := by
  intro s hs a s' h
  simp only [MonadState.get, getThe, MonadStateOf.get, StateT.get, StateT.run, Pure.pure,
    Except.pure, Except.ok.injEq] at h
  cases h; exact ⟨hs, hs⟩

theorem pr_trim (n m : Nat) :
    PR G N Q (modify fun state => { state with equations := trimEquations n m state.equations } :
      SpillM Unit) (fun _ => True) :=
  PR.modify _ fun s hs => ⟨hs.1, fun e he => by
    obtain ⟨e0, h0, -, h2⟩ := NoFP0.trim_sub n m _ e he
    rw [h2]; exact hs.2.1 e0 h0, hs.2.2⟩

theorem pr_clear :
    PR G N Q (modify fun state => { state with equations := [] } : SpillM Unit) (fun _ => True) :=
  PR.modify _ fun s hs => ⟨hs.1, fun e he => (by cases he), hs.2.2⟩

theorem pr_killValue (v : Nat) : PR G N Q (killValue v) (fun _ => True) :=
  PR.modify _ fun s hs => ⟨hs.1, fun e he => hs.2.1 e (List.mem_filter.mp he).1, hs.2.2⟩

theorem pr_rememberValue {v t : Nat} (ht : G t) : PR G N Q (rememberValue v t) (fun _ => True) :=
  PR.modify _ fun s hs => ⟨hs.1, fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ht
    · exact hs.2.1 e he, hs.2.2⟩

theorem pr_emitSpill {y : XInstruction} (hy : Q y) : PR G N Q (emitSpill y) (fun _ => True) :=
  PR.modify _ fun s hs => ⟨hs.1, hs.2.1, fun z hz => by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hs.2.2 z hz
    · exact hy⟩

theorem pr_forM_kill : ∀ l : List Nat, PR G N Q (l.forM killValue) (fun _ => True)
  | [] => PR.pure trivial
  | v :: l => PR.seq (pr_killValue v) (pr_forM_kill l)

theorem pr_forM_emit : ∀ l : List XInstruction, (∀ y ∈ l, Q y) →
    PR G N Q (l.forM emitSpill) (fun _ => True)
  | [], _ => PR.pure trivial
  | y :: l, h => PR.seq (pr_emitSpill (h y List.mem_cons_self))
      (pr_forM_emit l fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem pr_spillTemporary (hG : ∀ v, N ≤ v → G v) (v : Nat) :
    PR G N Q (spillTemporary v) G := by
  intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, Pure.pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨by have := hs.1; simp; omega, hs.2.1, hs.2.2⟩, hG _ hs.1⟩

end


section
variable {G : Nat → Prop} {N : Nat} {Q : XInstruction → Prop}

theorem pr_reloadValue (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (v : Nat)
    (hq : ∀ t, G t → Q (.reload v t)) :
    PR G N Q (reloadValue sp v) (fun r => (G v → G r) ∧ (sp.contains v = true → G r)) := by
  unfold reloadValue
  split
  · rename_i hc
    exact PR.pure ⟨id, fun h => by simp [h] at hc⟩
  · refine PR.get.bind fun st hst => ?_
    split
    · rename_i e he
      refine PR.seq (PR.modify _ fun s hs => ⟨hs.1, hs.2.1, hs.2.2⟩) (PR.pure ?_)
      have := hst.2.1 e (List.mem_of_find?_eq_some he)
      exact ⟨fun _ => this, fun _ => this⟩
    · exact (pr_spillTemporary hG v).bind fun t ht =>
        PR.seq (pr_emitSpill (hq t ht)) (PR.seq (pr_rememberValue ht) (PR.pure ⟨fun _ => ht, fun _ => ht⟩))

theorem pr_reloads (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) :
    ∀ (l : List Nat), (∀ v ∈ l, ∀ t, G t → Q (.reload v t)) →
      PR G N Q (l.mapM (reloadValue sp)) (fun rs => (∀ v ∈ l, G v) → ∀ r ∈ rs, G r)
  | [], _ => by
      rw [List.mapM_nil]; exact PR.pure fun _ r hr => by cases hr
  | v :: l, hq => by
      rw [List.mapM_cons]
      refine (pr_reloadValue hG sp v (hq v List.mem_cons_self)).bind fun r hr =>
        (pr_reloads hG sp l fun w hw => hq w (List.mem_cons_of_mem _ hw)).bind fun rs hrs =>
          PR.pure fun hall y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hr.1 (hall v List.mem_cons_self)
      · exact hrs (fun w hw => hall w (List.mem_cons_of_mem _ hw)) y hy

theorem pr_saveValue (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (v : Nat) :
    PR G N Q (saveValue sp v)
      (fun p => (G v → G p.1) ∧ ∀ y ∈ p.2, ∃ t, G t ∧ y = .spill t v) := by
  unfold saveValue
  refine PR.seq (pr_killValue v) ?_
  split
  · exact PR.pure ⟨id, fun y hy => by cases hy⟩
  · exact (pr_spillTemporary hG v).bind fun t ht => PR.seq (pr_rememberValue ht)
      (PR.pure ⟨fun _ => ht, fun y hy => by simp at hy; exact ⟨t, ht, hy⟩⟩)

theorem pr_reloadBuiltin (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) :
    ∀ a : builtin_arg Nat, (∀ v ∈ params_of_builtin_arg a, ∀ t, G t → Q (.reload v t)) →
      PR G N Q (reloadBuiltin sp a)
        (fun a' => (∀ v ∈ params_of_builtin_arg a, G v) → ∀ v ∈ params_of_builtin_arg a', G v)
  | .BA x, hq => by
      unfold reloadBuiltin
      exact (pr_reloadValue hG sp x (hq x (by simp [params_of_builtin_arg]))).bind fun r hr =>
        PR.pure fun h v hv => by
          simp [params_of_builtin_arg] at hv h; subst hv; exact hr.1 h
  | .BA_splitlong h l, hq => by
      unfold reloadBuiltin
      refine (pr_reloadBuiltin hG sp h fun v hv => hq v (by simp [params_of_builtin_arg, hv])).bind
        fun h' hh => (pr_reloadBuiltin hG sp l fun v hv => hq v (by simp [params_of_builtin_arg, hv])).bind
        fun l' hl => PR.pure fun hall v hv => ?_
      simp only [params_of_builtin_arg, List.mem_append] at hv hall
      rcases hv with hv | hv
      · exact hh (fun w hw => hall w (.inl hw)) v hv
      · exact hl (fun w hw => hall w (.inr hw)) v hv
  | .BA_addptr h l, hq => by
      unfold reloadBuiltin
      refine (pr_reloadBuiltin hG sp h fun v hv => hq v (by simp [params_of_builtin_arg, hv])).bind
        fun h' hh => (pr_reloadBuiltin hG sp l fun v hv => hq v (by simp [params_of_builtin_arg, hv])).bind
        fun l' hl => PR.pure fun hall v hv => ?_
      simp only [params_of_builtin_arg, List.mem_append] at hv hall
      rcases hv with hv | hv
      · exact hh (fun w hw => hall w (.inl hw)) v hv
      · exact hl (fun w hw => hall w (.inr hw)) v hv
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack _ _, _
  | .BA_addrstack _, _ | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ => by
      unfold reloadBuiltin; exact PR.pure fun h => h

theorem pr_reloadBuiltins (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) :
    ∀ (l : List (builtin_arg Nat)), (∀ v ∈ params_of_builtin_args l, ∀ t, G t → Q (.reload v t)) →
      PR G N Q (l.mapM (reloadBuiltin sp))
        (fun l' => (∀ v ∈ params_of_builtin_args l, G v) → ∀ v ∈ params_of_builtin_args l', G v)
  | [], _ => by
      rw [List.mapM_nil]; exact PR.pure fun h => h
  | a :: l, hq => by
      rw [List.mapM_cons]
      have hpa : ∀ v, v ∈ params_of_builtin_args (a :: l) ↔
          v ∈ params_of_builtin_arg a ∨ v ∈ params_of_builtin_args l := by
        intro v; rw [NoFP0.params_args_cons]; simp
      refine (pr_reloadBuiltin hG sp a fun v hv => hq v ((hpa v).2 (.inl hv))).bind fun a' ha =>
        (pr_reloadBuiltins hG sp l fun v hv => hq v ((hpa v).2 (.inr hv))).bind fun l' hl =>
          PR.pure fun hall v hv => ?_
      rw [NoFP0.params_args_cons, List.mem_append] at hv
      rcases hv with hv | hv
      · exact ha (fun w hw => hall w ((hpa w).2 (.inl hw))) v hv
      · exact hl (fun w hw => hall w ((hpa w).2 (.inr hw))) v hv

end

section
variable {G : Nat → Prop} {N : Nat} {Q : XInstruction → Prop}

theorem pr_saveBuiltin (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) :
    ∀ r : builtin_res Nat, PR G N Q (saveBuiltin sp r)
      (fun p => ((∀ v ∈ params_of_builtin_res r, G v) → ∀ v ∈ params_of_builtin_res p.1, G v) ∧
        ∀ y ∈ p.2, ∃ t u, G t ∧ u ∈ params_of_builtin_res r ∧ y = .spill t u)
  | .BR x => by
      unfold saveBuiltin
      exact (pr_saveValue hG sp x).bind fun p hp => PR.pure ⟨fun h v hv => by
          simp [params_of_builtin_res] at hv h; subst hv; exact hp.1 h,
        fun y hy => by
          obtain ⟨t, ht, rfl⟩ := hp.2 y hy
          exact ⟨t, x, ht, by simp [params_of_builtin_res], rfl⟩⟩
  | .BR_none => by
      unfold saveBuiltin; exact PR.pure ⟨fun h => h, fun y hy => by cases hy⟩
  | .BR_splitlong h l => by
      unfold saveBuiltin
      refine (pr_saveBuiltin hG sp h).bind fun p hp => (pr_saveBuiltin hG sp l).bind fun q hq =>
        PR.pure ⟨fun hall v hv => ?_, fun y hy => ?_⟩
      · simp only [params_of_builtin_res, List.mem_append] at hv hall
        rcases hv with hv | hv
        · exact hp.1 (fun w hw => hall w (.inl hw)) v hv
        · exact hq.1 (fun w hw => hall w (.inr hw)) v hv
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨t, u, ht, hu, rfl⟩ := hp.2 y hy
          exact ⟨t, u, ht, by simp [params_of_builtin_res, hu], rfl⟩
        · obtain ⟨t, u, ht, hu, rfl⟩ := hq.2 y hy
          exact ⟨t, u, ht, by simp [params_of_builtin_res, hu], rfl⟩

end

/-- Every variable of `y` satisfies `G`. -/
def VarsG (G : Nat → Prop) (y : XInstruction) : Prop := ∀ v ∈ instrVars y, G v

theorem varsG_iff {G : Nat → Prop} {y : XInstruction} : VarsG G y ↔ ∀ v ∈ instrVars y, G v := Iff.rfl

section
variable {G : Nat → Prop} {N : Nat}

theorem reload_varsG {v t : Nat} (hv : G v) (ht : G t) : VarsG G (.reload v t) := by
  intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl <;> assumption

theorem pr_spill_good (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (age : Nat) (x : XInstruction)
    (hx : VarsG G x) : PR G N (VarsG G) (spillInstruction sp age x) (fun _ => True) := by
  unfold spillInstruction
  refine PR.seq (pr_trim 3 age) ?_
  have hq : ∀ v, G v → ∀ t, G t → VarsG G (.reload v t) := fun v hv t ht => reload_varsG hv ht
  cases x with
  | move a d =>
      have ha : G a := hx a (by simp [instrVars])
      have hd : G d := hx d (by simp [instrVars])
      dsimp only
      split
      · exact PR.seq pr_clear (PR.seq (pr_emitSpill hx) pr_clear)
      split
      · exact (pr_reloadValue hG sp a (hq a ha)).bind fun t ht =>
          PR.seq (pr_emitSpill (by intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
                                   · exact ht.1 ha
                                   · exact hd))
            (PR.seq (pr_killValue d) (pr_rememberValue (ht.1 ha)))
      · exact PR.seq (pr_emitSpill hx) (pr_killValue d)
  | reload _ _ => exact PR.throw _ _
  | spill _ _ => exact PR.throw _ _
  | parmove ss ds it ft => exact PR.seq (pr_emitSpill hx) (pr_forM_kill ds)
  | op o args r =>
      have hr : G r := hx r List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      dsimp only
      split
      · rename_i first rest _
        have hf : G first := hargs first List.mem_cons_self
        have hrest : ∀ v ∈ rest, G v := fun v hv => hargs v (List.mem_cons_of_mem _ hv)
        have hqr : ∀ v ∈ rest, ∀ t, G t → VarsG G (.reload v t) := fun v hv => hq v (hrest v hv)
        have hop : ∀ a b rs, G a → G b → (∀ v ∈ rs, G v) → VarsG G (.op o (a :: rs) b) := by
          intro a b rs ha hb hrs w hw
          simp only [instrVars, List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact hb
          · exact ha
          · exact hrs w hw
        have hmv : ∀ a b, G a → G b → VarsG G (.move a b) := by
          intro a b ha hb w hw; simp [instrVars] at hw; rcases hw with rfl | rfl <;> assumption
        have hsp : ∀ a b, G a → G b → VarsG G (.spill a b) := by
          intro a b ha hb w hw; simp [instrVars] at hw; rcases hw with rfl | rfl <;> assumption
        split
        · exact (pr_reloads hG sp rest hqr).bind fun rs hrs =>
            PR.seq (pr_emitSpill (hop _ _ _ hf hr (hrs hrest))) (pr_killValue r)
        · exact (pr_spillTemporary hG r).bind fun t ht => (pr_reloads hG sp rest hqr).bind fun rs hrs =>
            PR.seq (pr_emitSpill (hmv _ _ hf ht)) (PR.seq (pr_emitSpill (hop _ _ _ ht ht (hrs hrest)))
              (PR.seq (pr_emitSpill (hsp _ _ ht hr)) (PR.seq (pr_killValue r) (pr_rememberValue ht))))
        · exact PR.seq (pr_killValue r) (PR.seq (pr_rememberValue hr) (PR.seq (pr_emitSpill (hmv _ _ hf hr))
            ((pr_reloads hG sp rest hqr).bind fun rs hrs =>
              PR.seq (pr_emitSpill (hop _ _ _ hr hr (hrs hrest))) (pr_killValue r))))
        · exact (pr_spillTemporary hG r).bind fun t ht => PR.seq (pr_rememberValue ht)
            (PR.seq (pr_emitSpill (hq _ hf _ ht)) ((pr_reloads hG sp rest hqr).bind fun rs hrs =>
              PR.seq (pr_emitSpill (hop _ _ _ ht ht (hrs hrest))) (PR.seq (pr_emitSpill (hsp _ _ ht hr))
                (PR.seq (pr_killValue r) (PR.seq (pr_killValue t) (pr_rememberValue ht))))))
      · exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
          (pr_saveValue hG sp r).bind fun p hp => by
            obtain ⟨r', after⟩ := p
            exact PR.seq (pr_emitSpill (by
                unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
                rcases hw with rfl | hw
                · exact hp.1 hr
                · exact hrs hargs w hw))
              (pr_forM_emit _ fun y hy => by
                obtain ⟨t, ht, rfl⟩ := hp.2 y hy
                unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
                · exact ht
                · exact hr)
  | load c a args d =>
      have hd : G d := hx d List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
        (pr_saveValue hG sp d).bind fun p hp => by
          obtain ⟨d', after⟩ := p
          exact PR.seq (pr_emitSpill (by
              unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
              rcases hw with rfl | hw
              · exact hp.1 hd
              · exact hrs hargs w hw))
            (pr_forM_emit _ fun y hy => by
              obtain ⟨t, ht, rfl⟩ := hp.2 y hy
              unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
              · exact ht
              · exact hd)
  | store c a args src =>
      have hs : G src := hx src List.mem_cons_self
      have hargs : ∀ v ∈ args, G v := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact (pr_reloads hG sp _ fun v hv => hq v (hargs v hv)).bind fun rs hrs =>
        (pr_reloadValue hG sp src (hq src hs)).bind fun s' hs' => pr_emitSpill (by
          unfold VarsG; intro w hw; simp only [instrVars, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hs'.1 hs
          · exact hrs hargs w hw)
  | call sg tgt args res =>
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        have hv : G v := hx' v (.inl (.inl (by simp [targetUses])))
        refine (PR.map Sum.inl (pr_reloadValue hG sp v (hq v hv))).bind fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := ht
        refine PR.seq (pr_emitSpill ?_) pr_clear
        unfold VarsG; intro w hw
        simp only [instrVars, List.mem_append, targetUses, List.mem_singleton] at hw
        rcases hw with (rfl | hw) | hw
        · exact hr.1 hv
        · exact hx' w (.inl (.inr hw))
        · exact hx' w (.inr hw)
      · refine (PR.pure (R := fun t => t = Sum.inr _) rfl).bind fun t ht => ?_
        subst ht
        exact PR.seq (pr_emitSpill hx) pr_clear
  | tailcall sg tgt args =>
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      dsimp only
      refine PR.seq pr_clear ?_
      split
      · rename_i v
        have hv : G v := hx' v (.inl (by simp [targetUses]))
        refine (PR.map Sum.inl (pr_reloadValue hG sp v (hq v hv))).bind fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := ht
        refine PR.seq (pr_emitSpill ?_) pr_clear
        unfold VarsG; intro w hw
        simp only [instrVars, List.mem_append, targetUses, List.mem_singleton] at hw
        rcases hw with rfl | hw
        · exact hr.1 hv
        · exact hx' w (.inr hw)
      · refine (PR.pure (R := fun t => t = Sum.inr _) rfl).bind fun t ht => ?_
        subst ht
        exact PR.seq (pr_emitSpill hx) pr_clear
  | builtin e args res =>
      have hx' := hx
      simp only [VarsG, instrVars, List.mem_append] at hx'
      have hres : ∀ v ∈ params_of_builtin_res res, G v := fun v hv => hx' v (.inr hv)
      have hargs : ∀ v ∈ params_of_builtin_args args, G v := fun v hv => hx' v (.inl hv)
      have hsave : ∀ (args' : List (builtin_arg Nat)), (∀ v ∈ params_of_builtin_args args', G v) →
          ∀ (k : SpillM Unit), PR G N (VarsG G) k (fun _ => True) →
          PR G N (VarsG G) (saveBuiltin sp res >>= fun p =>
            emitSpill (.builtin e args' p.1) >>= fun _ =>
                p.2.forM emitSpill >>= fun _ => k) (fun _ => True) := by
        intro args' hargs' k hk
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        refine PR.seq (pr_emitSpill ?_) (PR.seq (pr_forM_emit _ fun y hy => ?_) hk)
        · unfold VarsG; intro w hw; simp only [instrVars, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hargs' w hw
          · exact hp.1 hres w hw
        · obtain ⟨t, u, ht, hu, rfl⟩ := hp.2 y hy
          unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
          · exact ht
          · exact hres _ hu
      have hsave2 : ∀ (args' : List (builtin_arg Nat)), (∀ v ∈ params_of_builtin_args args', G v) →
          PR G N (VarsG G) (saveBuiltin sp res >>= fun p =>
            emitSpill (.builtin e args' p.1) >>= fun _ => p.2.forM emitSpill) (fun _ => True) := by
        intro args' hargs'
        refine (pr_saveBuiltin hG sp res).bind fun p hp => ?_
        obtain ⟨r', after⟩ := p
        refine PR.seq (pr_emitSpill ?_) (pr_forM_emit _ fun y hy => ?_)
        · unfold VarsG; intro w hw; simp only [instrVars, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hargs' w hw
          · exact hp.1 hres w hw
        · obtain ⟨t, u, ht, hu, rfl⟩ := hp.2 y hy
          unfold VarsG; intro w hw; simp [instrVars] at hw; rcases hw with rfl | rfl
          · exact ht
          · exact hres _ hu
      cases e
      all_goals dsimp only
      all_goals first
        | exact hsave2 args hargs
        | exact hsave args hargs _ (PR.pure trivial)
        | exact (pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind fun a' ha =>
            hsave a' (ha hargs) _ (PR.pure trivial)
        | exact (pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind fun a' ha =>
            hsave a' (ha hargs) _ pr_clear
        | exact PR.seq (pr_forM_kill _) (hsave2 args hargs)
        | exact PR.seq pr_clear ((pr_reloadBuiltins hG sp args (fun v hv => hq v (hargs v hv))).bind
            fun a' ha => hsave a' (ha hargs) _ pr_clear)
  | branch _ => exact pr_emitSpill hx
  | cond c args a b =>
      exact (pr_reloads hG sp _ fun v hv => hq v (hx v hv)).bind fun rs hrs =>
        pr_emitSpill (fun w hw => hrs hx w hw)
  | jumptable v tbl =>
      have hv : G v := hx v (by simp [instrVars])
      exact (pr_reloadValue hG sp v (hq v hv)).bind fun r hr =>
        pr_emitSpill (fun w hw => by simp [instrVars] at hw; subst hw; exact hr.1 hv)
  | ret args => exact PR.seq (pr_emitSpill hx) pr_clear

end


/-- The instructions of an entry block: moves, parallel moves and the branch. -/
def EntryShape : XInstruction → Prop
  | .move _ _ | .parmove _ _ _ _ | .branch _ => True
  | _ => False

section
variable {G : Nat → Prop} {N : Nat} {Q : XInstruction → Prop}

theorem pr_spill_entry (hG : ∀ v, N ≤ v → G v) (sp : IndexSet) (age : Nat) (x : XInstruction)
    (hx : EntryShape x) (hQ : ∀ y, Q y) : PR G N Q (spillInstruction sp age x) (fun _ => True) := by
  unfold spillInstruction
  refine PR.seq (pr_trim 3 age) ?_
  cases x with
  | move a d =>
      dsimp only
      split
      · exact PR.seq pr_clear (PR.seq (pr_emitSpill (hQ _)) pr_clear)
      split
      · rename_i hc
        have ha : sp.contains a = true := by simp at hc; exact hc.1
        exact (pr_reloadValue hG sp a fun _ _ => hQ _).bind fun t ht =>
          PR.seq (pr_emitSpill (hQ _)) (PR.seq (pr_killValue d) (pr_rememberValue (ht.2 ha)))
      · exact PR.seq (pr_emitSpill (hQ _)) (pr_killValue d)
  | parmove ss ds it ft => exact PR.seq (pr_emitSpill (hQ _)) (pr_forM_kill ds)
  | branch _ => exact pr_emitSpill (hQ _)
  | _ => exact absurd hx id

theorem pr_spillStep {sp : IndexSet} {age : Nat} (b : Bool) {x : XInstruction}
    (h : PR G N Q (spillInstruction sp age x) (fun _ => True)) :
    PR G N Q (spillStep sp age b x) (fun _ => True) := by
  unfold spillStep
  split
  · exact PR.seq pr_clear (PR.seq h pr_clear)
  · exact h

theorem pr_forM_mem {f : XInstruction → SpillM PUnit} :
    ∀ l : List XInstruction, (∀ x ∈ l, PR G N Q (f x) (fun _ => True)) →
      PR G N Q (l.forM f) (fun _ => True)
  | [], _ => PR.pure trivial
  | x :: l, h => PR.seq (h x List.mem_cons_self) (pr_forM_mem l fun y hy => h y (List.mem_cons_of_mem _ hy))

end

open SpillTraversal LivenessSound in
/-- **Spill rounds keep a variable predicate closed under new variables**, on every block but
the entry, whose instructions need only be moves, parallel moves and the branch. -/
theorem insertSpills_varsG {original : XFunction} {spilled : IndexSet} {round : Nat}
    {g : XFunction} {n : Nat} (G : Nat → Prop) (hG : ∀ v, original.variables.size ≤ v → G v)
    (hpred : PredWF original)
    (hentry : ∀ b, original.blocks[original.entry]? = some b → ∀ x ∈ b.instructions, EntryShape x)
    (hgood : ∀ k b, original.blocks[k]? = some b → k ≠ original.entry →
      ∀ x ∈ b.instructions, VarsG G x)
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ k b, g.blocks[k]? = some b → k ≠ original.entry → ∀ y ∈ b.instructions, VarsG G y := by
  let N := original.variables.size
  let S : SpillState → Prop := fun s => N ≤ s.variables.size
  let I : List Equation → BudgetAnnotation.Holds → Array Variable → Prop := fun E _ _ => ∀ e ∈ E, G e.temporary
  have hblock : ∀ k b, original.blocks[k]? = some b → ∀ (s0 s1 : SpillState), S s0 →
      s0.code = #[] → (∀ e ∈ s0.equations, G e.temporary) →
      (b.instructions.forM (spillStep spilled (roundAge round) (touchesOutside b))).run s0 =
        .ok ((), s1) →
      S s1 ∧ (∀ e ∈ s1.equations, G e.temporary) ∧
        (k ≠ original.entry → ∀ y ∈ s1.code.toList, VarsG G y) := by
    intro k b hb s0 s1 hS0 hc0 hE0 hrun
    by_cases hk : k = original.entry
    · subst hk
      have := pr_forM_mem (G := G) (N := N) (Q := fun _ => True) b.instructions
        (fun x hx => pr_spillStep _ (pr_spill_entry hG spilled _ x (hentry b hb x hx) fun _ => trivial))
        s0 ⟨hS0, hE0, fun _ _ => trivial⟩ () s1 hrun
      exact ⟨this.1.1, this.1.2.1, fun h => absurd rfl h⟩
    · have := pr_forM_mem (G := G) (N := N) (Q := VarsG G) b.instructions
        (fun x hx => pr_spillStep _ (pr_spill_good hG spilled _ x (hgood k b hb hk x hx)))
        s0 ⟨hS0, hE0, fun y hy => by simp [hc0] at hy⟩ () s1 hrun
      exact ⟨this.1.1, this.1.2.1, fun _ => this.1.2.2⟩
  obtain ⟨_, -, -, hruns⟩ := insertSpills_runs (step := fun H _ => H) (close := fun _ H => H) (I := I)
    (S := S) (R := fun _ _ => True) round hpred
    (fun H _ => by simp [I]) (fun s E hs => hs) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ _ h => h)
    (fun index block hb s0 s1 H hS0 hc0 hI0 hrun => by
      obtain ⟨h1, h2, -⟩ := hblock index block hb s0 s1 hS0 hc0 hI0 hrun
      exact ⟨h1, trivial, h2⟩)
    (Nat.le_refl _) h
  intro k b hk hke y hy
  obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE, hrun, hins, hinc, -⟩ := hruns k b hk
  rw [hk] at hb'; cases hb'
  have hE0 : ∀ e ∈ s0.equations, G e.temporary := by
    rw [hE]
    rcases hinc with rfl | ⟨hI, -⟩
    · intro e he; cases he
    · exact hI
  exact (hblock k b0 hb0 s0 s1 hS0 hc0 hE0 hrun).2.2 hke y (hins ▸ hy)



/-! ## The trace -/

theorem entryShape_elim (F : XFunction) {x : XInstruction} (A : IndexSet) (hx : EntryShape x)
    {y : XInstruction} (hy : y ∈ eliminateInstruction F x A) : EntryShape y := by
  rcases eliminateInstruction_cases F x A y hy with rfl | he | ⟨_, _, _, _, -, ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩⟩
  · exact hx
  · cases x <;> simp only [EntryShape] at hx <;> cases y <;> simp [erase, EntryShape] at he ⊢
  · trivial
  · trivial

/-- **I-b.** -/
theorem incomingFacts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : MoveSideProof.IncomingFacts cfg context f := by
  intro t ht i b hb hi x hx v hv ofs ty hfix
  obtain ⟨types, htypes, hinit, -, -⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  have h0 := buildXTL_noInc hwt hinit
  have hpred0 := (Outcome.of_ok (buildXTL_spec cfg f types hwt) hinit).2.2.1
  let X0 := t.initial
  let X1 := (eliminateDeadCode X0 t.initialLiveness).1
  let G : Nat → Prop := NotInc X0.variables
  have hent1 : X1.entry = X0.entry := rfl
  have hX1 : ∀ k b, X1.blocks[k]? = some b → k ≠ X1.entry → ∀ y ∈ b.instructions, VarsG G y := by
    intro k b hb hk y hy
    exact SpillPreserve.eliminateDeadCode_preserves X0 t.initialLiveness (fun k y => k ≠ X0.entry → VarsG G y)
      (fun k b hb x hx A y hy hk w hw => h0 k b hb hk x hx w (eliminateInstruction_vars _ _ _ y hy w hw))
      k b hb y hy hk
  have hentry1 : ∀ b, X1.blocks[X1.entry]? = some b → ∀ x ∈ b.instructions, EntryShape x := by
    intro b hb y hy
    obtain ⟨ranges, parameters, instrs, e, locs, code, -, -, -, hX0e, -, hX0b, -, -, -, -, hcode, -⟩ :=
      EntryBlockProof.buildXTL_entry hinit
    rw [hent1, LivenessSound.eliminateDeadCode_blocks] at hb
    change (X0.blocks[X0.entry]?).map _ = some b at hb
    rw [hX0e, hX0b] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    obtain ⟨x, hx, A, hy⟩ := mem_eliminateBlock _ _ _ y hy
    refine entryShape_elim _ A ?_ hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases hcode with ⟨-, rfl⟩ | ⟨a, c, -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
      · cases hx
      · split at hx
        · cases hx
        · simp at hx; subst hx; trivial
      · simp at hx; subst hx; trivial
    · simp at hx; subst hx; trivial
  have hG : ∀ w, X1.variables.size ≤ w → G w := by
    intro w hw o ty' he
    have := fixedAt_lt he
    change w < X0.variables.size at this
    change X0.variables.size ≤ w at hw
    omega
  rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he] at hb hi hfix
    exact hX1 i b hb hi x hx v hv ofs ty hfix
  · have hpred1 : LivenessSound.PredWF X1 :=
      LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
    have hent2 : t.function.entry = X1.entry := (ShapeMatching.insertSpills_rel _ _ _ hs).entry
    have := insertSpills_varsG G hG hpred1 hentry1 hX1 hs i b hb (hent2 ▸ hi) x hx v hv
    exact this ofs ty (fixedAt_ext_back (insertSpills_ext hs) hfix)

/-- `MentionAvoidFacts` with no premise left. -/
theorem mentionAvoidFacts' {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} : MoveSideProof.MentionAvoidFacts cfg context f :=
  MoveSideProof.mentionAvoidFacts incomingFacts MoveSideProof.unfixedColourFacts
    MoveSideProof.fixedKindsFacts

end CompCert4Lean.Allocator.Complete.IncomingProof
