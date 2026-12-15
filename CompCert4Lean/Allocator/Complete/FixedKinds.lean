import CompCert4Lean.Allocator.Complete.XTLFixed
import CompCert4Lean.Allocator.Complete.TraceConflicts
import CompCert4Lean.Allocator.Complete.SpillLiveness

/-!
# No variable is fixed to a local slot

`buildXTL` fixes variables only to machine registers and to the calling convention's argument
(`Outgoing`) and parameter (`Incoming`) slots; spill rounds add unfixed variables. So no variable
of a successful trace is fixed to a `Local` slot (`trace_noLocal`).
-/

namespace CompCert4Lean.Allocator.Complete.FixedKinds

open CompCert4Lean.Allocator.Complete XTLFixed
open Common.AST Backend.Locations X86.Machregs

def NonLocal (l : loc) : Prop := ∀ o ty, l ≠ .S .Local o ty

def NL (v : Array Variable) : Prop := ∀ i l, fixedAt v i = some l → NonLocal l

def J (s : BuildState) : Prop := BInv s ∧ NL s.variables

theorem nl_push {v : Array Variable} (h : NL v) (x : Variable) (hx : ∀ l, x.fixed = some l → NonLocal l) :
    NL (v.push x) := by
  intro i l hi
  by_cases hlt : i < v.size
  · rw [fixedAt_push_lt hlt] at hi; exact h i l hi
  · have hle := fixedAt_lt hi
    simp at hle
    have : i = v.size := by omega
    subst this
    rw [fixedAt_push_size] at hi
    exact hx l hi

theorem fixed_vars (l : loc) (s : BuildState) (hs : BInv s) {a : Nat} {s' : BuildState}
    (h : (fixed l).run s = .ok (a, s')) :
    s'.variables = s.variables ∨ s'.variables = s.variables.push { type := Loc.type l, fixed := some l } := by
  obtain ⟨locs, hfl, -⟩ := hs
  simp only [fixed, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hfl, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨r, hr, -⟩ := fixed_loop l locs.toList s
  rw [hr] at h
  dsimp only at h
  cases hr1 : r.1 with
  | some k =>
      rw [hr1] at h
      simp [StateT.pure, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact .inl rfl
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact .inr rfl

theorem pres_fixedJ (l : loc) (hl : NonLocal l) : Pres J (fixed l) := by
  unfold Pres
  intro s hs a s' h
  refine ⟨?_, ?_⟩
  · have := pres_fixed l; unfold Pres at this; exact this s hs.1 a s' h
  · rcases fixed_vars l s hs.1 h with h1 | h1 <;> rw [h1]
    · exact hs.2
    · exact nl_push hs.2 _ (fun l' he => by cases he; exact hl)

theorem pres_freshJ (t : typ) : Pres J (fresh t) := by
  have hb := pres_fresh t
  unfold Pres at hb ⊢
  intro s hs a s' h
  refine ⟨hb s hs.1 a s' h, ?_⟩
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact nl_push hs.2 _ (fun l he => by cases he)

theorem pres_fixedPairsJ (L : List (rpair loc)) (hL : ∀ l, .One l ∈ L → NonLocal l) :
    Pres J (fixedPairs L) := by
  unfold fixedPairs
  suffices ∀ L' : List (rpair loc), (∀ p ∈ L', p ∈ L) → Pres J (L'.mapM fun
      | .One location => fixed location
      | .Twolong _ _ => throw "split-long calling convention is outside the x86-64 profile") from
    this L (fun _ h => h)
  intro L' hsub
  induction L' with
  | nil => simpa [List.mapM_nil] using pres_pure J ([] : List Nat)
  | cons p L' ih =>
      rw [List.mapM_cons]
      refine pres_bind ?_ fun b => pres_bind (ih fun q hq => hsub q (.tail _ hq)) fun _ => pres_pure _ _
      split
      · exact pres_fixedJ _ (hL _ (hsub _ (.head _)))
      · exact pres_throw _ _

theorem pres_resultLocationJ (sg : signature) : Pres J (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pres_parallelJ (a b : List Nat) : Pres J (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres J (match a, b with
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
    · exact pres_bind (pres_freshJ _) fun _ => pres_bind (pres_freshJ _) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

theorem arguments_nonLocal (cfg : Config.CompilerConfig) (sg : signature) :
    ∀ l, .One l ∈ X86.Conventions1.loc_arguments cfg sg → NonLocal l := by
  intro l hl o ty he
  have := X86.Conventions1.loc_arguments_acceptable cfg sg _ hl
  subst he
  exact this

theorem parameters_nonLocal (cfg : Config.CompilerConfig) (sg : signature) :
    ∀ l, .One l ∈ Backend.Conventions.loc_parameters cfg sg → NonLocal l := by
  intro l hl o ty he
  subst he
  simp only [Backend.Conventions.loc_parameters, List.mem_map] at hl
  obtain ⟨p, hp, hpe⟩ := hl
  cases p with
  | Twolong _ _ => cases hpe
  | One l' =>
      simp only [map_rpair, rpair.One.injEq] at hpe
      have := X86.Conventions1.loc_arguments_acceptable cfg sg _ hp
      cases l' with
      | R r => cases hpe
      | S sl ofs ty' =>
          cases sl with
          | Local => exact this
          | Incoming => exact this
          | Outgoing => cases hpe

macro "presJ_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply pres_freshJ
  | (with_reducible apply pres_fixedPairsJ; apply arguments_nonLocal)
  | with_reducible apply pres_resultLocationJ
  | with_reducible apply pres_parallelJ
  | with_reducible apply pres_monadLift
  | with_reducible apply pres_lift
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_bind
  | with_reducible apply pres_ite
  | split))

theorem pres_makeBlockJ cfg sg types ranges info ins :
    Pres J (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  presJ_tac

theorem buildXTL_nl {cfg : Config.CompilerConfig} {src : Backend.RTL.function}
    {types : Backend.RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    NL f.variables := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  have h0 : J { variables := R.variables, fixedLocations := some fixedMachineLocations } := by
    refine ⟨binv_init hV, ?_⟩
    intro i l hi
    rw [fixedAt_ext hV, fixedAt_initialVars] at hi
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 hi
    intro o ty he; cases he
  have key : ∀ m : BuildM (Array XBlock), Pres J m →
      m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } = .ok a →
      J a.2 := fun m hm hx => by unfold Pres at hm; exact hm _ h0 _ _ hx
  have hb : J a.2 := by
    refine key _ ?_ hx
    refine pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine pres_forIn' _ _ _ fun _ _ _ => ?_
      exact pres_bind (pres_makeBlockJ ..) fun _ => pres_pure _ _
    · repeat (first
        | (intro _)
        | (dsimp only)
        | (with_reducible apply pres_fixedPairsJ; apply parameters_nonLocal)
        | with_reducible apply pres_parallelJ
        | with_reducible apply pres_throw
        | with_reducible apply pres_pure
        | with_reducible apply pres_bind
        | split)
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hb.2

/-- **No local-slot fixing.** -/
theorem trace_noLocal {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : BudgetAnnotation.Trace}
    (h : BudgetAnnotation.allocateTrace cfg context source = .ok t) :
    ∀ i o ty, fixedAt t.function.variables i ≠ some (.S .Local o ty) := by
  obtain ⟨types, -, hinit, -⟩ := SpillLiveness.trace_initial h
  have h0 := buildXTL_nl hinit
  intro i o ty hi
  have hback : fixedAt t.initial.variables i = some (.S .Local o ty) := by
    rcases (TraceConflicts.trace_final h).1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, eliminateDeadCode_vars] at hi; exact hi
    · have := insertSpills_ext hs
      rw [eliminateDeadCode_vars] at this
      exact fixedAt_ext_back this hi
  exact h0 i _ hback o ty rfl

end CompCert4Lean.Allocator.Complete.FixedKinds
