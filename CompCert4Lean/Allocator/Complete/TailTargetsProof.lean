import CompCert4Lean.Allocator.Complete.CallSitesProof
import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.LivenessRounds

/-!
# Tail-call targets of the final round are not machine variables

`tailTargets` proves `CallPremises.TailTargets`, in the stronger form that a register tail-call
target is no machine variable at all.

* `buildXTL` targets a used register's range root, which is a range variable
  (`SlotBuild.root_not_machine`, recorded in `SlotBuild.CallI`).
* Dead-code elimination keeps tail calls whole.
* A spill round reloads a spilled target into a fresh temporary or into the temporary of an
  equation. Between instructions every equation's temporary is a spill temporary, so at least
  32, the number of machine variables (`SpillTraversal.insertSpills_runs` carries this from a
  block into its single-predecessor successors). Inside a two-address operation an equation may
  name the operation's result, but the same instruction kills it.
-/

namespace CompCert4Lean.Allocator.Complete.TailTargetsProof

open CompCert4Lean.Allocator.Complete XTLFixed SlotBuild SpillPreserve CallSitesProof
open CompCert4Lean.Common.AST CompCert4Lean.Backend
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Config (CompilerConfig)

/-- A register tail-call target is no machine variable. -/
def TT : XInstruction → Prop
  | .tailcall _ (.inl v) _ => ∀ m, v ≠ machineIndex m
  | _ => True

theorem machineIndex_lt32 (m : mreg) : machineIndex m < 32 := by
  have := machineIndex_lt m; rw [all_mregs_length] at this; exact this

theorem tt_of_ge {sg : signature} {v : Nat} {locs : List Nat} (h : 32 ≤ v) :
    TT (.tailcall sg (.inl v) locs) := fun m he => by
  have := machineIndex_lt32 m; omega

/-! ## A Hoare logic for the spill monad -/

/-- Partial correctness: from `P`, a successful run ends in `Q`. -/
def Post {α : Type} (P : SpillState → Prop) (m : SpillM α) (Q : α → SpillState → Prop) : Prop :=
  ∀ s, P s → ∀ a s', m.run s = .ok (a, s') → Q a s'

theorem post_bind {α β : Type} {P : SpillState → Prop} {m : SpillM α} {k : α → SpillM β}
    {Q1 : α → SpillState → Prop} {Q : β → SpillState → Prop} (hm : Post P m Q1)
    (hk : ∀ a, Post (Q1 a) (k a) Q) : Post P (m >>= k) Q := by
  intro s hs b s' h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r => rw [hr] at h; exact hk r.1 r.2 (hm s hs r.1 r.2 hr) b s' h

theorem post_pres {α : Type} {I : SpillState → Prop} {m : SpillM α} :
    Post I m (fun _ => I) ↔ Pres I m := by
  rw [pres_unfold]; rfl

theorem pres_bind_post {α β : Type} {I : SpillState → Prop} {m : SpillM α} {k : α → SpillM β}
    {R : α → Prop} (hm : Post I m (fun a s => I s ∧ R a)) (hk : ∀ a, R a → Pres I (k a)) :
    Pres I (m >>= k) := by
  rw [← post_pres]
  exact post_bind hm fun a s hs => (post_pres.2 (hk a hs.2)) s hs.1

theorem post_modify (P : SpillState → Prop) (f : SpillState → SpillState) :
    Post P (modify f : SpillM Unit) (fun _ s' => ∃ s, P s ∧ s' = f s) := by
  intro s hs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨s, hs, h.2.symm⟩

theorem pres_modify' {I : SpillState → Prop} (f : SpillState → SpillState) (hf : ∀ s, I s → I (f s)) :
    Pres I (modify f : SpillM Unit) := by
  rw [← post_pres]
  intro s hs a s' h
  obtain ⟨s0, h0, rfl⟩ := post_modify I f s hs a s' h
  exact hf s0 h0

theorem post_spillTemporary (P : SpillState → Prop) (v : Nat) :
    Post P (spillTemporary v) (fun t s' => ∃ s ty, P s ∧ t = s.variables.size ∧
      s' = { s with variables := s.variables.push { type := ty } }) := by
  intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.bind, Except.pure] at h
  cases hv : s.variables[v]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set, bind, pure, Except.bind, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨s, info.type, hs, h.1.symm, h.2.symm⟩

/-! ## The spill invariant -/

section
variable (T : Nat → Prop)

/-- At least the machine variables; every equation's temporary meets `T`; every emitted tail
call is well targeted. -/
def J (s : SpillState) : Prop :=
  32 ≤ s.variables.size ∧ (∀ e ∈ s.equations, T e.temporary) ∧ CodeP TT s

variable {T}

theorem j_temp (v : Nat) :
    Post (J T) (spillTemporary v) (fun t s => J T s ∧ 32 ≤ t) := by
  intro s hs a s' h
  obtain ⟨s0, ty, ⟨h1, h2, h3⟩, rfl, rfl⟩ := post_spillTemporary _ v s hs a s' h
  exact ⟨⟨by simp; omega, h2, h3⟩, h1⟩

theorem j_temp' (v : Nat) : Pres (J T) (spillTemporary v) := by
  rw [← post_pres]
  intro s hs a s' h
  exact (j_temp v s hs a s' h).1

end

section
variable {T : Nat → Prop}

theorem j_kill (v : Nat) : Pres (J T) (killValue v) :=
  pres_modify' _ fun s ⟨h1, h2, h3⟩ =>
    ⟨h1, fun e he => h2 e (List.mem_filter.1 he).1, h3⟩

theorem j_remember (v : Nat) {t : Nat} (ht : T t) : Pres (J T) (rememberValue v t) :=
  pres_modify' _ fun s ⟨h1, h2, h3⟩ => ⟨h1, fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ht
    · exact h2 e he, h3⟩

theorem j_emit {y : XInstruction} (hy : TT y) : Pres (J T) (emitSpill y) :=
  pres_modify' _ fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, fun z hz => by
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact h3 z hz
    · exact hy⟩

theorem trim_mem : ∀ (c a : Nat) (E : List Equation), ∀ e ∈ trimEquations c a E,
    ∃ e' ∈ E, e.temporary = e'.temporary
  | 0, _, _, e, he => by simp [trimEquations] at he
  | _ + 1, _, [], e, he => by simp [trimEquations] at he
  | c + 1, a, x :: E, e, he => by
      simp only [trimEquations] at he
      split at he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨e', h1, h2⟩ := trim_mem c a E e he
          exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩
      · cases he

theorem j_trim (a : Nat) :
    Pres (J T) (modify fun state => { state with equations := trimEquations 3 a state.equations } :
      SpillM Unit) :=
  pres_modify' _ fun s ⟨h1, h2, h3⟩ => ⟨h1, fun e he => by
    obtain ⟨e', h, h'⟩ := trim_mem 3 a _ e he
    rw [h']; exact h2 e' h, h3⟩

theorem j_clear :
    Pres (J T) (modify fun state => { state with equations := [] } : SpillM Unit) :=
  pres_modify' _ fun s ⟨h1, _, h3⟩ => ⟨h1, fun e he => by simp at he, h3⟩

theorem j_get : Post (J T) (get : SpillM SpillState) (fun a s => J T s ∧ a = s) := by
  intro s hs a s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨hs, rfl⟩

end

section
variable {T : Nat → Prop} (hT : ∀ t, 32 ≤ t → T t)
include hT

theorem j_reload (sp : IndexSet) (v : Nat) :
    Post (J T) (reloadValue sp v)
      (fun r s => J T s ∧ ((sp.contains v = false ∧ r = v) ∨ T r)) := by
  unfold reloadValue
  split
  · rename_i hc
    intro s hs a s' h
    simp only [StateT.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hs, .inl ⟨by revert hc; cases sp.contains v <;> simp, rfl⟩⟩
  · refine post_bind j_get fun st => ?_
    split
    · rename_i e he
      refine post_bind (Q1 := fun _ s => J T s ∧ T e.temporary) ?_ fun _ => ?_
      · intro s ⟨hs, hst⟩ a s' h
        subst hst
        refine ⟨(post_pres.2 (pres_modify' (I := J T)
          (fun state => { state with reloadsReused := state.reloadsReused + 1 }) fun s h => h))
          _ hs a s' h, hs.2.1 e (List.mem_of_find?_eq_some he)⟩
      · intro s hs a s' h
        simp only [StateT.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hs.1, .inr hs.2⟩
    · refine post_bind (fun s hs => j_temp v s hs.1) fun t => ?_
      refine post_bind (Q1 := fun _ s => J T s ∧ 32 ≤ t) (fun s hs a s' h =>
        ⟨(post_pres.2 (j_emit (T := T) (y := .reload v t) trivial)) s hs.1 a s' h, hs.2⟩) fun _ => ?_
      refine post_bind (Q1 := fun _ s => J T s ∧ 32 ≤ t) (fun s hs a s' h =>
        ⟨(post_pres.2 (j_remember (T := T) v (hT t hs.2))) s hs.1 a s' h, hs.2⟩) fun _ => ?_
      intro s hs a s' h
      simp only [StateT.run_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs.1, .inr (hT _ hs.2)⟩

theorem j_reload' (sp : IndexSet) (v : Nat) : Pres (J T) (reloadValue sp v) := by
  rw [← post_pres]; intro s hs a s' h; exact (j_reload hT sp v s hs a s' h).1

theorem j_save (sp : IndexSet) (v : Nat) : Pres (J T) (saveValue sp v) := by
  unfold saveValue
  refine pres_bind (j_kill v) fun _ => ?_
  split
  · exact pres_pure _ _
  · refine pres_bind_post (j_temp v) fun t ht => ?_
    exact pres_bind (j_remember v (hT t ht)) fun _ => pres_pure _ _

theorem j_reloadBuiltin (sp : IndexSet) : ∀ a, Pres (J T) (reloadBuiltin sp a)
  | .BA x => by
      unfold reloadBuiltin; exact pres_bind (j_reload' hT ..) fun _ => pres_pure _ _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact pres_bind (j_reloadBuiltin sp h) fun _ =>
        pres_bind (j_reloadBuiltin sp l) fun _ => pres_pure _ _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact pres_bind (j_reloadBuiltin sp h) fun _ =>
        pres_bind (j_reloadBuiltin sp l) fun _ => pres_pure _ _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact pres_pure _ _

theorem j_saveBuiltin (sp : IndexSet) : ∀ a, Pres (J T) (saveBuiltin sp a)
  | .BR x => by
      unfold saveBuiltin; exact pres_bind (j_save hT ..) fun _ => pres_pure _ _
  | .BR_none => by unfold saveBuiltin; exact pres_pure _ _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact pres_bind (j_saveBuiltin sp h) fun _ =>
        pres_bind (j_saveBuiltin sp l) fun _ => pres_pure _ _

omit hT in
theorem j_forM_emit {l : List XInstruction} (hl : Spills l) : Pres (J T) (l.forM emitSpill) :=
  pres_forM_mem _ l fun y hy => by
    obtain ⟨u, w, rfl⟩ := hl y hy
    exact j_emit trivial

end

theorem j_weaken {T T' : Nat → Prop} (h : ∀ t, T t → T' t) {s : SpillState} (hs : J T s) :
    J T' s := ⟨hs.1, fun e he => h _ (hs.2.1 e he), hs.2.2⟩

theorem kill_final (r : Nat) :
    Post (J (fun t => 32 ≤ t ∨ t = r)) (killValue r) (fun _ => J (32 ≤ ·)) := by
  intro s hs a s' h
  obtain ⟨s0, ⟨h1, h2, h3⟩, rfl⟩ := post_modify _ _ s hs a s' h
  refine ⟨h1, fun e he => ?_, h3⟩
  simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  exact (h2 e he.1).resolve_right he.2.2

macro "jtac" : tactic => `(tactic| repeat' (first
    | (intro _)
    | (dsimp only)
    | (with_reducible apply pres_bind_post (j_reload (fun _ h => h) _ _); intro _ _)
    | (with_reducible apply pres_bind_post (j_temp _); intro _ _)
    | (with_reducible apply pres_bind_ret (j_save (fun _ h => h) _ _) (retA_saveValue _ _); rintro ⟨_, _⟩ _)
    | (with_reducible apply pres_bind_ret (j_saveBuiltin (fun _ h => h) _ _) (retA_saveBuiltin _ _); rintro ⟨_, _⟩ _)
    | (apply j_forM_emit; assumption)
    | (apply j_emit; first | trivial | assumption)
    | with_reducible apply j_kill
    | (apply j_remember; assumption)
    | with_reducible apply j_clear
    | (with_reducible apply pres_forM_mem; intro _ _)
    | exact pres_mapM _ (j_reload' (fun _ h => h) _) _
    | exact j_reload' (fun _ h => h) _ _
    | exact pres_mapM _ (j_reloadBuiltin (fun _ h => h) _) _
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_map
    | with_reducible apply pres_bind
    | split))

/-- **`spillInstruction` keeps the spill invariant.** -/
theorem j_spillInstruction (sp : IndexSet) (age : Nat) (x : XInstruction) (hx : TT x) :
    Pres (J (32 ≤ ·)) (spillInstruction sp age x) := by
  have hT : ∀ t, 32 ≤ t → 32 ≤ t := fun _ h => h
  unfold spillInstruction
  refine pres_bind (j_trim _) fun _ => ?_
  split
  case h_9 sign target arguments =>
    refine pres_bind j_clear fun _ => ?_
    cases target with
    | inl v =>
        dsimp only
        rw [bind_map_left]
        refine pres_bind_post (j_reload hT sp v) fun r hr => ?_
        refine pres_bind (j_emit ?_) fun _ => j_clear
        rcases hr with ⟨-, rfl⟩ | hr
        · exact hx
        · exact tt_of_ge hr
    | inr _ =>
        dsimp only
        rw [pure_bind]
        exact pres_bind (j_emit trivial) fun _ => j_clear
  case h_5 operation arguments result =>
    split
    · split
      case h_3 =>
        rename_i first rest _ _ _ _ _
        refine post_pres.1 ?_
        have hT' : ∀ t, 32 ≤ t → (32 ≤ t ∨ t = result) := fun _ h => .inl h
        refine post_bind (Q1 := fun _ => J (fun t => 32 ≤ t ∨ t = result))
          (fun s hs => post_pres.2 (j_kill result) s (j_weaken hT' hs)) fun _ => ?_
        refine post_bind (Q1 := fun _ => J (fun t => 32 ≤ t ∨ t = result))
          (post_pres.2 (j_remember first (.inr rfl))) fun _ => ?_
        refine post_bind (Q1 := fun _ => J (fun t => 32 ≤ t ∨ t = result))
          (post_pres.2 (j_emit trivial)) fun _ => ?_
        refine post_bind (Q1 := fun _ => J (fun t => 32 ≤ t ∨ t = result))
          (post_pres.2 (pres_mapM _ (j_reload' hT' sp) _)) fun _ => ?_
        refine post_bind (Q1 := fun _ => J (fun t => 32 ≤ t ∨ t = result))
          (post_pres.2 (j_emit trivial)) fun _ => ?_
        exact kill_final result
      all_goals jtac
    · jtac
  all_goals jtac
  all_goals
    rename_i hc t hd _ _
    exact j_remember _ (hd.resolve_left (by rintro ⟨h1, -⟩; simp [h1] at hc))


/-! ## The three phases -/

theorem tt_of_blockOK {cfg : CompilerConfig} {V : Array Variable} {code : List XInstruction}
    (h : BlockOK cfg V code) : ∀ x ∈ code, TT x := by
  have hnc : ∀ {x : XInstruction}, ¬ SlotShape.CallLike x → TT x := fun {x} h => by
    cases x with
    | tailcall _ tgt _ => exact absurd trivial h
    | _ => trivial
  rcases h with hp | ⟨mv, c, post, locs, rfl, hc, -, hm, hp⟩
  · exact fun x hx => hnc (hp x hx).1
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · rcases hm with ⟨rfl, -⟩ | ⟨s, y, rfl, -, -⟩ | ⟨srcs, it, ft, rfl, -⟩ <;>
      simp only [List.not_mem_nil, List.mem_singleton] at hx <;> subst hx <;> trivial
  · cases x with
    | call => trivial
    | tailcall sg tgt args =>
        obtain ⟨-, -, -, h⟩ := hc
        cases tgt with
        | inl v => exact h v rfl
        | inr _ => trivial
    | _ => cases hc
  · exact hnc (hp x hx).1

theorem tt_dce (g : XFunction) (L : Liveness) (h : ∀ b ∈ g.blocks.toList, ∀ x ∈ b.instructions, TT x) :
    BlocksQ (fun _ => TT) (eliminateDeadCode g L).1.blocks := by
  refine SpillPreserve.eliminateDeadCode_preserves g L _ fun k b hb x hx A y hy => ?_
  have hx' := h b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) x hx
  cases x with
  | tailcall sg tgt args =>
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy; exact hx'
  | _ =>
      rcases eliminateInstruction_cases g _ A y hy with rfl | he | ⟨ss, ds, it, ft, he, hy'⟩
      · exact hx'
      · cases y <;> simp only [erase, reduceCtorEq] at he <;> trivial
      · rcases hy' with ⟨s, d, -, rfl⟩ | ⟨pairs, -, rfl⟩ <;> trivial

theorem size_ge {cfg : CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {f : XFunction} (h : buildXTL cfg src types = .ok f) : 32 ≤ f.variables.size := by
  have hm := ((buildXTL_binv h).2 (all_mregs[31]'(by rw [all_mregs_length]; omega))).1
  rw [machineIndex_all_mregs ⟨31, by omega⟩] at hm
  exact hm

/-- **Tail-call targets of the final round are not machine variables.** -/
theorem tailTargets (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    CallPremises.TailTargets cfg context f := by
  intro t ht b hb sg v locs hx m _
  obtain ⟨types, hbx⟩ := trace_initial ht
  have h0 : ∀ b ∈ t.initial.blocks.toList, ∀ x ∈ b.instructions, TT x :=
    fun b hb' => tt_of_blockOK (buildXTL_blockOK hbx b hb')
  have hd := tt_dce t.initial t.initialLiveness h0
  suffices hfin : ∀ b ∈ t.function.blocks.toList, ∀ x ∈ b.instructions, TT x from
    hfin b hb _ hx m
  rcases (TraceConflicts.trace_final ht).1 with he | ⟨sp, rd, n, hs⟩
  · rw [he]; exact blocksQ_of hd _ fun _ _ h => h
  have hpred : LivenessSound.PredWF (eliminateDeadCode t.initial t.initialLiveness).1 :=
    LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _)
      (SlotSeparation.trace_predWF ht)
  have hJ : ∀ (index : Nat) (block : XBlock),
      (eliminateDeadCode t.initial t.initialLiveness).1.blocks[index]? = some block →
      ∀ s0 s1 : SpillState, J (32 ≤ ·) s0 →
      (block.instructions.forM (spillStep sp (SpillTraversal.roundAge rd) (touchesOutside block))).run s0 =
        .ok ((), s1) → J (32 ≤ ·) s1 := fun index block hblock s0 s1 h0 hrun =>
    (pres_unfold.1 (pres_forM_mem _ block.instructions fun x hx =>
      XTLFixed.pres_spillStep (fun _ h => ⟨h.1, by simp, h.2.2⟩)
        (j_spillInstruction sp _ x (hd index block hblock x hx)))) s0 h0 _ s1 hrun
  have hinit : 32 ≤ (eliminateDeadCode t.initial t.initialLiveness).1.variables.size := by
    rw [XTLFixed.eliminateDeadCode_vars]; exact size_ge hbx
  obtain ⟨fin, -, -, hdone⟩ := SpillTraversal.insertSpills_runs
    (step := fun H _ => H) (close := fun _ H => H)
    (I := fun E _ _ => ∀ e ∈ E, 32 ≤ e.temporary) (S := fun s => 32 ≤ s.variables.size)
    (R := fun _ _ => True) rd hpred (fun _ _ e he => by cases he) (fun _ _ h => h)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ h => h)
    (fun index block hblock s0 s1 _ hS hc hI hrun =>
      have hj := hJ index block hblock s0 s1 ⟨hS, hI, by intro y hy; rw [hc] at hy; cases hy⟩ hrun
      ⟨hj.1, trivial, hj.2.1⟩) hinit hs
  intro b hb x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  simp only [Array.length_toList] at hj
  simp only [Array.getElem_toList] at hx
  obtain ⟨_, b0, bj, E, s0, s1, hb0, hbj, hS, hc, hE, hrun, hins, hinc, -⟩ :=
    hdone j _ (Array.getElem?_eq_getElem hj)
  rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hbj
  subst hbj
  have hI : ∀ e ∈ s0.equations, 32 ≤ e.temporary := by
    rw [hE]
    rcases hinc with rfl | ⟨hi, -⟩
    · intro e he; cases he
    · exact hi
  have hj1 := hJ j b0 hb0 s0 s1 ⟨hS, hI, by intro y hy; rw [hc] at hy; cases hy⟩ hrun
  rw [hins] at hx
  exact hj1.2.2 x hx

end CompCert4Lean.Allocator.Complete.TailTargetsProof
