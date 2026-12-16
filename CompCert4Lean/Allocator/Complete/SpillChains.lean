import CompCert4Lean.Allocator.Complete.SpillWindows
import CompCert4Lean.Allocator.Complete.SpillOrder
import CompCert4Lean.Allocator.Complete.SpillDefs
import CompCert4Lean.Allocator.Complete.SpillExpansion
import CompCert4Lean.Allocator.Complete.LocalCompetitors
import CompCert4Lean.Allocator.Complete.LiveLeast
import CompCert4Lean.Allocator.Complete.ShapeWebsProof
import CompCert4Lean.Allocator.Complete.CrossingCount
import CompCert4Lean.Allocator.Complete.UnspillableOrigin

set_option autoImplicit false

/-!
# Windows of a spill round and the chains of their fresh variables

A spill round rewrites each original instruction `J` of a block into a segment, its *window*
(`SpillWindows.Expansion`, reached by the recorded run of the block). The window's *interval* is
the range `[s.variables.size, s'.variables.size)` of variables it creates.

* `window_of_position`: every instruction of the rewritten function lies in a window.
* `window_disjoint`, `window_unique`: windows whose intervals meet are the same window.
* `window_chain`: a fresh variable live at the start of a window's segment was created by a
  window at whose end it is live (following the liveness back through earlier windows of the
  block, and through block starts along the equation links of the visit order).
* `window_local`: a fresh variable created by a window and dead at its end is local to it
  (`LocalCompetitors.Local`).
* `window_created`: every fresh variable an instruction mentions was created by a window.
-/

namespace CompCert4Lean.Allocator.Complete.SpillChains

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SpillExpansion SpillDefs
open CompCert4Lean.Common.AST BudgetAnnotation

/-! ## The code one original instruction emits -/

/-- Instructions that end a function: they kill every live variable. -/
def isExit : XInstruction → Bool
  | .ret _ | .tailcall .. => true
  | _ => false

/-- Every fresh variable the instruction mentions it defines or reads. -/
def MentionOK (V0 : Nat) (y : XInstruction) : Prop :=
  ∀ x ∈ instrVars y, V0 ≤ x → x ∈ xtlDefs y ∨ LUse y x

/-- What the code before an exit satisfies. -/
def Q0 (V0 : Nat) (y : XInstruction) : Prop := isExit y = false ∧ MentionOK V0 y

section Emit

open ShapeWebsProof

variable (Q : XInstruction → Prop)

/-- The code emitted from `s` to `s'` satisfies `Q`. -/
def Emits (s s' : SpillState) : Prop :=
  ∃ o, s'.code.toList = s.code.toList ++ o ∧ ∀ y ∈ o, Q y

/-- `m` only appends code satisfying `Q`. -/
def EQ {α : Type} (m : SpillM α) : Prop := Run m (fun s _ s' => Emits Q s s')

variable {Q}

theorem emits_trans {s1 s2 s3 : SpillState} (h1 : Emits Q s1 s2) (h2 : Emits Q s2 s3) :
    Emits Q s1 s3 := by
  obtain ⟨o1, h1, q1⟩ := h1
  obtain ⟨o2, h2, q2⟩ := h2
  refine ⟨o1 ++ o2, by rw [h2, h1, List.append_assoc], fun y hy => ?_⟩
  rcases List.mem_append.1 hy with hy | hy
  · exact q1 y hy
  · exact q2 y hy

theorem emits_refl {s s' : SpillState} (h : s'.code = s.code) : Emits Q s s' :=
  ⟨[], by rw [h]; simp, by simp⟩

theorem eq_bindP {α β : Type} {m : SpillM α} {f : α → SpillM β} {P : α → Prop}
    (h1 : Run m (fun s a s' => Emits Q s s' ∧ P a)) (h2 : ∀ a, P a → EQ Q (f a)) :
    EQ Q (m >>= f) :=
  (Run.bind (R' := fun a s _ s' => P a → Emits Q s s') h1 fun a s b s' hr hP => h2 a hP s b s' hr).mono
    fun _ _ _ ⟨_, _, ⟨h, hP⟩, h'⟩ => emits_trans h (h' hP)

theorem eq_bind {α β : Type} {m : SpillM α} {f : α → SpillM β} (h1 : EQ Q m)
    (h2 : ∀ a, EQ Q (f a)) : EQ Q (m >>= f) :=
  eq_bindP (P := fun _ => True) (h1.mono fun _ _ _ h => ⟨h, trivial⟩) fun a _ => h2 a

theorem eq_bindPair {α β γ : Type} {m : SpillM (α × β)} {f : α × β → SpillM γ}
    {P : α × β → Prop} (h1 : Run m (fun s a s' => Emits Q s s' ∧ P a))
    (h2 : ∀ a b, P (a, b) → EQ Q (f (a, b))) : EQ Q (m >>= f) :=
  eq_bindP h1 fun ⟨a, b⟩ hP => h2 a b hP

theorem eq_pure {α : Type} (a : α) : EQ Q (Pure.pure a : SpillM α) :=
  (Run.pure a).mono fun _ _ _ ⟨_, h⟩ => by subst h; exact emits_refl rfl

theorem eq_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).code = s.code) :
    EQ Q (modify f : SpillM Unit) :=
  (Run.modify f).mono fun s _ s' h => by subst h; exact emits_refl (hf s)

theorem eq_throw {α : Type} (e : String) : EQ Q (throw e : SpillM α) := Run.throw e _

theorem eq_emit (x : XInstruction) (hx : Q x) : EQ Q (emitSpill x) :=
  (run_emitSpill x).mono fun s _ s' h => by subst h; exact ⟨[x], by simp, by simpa using hx⟩

theorem eq_kill (v : Nat) : EQ Q (killValue v) := eq_modify _ fun _ => rfl
theorem eq_remember (v t : Nat) : EQ Q (rememberValue v t) := eq_modify _ fun _ => rfl

theorem eq_map {α β : Type} (g : α → β) {m : SpillM α} (h : EQ Q m) : EQ Q (g <$> m) := by
  rw [← bind_pure_comp]; exact eq_bind h fun _ => eq_pure _

variable (hR : ∀ v t, Q (.reload v t)) (hS : ∀ t v, Q (.spill t v))
include hR

theorem eq_reload (spilled : IndexSet) (v : Nat) : EQ Q (reloadValue spilled v) :=
  (run_reloadValue spilled v).mono fun _ r _ h => by
    rcases h.2 with ⟨hc, -⟩ | ⟨hc, -⟩
    · exact emits_refl hc
    · exact ⟨[.reload v r], by rw [hc]; simp, by simpa using hR v r⟩

omit hR in
theorem eq_mapM {α β : Type} {f : α → SpillM β} (hf : ∀ a, EQ Q (f a)) :
    ∀ l : List α, EQ Q (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact eq_pure _
  | a :: l => by
      simp only [List.mapM_cons]
      exact eq_bind (hf a) fun b => eq_bind (eq_mapM hf l) fun bs => eq_pure _

omit hR in
theorem eq_forM {α : Type} {f : α → SpillM PUnit} (hf : ∀ a, EQ Q (f a)) :
    ∀ l : List α, EQ Q (l.forM f)
  | [] => eq_pure _
  | a :: l => by
      unfold List.forM
      exact eq_bind (hf a) fun _ => eq_forM hf l

omit hR in
theorem eq_forM_emit : ∀ l : List XInstruction, (∀ y ∈ l, Q y) → EQ Q (l.forM emitSpill)
  | [], _ => eq_pure _
  | a :: l, h => by
      unfold List.forM
      exact eq_bind (eq_emit a (h a (by simp))) fun _ =>
        eq_forM_emit l fun y hy => h y (by simp [hy])

theorem eq_reloadBuiltin (spilled : IndexSet) :
    ∀ a : builtin_arg Nat, EQ Q (reloadBuiltin spilled a)
  | .BA v => by
      unfold reloadBuiltin
      exact eq_bind (eq_reload hR spilled v) fun _ => eq_pure _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact eq_bind (eq_reloadBuiltin spilled h) fun _ =>
        eq_bind (eq_reloadBuiltin spilled l) fun _ => eq_pure _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact eq_bind (eq_reloadBuiltin spilled h) fun _ =>
        eq_bind (eq_reloadBuiltin spilled l) fun _ => eq_pure _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact eq_pure _

omit hR in
include hS in
theorem eq_save (spilled : IndexSet) (v : Nat) :
    Run (saveValue spilled v) (fun s r s' => Emits Q s s' ∧ ∀ y ∈ r.2, Q y) :=
  (run_saveValue spilled v).mono fun _ _ _ h => ⟨emits_refl h.1, by
    rcases h.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> subst h <;> simp [hS]⟩

omit hR in
include hS in
theorem eq_saveBuiltin (spilled : IndexSet) :
    ∀ r : builtin_res Nat,
      Run (saveBuiltin spilled r) (fun s r' s' => Emits Q s s' ∧ ∀ y ∈ r'.2, Q y)
  | .BR v => by
      unfold saveBuiltin
      exact (Run.bind (eq_save hS spilled v) fun _ => Run.pure _).mono
        fun _ _ _ ⟨_, _, ⟨h1, h2⟩, h3, h4⟩ => by subst h3 h4; exact ⟨h1, h2⟩
  | .BR_none => by
      unfold saveBuiltin
      exact (Run.pure _).mono fun _ _ _ ⟨h1, h2⟩ => by subst h1 h2; exact ⟨emits_refl rfl, by simp⟩
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact (Run.bind (eq_saveBuiltin spilled h) fun _ => Run.bind (eq_saveBuiltin spilled l)
        fun _ => Run.pure _).mono fun _ _ _ ⟨_, _, ⟨h1, q1⟩, _, _, ⟨h2, q2⟩, h3, h4⟩ => by
          subst h3 h4
          refine ⟨emits_trans h1 h2, fun y hy => ?_⟩
          rcases List.mem_append.1 hy with hy | hy
          · exact q1 y hy
          · exact q2 y hy

omit hR in
theorem eq_spillTemporary (v : Nat) : EQ Q (spillTemporary v) :=
  (run_spillTemporary v).mono fun _ _ _ h => by rw [h.2.choose_spec]; exact emits_refl rfl

end Emit

theorem q0_reload (V0 v t : Nat) : Q0 V0 (.reload v t) :=
  ⟨rfl, by intro x hx _; simp [instrVars] at hx; simp [xtlDefs, LUse, instructionUses]; omega⟩

theorem q0_spill (V0 t v : Nat) : Q0 V0 (.spill t v) :=
  ⟨rfl, by intro x hx _; simp [instrVars] at hx; simp [xtlDefs, LUse, instructionUses]; omega⟩

theorem mention_move (V0 a d : Nat) : MentionOK V0 (.move a d) := by
  intro x hx _; simp [instrVars] at hx; simp [xtlDefs, LUse, instructionUses]; omega

theorem mention_parmove {V0 : Nat} {ss ds : List Nat} {it ft : Nat}
    (hJ : ∀ x ∈ instrVars (.parmove ss ds it ft), x < V0) : MentionOK V0 (.parmove ss ds it ft) := by
  intro x hx hV
  have := hJ x hx
  omega

set_option hygiene false in
/-- One step of `spill_q0`. -/
macro "q0_steps" : tactic => `(tactic| repeat' first
  | exact eq_pure _
  | exact eq_throw _
  | exact eq_kill _
  | exact eq_remember _ _
  | exact eq_reload hR _ _
  | exact eq_modify _ fun _ => rfl
  | exact eq_mapM (eq_reload hR _) _
  | exact eq_mapM (eq_reloadBuiltin hR _) _
  | exact eq_forM eq_kill _
  | exact eq_forM_emit _ (by assumption)
  | exact eq_spillTemporary _
  | refine eq_bindPair (eq_save hS _ _) fun _ _ _ => ?_
  | refine eq_bindPair (eq_saveBuiltin hS _ _) fun _ _ _ => ?_
  | refine eq_bind (eq_emit _ (hq _ rfl ?_)) fun _ => ?_
  | refine eq_emit _ (hq _ rfl ?_)
  | refine eq_bind ?_ fun _ => ?_
  | refine eq_map _ ?_
  | exact (q0_spill _ _ _).2
  | exact mention_move _ _ _
  | exact mention_parmove hJ
  | (intro x hx; simp [instrVars] at hx; done)
  | (intro x hx hV; have h' := hJ x; simp only [instrVars, xtlDefs, LUse, instructionUses,
       targetUses, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx h' ⊢;
       first | grind | omega)
  | split)

set_option maxHeartbeats 2000000 in
/-- **A non-exit original instruction emits no exit, and every fresh variable its code mentions
is defined or read.** -/
theorem spill_q0 (spilled : IndexSet) (maxAge V0 : Nat) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) (he : isExit J = false) :
    EQ (Q0 V0) (spillInstruction spilled maxAge J) := by
  have hR := q0_reload V0
  have hS := q0_spill V0
  have hq : ∀ y, isExit y = false → MentionOK V0 y → Q0 V0 y := fun y h1 h2 => ⟨h1, h2⟩
  cases J <;> simp [isExit] at he <;> unfold spillInstruction <;>
    refine eq_bind (eq_modify _ fun _ => rfl) fun _ => ?_ <;> dsimp only
  case builtin ef args res u => cases ef <;> (try dsimp only) <;> q0_steps
  all_goals q0_steps


/-- **The code of one original instruction**: code satisfying `Q0`, then at most one more
instruction (the exit itself, after which the equations are cleared). -/
def SegShape (V0 : Nat) (J : XInstruction) (s s' : SpillState) : Prop :=
  ∃ o z, s'.code.toList = s.code.toList ++ o ++ z ∧ (∀ y ∈ o, Q0 V0 y) ∧
    (∀ y ∈ z, MentionOK V0 y) ∧ z.length ≤ 1 ∧ (isExit J = false → z = []) ∧
    (isExit J = true → s'.equations = [])

theorem spill_shape (spilled : IndexSet) (maxAge V0 : Nat) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) :
    ShapeWebsProof.Run (spillInstruction spilled maxAge J) (fun s _ s' => SegShape V0 J s s') := by
  cases he : isExit J with
  | false =>
      exact (spill_q0 spilled maxAge V0 J hJ he).mono fun s _ s' ⟨o, h1, h2⟩ =>
        ⟨o, [], by simpa using h1, h2, by simp, by simp, fun _ => rfl, fun h => by rw [he] at h; cases h⟩
  | true =>
      have hR := q0_reload V0
      cases J <;> (try simp only [isExit] at he) <;> (try exact absurd he (by decide))
      case ret args =>
        intro s u s' h
        unfold spillInstruction at h; dsimp only at h
        obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
        obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
        have e1 := ShapeWebsProof.Run.modify _ _ _ _ h1
        have e2 := ShapeWebsProof.run_emitSpill _ _ _ _ h2
        have e3 := ShapeWebsProof.Run.modify _ _ _ _ h
        subst e1 e2 e3
        refine ⟨[], [.ret args], by simp, by simp, ?_, by simp, by simp [isExit], fun _ => rfl⟩
        intro y hy x hx _
        simp only [List.mem_singleton] at hy; subst hy
        exact .inr (by simpa [LUse, instructionUses, instrVars] using hx)
      case tailcall sign target args =>
        have tail : ∀ (m : SpillM (Nat ⊕ ident)), EQ (Q0 V0) m → ∀ s0 s2 u s', s2.code = s0.code →
            (m >>= fun t => emitSpill (.tailcall sign t args) >>= fun _ =>
              (modify fun st => { st with equations := [] } : SpillM Unit)).run s2 = .ok (u, s') →
            SegShape V0 (.tailcall sign target args) s0 s' := by
          intro m hm s0 s2 u s' hc h
          obtain ⟨t, s3, h3, h⟩ := SpillWindows.run_bind h
          obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
          obtain ⟨o, h3', q⟩ := hm _ _ _ h3
          have e4 := ShapeWebsProof.run_emitSpill _ _ _ _ h4
          have e5 := ShapeWebsProof.Run.modify _ _ _ _ h
          subst e4 e5
          refine ⟨o, [.tailcall sign t args], by simp [h3', hc], q, ?_, by simp, by simp [isExit],
            fun _ => rfl⟩
          intro y hy x hx _
          simp only [List.mem_singleton] at hy; subst hy
          refine .inr ?_
          simp only [LUse, instructionUses, instrVars, List.mem_append] at hx ⊢
          exact hx.symm
        intro s u s' h
        unfold spillInstruction at h
        obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
        have e1 := ShapeWebsProof.Run.modify _ _ _ _ h1
        subst e1
        have h' := h
        cases target with
        | inl v =>
          dsimp only at h'
          obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h'
          have e2 := ShapeWebsProof.Run.modify _ _ _ _ h2
          subst e2
          exact tail _ (eq_map _ (eq_reload hR spilled v)) s _ _ _ (by exact rfl) h
        | inr sym =>
          dsimp only at h'
          obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h'
          have e2 := ShapeWebsProof.Run.modify _ _ _ _ h2
          subst e2
          exact tail _ (eq_pure _) s _ _ _ (by exact rfl) h

/-- `spill_shape` for `spillStep`. -/
theorem spillStep_shape (spilled : IndexSet) (maxAge V0 : Nat) (b : Bool) (J : XInstruction)
    (hJ : ∀ x ∈ instrVars J, x < V0) :
    ShapeWebsProof.Run (spillStep spilled maxAge b J) (fun s _ s' => SegShape V0 J s s') := by
  intro s u s' h
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  obtain ⟨o, z, h2, h3, h4, h5, h6, h7⟩ := spill_shape spilled maxAge V0 J hJ _ () s1 h1
  refine ⟨o, z, ?_, h3, h4, h5, h6, fun he => ?_⟩
  · cases b <;> simpa [SpillStep.clearIf] using h2
  · cases b
    · exact h7 he
    · rfl

/-! ## Liveness through code that does not define a variable -/

theorem liveBefore_keep (f : XFunction) (ins : XInstruction) (S : IndexSet) (x : Nat)
    (hx : x ∈ S) (he : isExit ins = false) (hd : x ∉ xtlDefs ins) : x ∈ liveBefore f ins S := by
  cases ins with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove, xtlDefs] at hd ⊢ <;> grind
  | _ =>
      simp only [isExit] at he
      simp only [liveBefore]
      repeat' split
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList] at *
        simp only [xtlDefs, List.mem_cons, List.not_mem_nil, or_false] at hd
        grind

theorem foldr_keep (f : XFunction) (S : IndexSet) (x : Nat) (hx : x ∈ S) :
    ∀ c : List XInstruction, (∀ y ∈ c, isExit y = false ∧ x ∉ xtlDefs y) →
      x ∈ c.foldr (liveBefore f) S
  | [], _ => hx
  | y :: c, h => liveBefore_keep f y _ x (foldr_keep f S x hx c fun z hz => h z (by simp [hz]))
      (h y (by simp)).1 (h y (by simp)).2

/-! ## Runs -/

theorem forM_nil_run {f : XInstruction → SpillM PUnit} {s t : SpillState}
    (h : (([] : List XInstruction).forM f).run s = .ok ((), t)) : t = s := by
  have h' : (pure () : SpillM PUnit).run s = .ok ((), t) := h
  simp only [Pure.pure] at h'
  obtain ⟨-, rfl⟩ := h'
  rfl

theorem forM_append_ok {f : XInstruction → SpillM PUnit} :
    ∀ (l1 l2 : List XInstruction) {s t u : SpillState}, (l1.forM f).run s = .ok ((), t) →
      (l2.forM f).run t = .ok ((), u) → ((l1 ++ l2).forM f).run s = .ok ((), u)
  | [], l2, s, t, u, h1, h2 => by
      rw [forM_nil_run h1] at h2; simpa using h2
  | a :: l1, l2, s, t, u, h1, h2 => by
      simp only [List.forM] at h1
      obtain ⟨u', s1, ha, hl⟩ := SpillWindows.run_bind h1
      have := forM_append_ok l1 l2 hl h2
      simp only [List.cons_append, List.forM]
      simp only [StateT.run, bind, StateT.bind, Except.bind] at ha this ⊢
      rw [ha]; exact this

theorem forM_single {f : XInstruction → SpillM PUnit} {J : XInstruction} {s t : SpillState}
    (h : (f J).run s = .ok ((), t)) : ([J].forM f).run s = .ok ((), t) := by
  simp only [List.forM]
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  rw [h]; rfl

theorem split3 {A B P M R : List XInstruction} {ins : XInstruction}
    (h : A ++ ins :: B = P ++ M ++ R) (h1 : P.length ≤ A.length) (h2 : A.length < (P ++ M).length) :
    ∃ a c, M = a ++ ins :: c ∧ A = P ++ a ∧ B = c ++ R := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨a', hP, hr⟩ | ⟨c', hA, hr⟩
  · subst hP
    have : a' = [] := List.eq_nil_of_length_eq_zero (by simp at h1; omega)
    subst this
    cases M with
    | nil => simp at h2
    | cons m M' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr
      exact ⟨[], M', by simp [hr.1], by simp, hr.2⟩
  · subst hA
    rcases List.append_eq_append_iff.1 hr with ⟨a', hc, -⟩ | ⟨c'', hM, hr'⟩
    · subst hc; simp at h2; omega
    · cases c'' with
      | nil => subst hM; simp at h2
      | cons m c3 =>
        simp only [List.cons_append, List.cons.injEq] at hr'
        exact ⟨c', c3, by rw [hM, hr'.1], rfl, hr'.2⟩

/-! ## The frame of a spill round -/

/-- Instructions of `F` that read a fresh variable count as live in `liveBefore` at their cut
(`SpillLiveness.LiveCond` at the live set after them). -/
def LiveReaders (O F : XFunction) (L : Liveness) : Prop :=
  ∀ (i : Nat) (b : XBlock) (A : List XInstruction) (ins : XInstruction) (B : List XInstruction),
    F.blocks[i]? = some b → b.instructions = A ++ ins :: B →
    ∀ x, O.variables.size ≤ x → LUse ins x →
      LiveCond F (B.foldr (liveBefore F) (L.after[i]?.getD {})) ins

/-- The recorded block runs and the visit order of a spill round
(`SpillOrder.insertSpills_ordered`). -/
structure Frame (O F : XFunction) (spilled : IndexSet) (maxAge : Nat) where
  runs : Nat → SpillState × SpillState
  ord : Nat → Nat
  size : F.blocks.size = O.blocks.size
  ran : ∀ j, j < O.blocks.size → SpillIncoming.Ran O F spilled maxAge j (runs j)
  link : ∀ j, j < O.blocks.size → (runs j).1.equations = [] ∨
    (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
      ord p < ord j ∧ (runs j).1.equations = (runs p).2.equations)
  fresh : ∀ j, j < O.blocks.size → ∀ e ∈ (runs j).1.equations, O.variables.size ≤ e.temporary
  le : ∀ j k, j < O.blocks.size → k < O.blocks.size → ord j < ord k →
    (runs j).2.variables.size ≤ (runs k).1.variables.size
  inj : ∀ j k, j < O.blocks.size → k < O.blocks.size → ord j = ord k → j = k

theorem frame_of {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (h : insertSpills O spilled round = .ok (F, n)) :
    Nonempty (Frame O F spilled (SpillTraversal.roundAge round)) := by
  let V := O.variables.size
  have hinvOf : ∀ s : SpillState, V ≤ s.variables.size → (∀ e ∈ s.equations, V ≤ e.temporary) →
      SpillLiveness.Inv V SpillShape.NoAllow s := fun s h1 h2 => ⟨h1, fun e he => .inl (h2 e he)⟩
  obtain ⟨rec, ord, hsz, hall, hle, hinj⟩ := SpillOrder.insertSpills_ordered
    (fun E => ∀ e ∈ E, V ≤ e.temporary) (fun _ he => by simp at he)
    (fun index block _ s0 s1 hs0 hc hP hr => by
      have := SpillLiveness.forM_spill_track (V := V) spilled (SpillTraversal.roundAge round) (touchesOutside block)
        block.instructions [] s0 ⟨hinvOf s0 hs0 hP, by simp [hc]⟩
      rw [hr] at this
      exact fun e he => (this.1.2 e he).elim id False.elim) h
  exact ⟨⟨rec, ord, hsz, fun j hj => (hall j hj).1, fun j hj => (hall j hj).2.1,
    fun j hj => (hall j hj).2.2, hle, hinj⟩⟩

section Frame

variable {O F : XFunction} {spilled : IndexSet} {maxAge : Nat} (fr : Frame O F spilled maxAge)
include fr

theorem Frame.lt_of_F {i : Nat} {b : XBlock} (hb : F.blocks[i]? = some b) : i < O.blocks.size := by
  have := (Array.getElem?_eq_some_iff.1 hb).1; have := fr.size; omega

theorem Frame.block_F {p : Nat} (hp : p < O.blocks.size) : ∃ c, F.blocks[p]? = some c :=
  ⟨_, Array.getElem?_eq_getElem (by rw [fr.size]; exact hp)⟩

theorem Frame.rec_ok : Rec O F spilled maxAge fr.runs := fun j b hb => by
  have hj := fr.lt_of_F hb
  refine ⟨fr.ran j hj, ?_⟩
  rcases fr.link j hj with h | ⟨hs, p, bp, hbp, hjp, -, hE⟩
  · exact .inl h
  · exact .inr ⟨hs, p, bp, hbp, hjp, fr.block_F (Array.getElem?_eq_some_iff.1 hbp).1, hE⟩

theorem Frame.eqsLt (hO : OrigVars O) {j : Nat} (hj : j < O.blocks.size) :
    EqsLt O.variables.size (fr.runs j).1 ∧ EqsLt O.variables.size (fr.runs j).2 :=
  ordered_eqsLt hO (fun j hj => ⟨fr.ran j hj, fr.link j hj⟩) fr.le j hj

/-- A window of the frame: `CrossingCount.Win` for the recorded runs. -/
abbrev Window (i : Nat) (pre : List XInstruction) (J : XInstruction)
    (rest Fpre seg Fpost : List XInstruction) (s s' : SpillState) : Prop :=
  CrossingCount.Win O F spilled maxAge fr.runs i pre J rest Fpre seg Fpost s s'

theorem Frame.window_of {i : Nat} {b0 : XBlock} {pre : List XInstruction} {J : XInstruction}
    {rest : List XInstruction} {s : SpillState} (hb0 : O.blocks[i]? = some b0)
    (hsplit : b0.instructions = pre ++ J :: rest)
    (hpre : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (fr.runs i).1 = .ok ((), s)) :
    ∃ Fpre seg Fpost s', Window fr i pre J rest Fpre seg Fpost s s' := by
  let V := O.variables.size
  have hinvOf : ∀ s : SpillState, V ≤ s.variables.size → (∀ e ∈ s.equations, V ≤ e.temporary) →
      SpillLiveness.Inv V SpillShape.NoAllow s := fun s h1 h2 => ⟨h1, fun e he => .inl (h2 e he)⟩
  have hj : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  obtain ⟨b0', b, hb0', hb, hc, hrun, hcode, hv1, hv2, -⟩ := fr.ran i hj
  have hPj := fr.fresh i hj
  rw [hb0] at hb0'; cases hb0'
  rw [← SpillStep.blockTouches_eq hb0, hsplit] at hrun
  obtain ⟨s1, hpre1, hrest⟩ := SpillWindows.run_forM_append pre (J :: rest) hrun
  rw [hpre] at hpre1; cases hpre1
  obtain ⟨s', hJ, hpost⟩ := SpillWindows.run_forM_cons hrest
  have h0 := SpillLiveness.forM_spill_track (V := V) spilled maxAge (SpillStep.blockTouches O i) pre [] (fr.runs i).1
    ⟨hinvOf _ hv1 hPj, by simp [hc]⟩
  rw [hpre] at h0
  have h1 := SpillLiveness.spillStep_track (V := V) (C := s.code.toList) spilled maxAge (SpillStep.blockTouches O i) J s
    (SpillLiveness.Track.start h0.1)
  rw [hJ] at h1
  obtain ⟨hinv1, seg, hseg, -⟩ := h1
  have h2 := SpillLiveness.forM_spill_track (V := V) spilled maxAge (SpillStep.blockTouches O i) rest s'.code.toList s'
    ⟨hinv1, rfl⟩
  rw [hpost] at h2
  obtain ⟨-, N, hN, hsegs⟩ := h2
  have hs0s : (fr.runs i).1.variables.size ≤ s.variables.size :=
    SpillIncoming.run_size_le spilled maxAge _ pre _ _ hpre
  have hss' : s.variables.size ≤ s'.variables.size := SpillWindows.spill_size_le spilled maxAge _ J s s' hJ
  have hs's1 : s'.variables.size ≤ (fr.runs i).2.variables.size :=
    SpillIncoming.run_size_le spilled maxAge _ rest _ _ hpost
  refine ⟨s.code.toList, seg, N, s', ⟨⟨b0, hb0, hsplit⟩, ⟨b, hb, ?_⟩, hJ, ⟨rfl, hseg⟩,
    ⟨(fr.runs i).2, hpost, ?_⟩, hsegs, Nat.le_trans hv1 hs0s, hss', Nat.le_trans hs's1 hv2⟩, hpre⟩
  · rw [hcode, hN, hseg]
  · rw [hN, hseg]

/-- **W1. Every instruction of the rewritten function lies in a window.** -/
theorem Frame.window_of_position {i : Nat} {b : XBlock} {A B : List XInstruction}
    {ins : XInstruction} (hb : F.blocks[i]? = some b) (hcode : b.instructions = A ++ ins :: B) :
    ∃ pre J rest Fpre seg Fpost s s' a c, Window fr i pre J rest Fpre seg Fpost s s' ∧
      seg = a ++ ins :: c ∧ A = Fpre ++ a ∧ B = c ++ Fpost := by
  have hj := fr.lt_of_F hb
  obtain ⟨b0, b', hb0, hb', hc, hrun, hbc, -⟩ := fr.ran i hj
  rw [hb] at hb'; cases hb'
  rw [← SpillStep.blockTouches_eq hb0] at hrun
  have key : ∀ (L pre : List XInstruction) (t : SpillState), b0.instructions = pre ++ L →
      (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (fr.runs i).1 = .ok ((), t) →
      t.code.toList.length ≤ A.length →
      ∃ pre J rest Fpre seg Fpost s s' a c, Window fr i pre J rest Fpre seg Fpost s s' ∧
        seg = a ++ ins :: c ∧ A = Fpre ++ a ∧ B = c ++ Fpost := by
    intro L
    induction L with
    | nil =>
      intro pre t hs ht hlen
      rw [List.append_nil] at hs
      rw [← hs, hrun] at ht; cases ht
      rw [← hbc, hcode] at hlen; simp at hlen; omega
    | cons J rest ih =>
      intro pre t hs ht hlen
      obtain ⟨Fpre, seg, Fpost, s', hw⟩ := fr.window_of hb0 hs ht
      by_cases hlt : A.length < (Fpre ++ seg).length
      · obtain ⟨b'', hb'', hbi⟩ := hw.exp.block
        rw [hb] at hb''; cases hb''
        rw [hcode] at hbi
        have hF : Fpre = t.code.toList := hw.exp.code.1.symm
        obtain ⟨a, c, h1, h2, h3⟩ := split3 hbi (by rw [hF]; exact hlen) hlt
        exact ⟨pre, J, rest, Fpre, seg, Fpost, t, s', a, c, hw, h1, h2, h3⟩
      · exact ih (pre ++ [J]) s' (by rw [hs]; simp)
          (forM_append_ok pre [J] ht (forM_single hw.exp.run))
          (by rw [hw.exp.code.2]; omega)
  exact key b0.instructions [] (fr.runs i).1 (by simp) rfl (by simp [hc])

/-- **W1**, as `CrossingCount.Covers`. -/
theorem Frame.covers : CrossingCount.Covers O F spilled maxAge fr.runs :=
  fun _ _ _ _ _ hb hcode => fr.window_of_position hb hcode

theorem Frame.end_le {i : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s1 : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s1) :
    s1.variables.size ≤ (fr.runs i).2.variables.size :=
  SpillIncoming.run_size_le spilled maxAge _ rest _ _ (expansion_rest fr.rec_ok hw.exp hw.run).2.1

theorem Frame.start_le {i : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s1 : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s1) :
    (fr.runs i).1.variables.size ≤ s.variables.size :=
  SpillIncoming.run_size_le spilled maxAge _ pre _ _ hw.run

theorem Frame.before_le {i i' : Nat} {pre pre' : List XInstruction} {J J' : XInstruction}
    {rest Fpre seg Fpost rest' Fpre' seg' Fpost' : List XInstruction} {s s1 t t1 : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s1)
    (hw' : Window fr i' pre' J' rest' Fpre' seg' Fpost' t t1)
    (h : fr.ord i < fr.ord i' ∨ (i = i' ∧ ∃ m, pre' = pre ++ J :: m)) :
    s1.variables.size ≤ t.variables.size := by
  obtain ⟨b0, hb0, -⟩ := hw.exp.orig
  obtain ⟨b0', hb0', -⟩ := hw'.exp.orig
  have hi := (Array.getElem?_eq_some_iff.1 hb0).1
  have hi' := (Array.getElem?_eq_some_iff.1 hb0').1
  rcases h with h | ⟨rfl, m, rfl⟩
  · have := fr.le i i' hi hi' h
    have := fr.end_le hw
    have := fr.start_le hw'
    omega
  · obtain ⟨u, h1, h2⟩ := SpillWindows.run_forM_append pre (J :: m) hw'.run
    rw [hw.run] at h1; cases h1
    obtain ⟨u', h3, h4⟩ := SpillWindows.run_forM_cons h2
    rw [hw.exp.run] at h3; cases h3
    exact SpillIncoming.run_size_le spilled maxAge _ m _ _ h4

theorem Frame.same_pre {i i' : Nat} {pre pre' : List XInstruction} {J J' : XInstruction}
    {rest Fpre seg Fpost rest' Fpre' seg' Fpost' : List XInstruction} {s s1 t t1 : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s1)
    (hw' : Window fr i' pre' J' rest' Fpre' seg' Fpost' t t1) {x : Nat}
    (hx : CrossingCount.In s s1 x) (hx' : CrossingCount.In t t1 x) : i = i' ∧ pre = pre' := by
  obtain ⟨b0, hb0, hs⟩ := hw.exp.orig
  obtain ⟨b0', hb0', hs'⟩ := hw'.exp.orig
  have hi := (Array.getElem?_eq_some_iff.1 hb0).1
  have hi' := (Array.getElem?_eq_some_iff.1 hb0').1
  unfold CrossingCount.In at hx hx'
  have hord : fr.ord i = fr.ord i' := by
    rcases Nat.lt_trichotomy (fr.ord i) (fr.ord i') with h | h | h
    · have := fr.before_le hw hw' (.inl h); omega
    · exact h
    · have := fr.before_le hw' hw (.inl h); omega
  have := fr.inj i i' hi hi' hord
  subst this
  refine ⟨rfl, ?_⟩
  rw [hb0] at hb0'; cases hb0'
  rw [hs] at hs'
  rcases List.append_eq_append_iff.1 hs' with ⟨a', hp, hr⟩ | ⟨c', hp, hr⟩
  · cases a' with
    | nil => simp at hp; first | exact hp | exact hp.symm
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have := fr.before_le hw hw' (.inr ⟨rfl, m, hp⟩); omega
  · cases c' with
    | nil => simp at hp; first | exact hp | exact hp.symm
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have := fr.before_le hw' hw (.inr ⟨rfl, m, hp⟩); omega

theorem Frame.window_unique {i : Nat} {pre : List XInstruction} {J J' : XInstruction}
    {rest Fpre seg Fpost rest' Fpre' seg' Fpost' : List XInstruction} {s s1 t t1 : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s1)
    (hw' : Window fr i pre J' rest' Fpre' seg' Fpost' t t1) :
    J = J' ∧ rest = rest' ∧ Fpre = Fpre' ∧ seg = seg' ∧ Fpost = Fpost' ∧ s = t ∧ s1 = t1 := by
  obtain ⟨b0, hb0, hs⟩ := hw.exp.orig
  obtain ⟨b0', hb0', hs'⟩ := hw'.exp.orig
  rw [hb0] at hb0'; cases hb0'
  rw [hs] at hs'
  have h := List.append_cancel_left hs'
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hst : s = t := by
    have := hw'.run; rw [hw.run] at this; cases this; rfl
  subst hst
  have hst1 : s1 = t1 := by
    have := hw'.exp.run; rw [hw.exp.run] at this; cases this; rfl
  subst hst1
  have hF : Fpre = Fpre' := hw.exp.code.1.symm.trans hw'.exp.code.1
  subst hF
  have hseg : seg = seg' := List.append_cancel_left (hw.exp.code.2.symm.trans hw'.exp.code.2)
  subst hseg
  obtain ⟨b, hb, hbi⟩ := hw.exp.block
  obtain ⟨b', hb', hbi'⟩ := hw'.exp.block
  rw [hb] at hb'; cases hb'
  rw [hbi] at hbi'
  exact ⟨rfl, rfl, rfl, rfl, List.append_cancel_left hbi', rfl, rfl⟩

/-- **W2**, as `CrossingCount.Disjoint`. -/
theorem Frame.disjoint : CrossingCount.Disjoint O F spilled maxAge fr.runs := by
  intro i pre J rest Fpre seg Fpost s s' i' pre' J' rest' Fpre' seg' Fpost' t t' x hw hw' hx hx'
  obtain ⟨rfl, rfl⟩ := fr.same_pre hw hw' hx hx'
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := fr.window_unique hw hw'
  exact ⟨rfl, h1, h3, h4, h5, h6, h7⟩

/-! ## Chains of fresh liveness -/

section Chain

variable (hO : OrigVars O) (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks) {L : Liveness}
  (hL : analyzeLiveness F = .ok L) (hpost : PostFixpoint F L)
include hO hpred hcfg hL

/-- A fresh variable live at a cut of block `i` is a temporary of the run's equations there. -/
theorem Frame.live_temps {x i : Nat} (hV : O.variables.size ≤ x) {b0 b : XBlock}
    {pre rest : List XInstruction} {t : SpillState} (hb0 : O.blocks[i]? = some b0)
    (hb : F.blocks[i]? = some b) (hsplit : b0.instructions = pre ++ rest)
    (ht : (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (fr.runs i).1 = .ok ((), t))
    (hx : x ∈ (b.instructions.drop t.code.toList.length).foldr (liveBefore F)
      (L.after[i]?.getD {})) :
    x ∈ temps t.equations ∧ x < t.variables.size := by
  have hj : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  obtain ⟨b0', b', hb0', hb', -, hrun, hbc, -⟩ := fr.ran i hj
  rw [hb0] at hb0'; cases hb0'
  rw [hb] at hb'; cases hb'
  rw [← SpillStep.blockTouches_eq hb0, hsplit] at hrun
  obtain ⟨t', h1, h2⟩ := SpillWindows.run_forM_append pre rest hrun
  rw [ht] at h1; cases h1
  have hrestV : ∀ J ∈ rest, ∀ y ∈ instrVars J, y < O.variables.size := fun J hJ =>
    hO i b0 hb0 J (by rw [hsplit]; exact List.mem_append_right _ hJ)
  have hpreV : ∀ J ∈ pre, ∀ y ∈ instrVars J, y < O.variables.size := fun J hJ =>
    hO i b0 hb0 J (by rw [hsplit]; exact List.mem_append_left _ hJ)
  obtain ⟨-, hbf⟩ := block_fresh F spilled maxAge O.variables.size _ rest t (fr.runs i).2 hrestV h2
  have hmem := visStart_sub maxAge rest _ (hbf (L.after[i]?.getD {})
    (fun y hy hVy => temps_trim 3 maxAge _ (live_after fr.rec_ok hpred hcfg hO
      ((LiveLeast.analyzeLiveness_live hL i y).2 hy) hVy)) x (by rw [← hbc]; exact hx) hV)
  refine ⟨hmem, ?_⟩
  have hE := run_eqsLt spilled maxAge _ _ pre _ _ hpreV ht (fr.eqsLt hO hj).1
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
  exact hE e he hV

include hpost in
/-- **The chain, at a cut.** -/
theorem Frame.chain_cut {x : Nat} (hV : O.variables.size ≤ x) :
    ∀ n i, fr.ord i = n → ∀ m (pre : List XInstruction), pre.length = m →
      ∀ (b0 b : XBlock) (rest : List XInstruction) (t : SpillState),
      O.blocks[i]? = some b0 → F.blocks[i]? = some b → b0.instructions = pre ++ rest →
      (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (fr.runs i).1 = .ok ((), t) →
      x ∈ (b.instructions.drop t.code.toList.length).foldr (liveBefore F) (L.after[i]?.getD {}) →
      ∃ i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0',
        Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0' ∧ CrossingCount.In s0 s0' x ∧
        x ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro i hn m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro pre hm b0 b rest t hb0 hb hsplit ht hx
  have hj : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  obtain ⟨htemps, hlt⟩ := fr.live_temps hO hpred hcfg hL hV hb0 hb hsplit ht hx
  rcases List.eq_nil_or_concat pre with hnil | ⟨pre1, J1, rfl⟩
  · -- block start: follow the equation link to the predecessor
    subst hnil
    have ht0 := forM_nil_run ht
    subst ht0
    obtain ⟨b0', b', hb0', hb', hc, -⟩ := fr.ran i hj
    rw [hb] at hb'; cases hb'
    rw [hc] at hx
    simp only [List.length_nil, List.drop_zero] at hx
    have hbefore := (hpost i b hb).2 x hx
    rcases fr.link i hj with h0 | ⟨-, p, bp, hbp, hip, hord, hE⟩
    · rw [h0] at htemps; simp [temps] at htemps
    · have hp : p < O.blocks.size := (Array.getElem?_eq_some_iff.1 hbp).1
      obtain ⟨bpF, hbpF⟩ := fr.block_F hp
      have hsucc : i ∈ bpF.successors := by rw [successors_eq hcfg hbpF hbp]; exact hip
      have hafter := (hpost p bpF hbpF).1 i hsucc x hbefore
      obtain ⟨bp0, bp', hbp0, hbp', -, hrunp, hbcp, -⟩ := fr.ran p hp
      rw [hbp] at hbp0; cases hbp0
      rw [hbpF] at hbp'; cases hbp'
      rw [← SpillStep.blockTouches_eq hbp] at hrunp
      refine ihn (fr.ord p) (by omega) p rfl _ bp.instructions rfl bp bpF [] (fr.runs p).2 hbp hbpF
        (by simp) hrunp ?_
      rw [hbcp, List.drop_length]; exact hafter
  · -- the previous window of the block
    rw [List.concat_eq_append] at ht hsplit hm
    have hsplit1 : b0.instructions = pre1 ++ J1 :: rest := by rw [hsplit]; simp
    obtain ⟨t1, h1, h2⟩ := SpillWindows.run_forM_append pre1 [J1] ht
    obtain ⟨t2', h3, h4⟩ := SpillWindows.run_forM_cons h2
    have e := forM_nil_run h4
    subst e
    obtain ⟨Fpre1, seg1, Fpost1, s', hw⟩ := fr.window_of hb0 hsplit1 h1
    have e := hw.exp.run
    rw [h3] at e; cases e
    obtain ⟨b'', hb'', hbi⟩ := hw.exp.block
    rw [hb] at hb''; cases hb''
    have hc1 : Fpre1 = t1.code.toList := hw.exp.code.1.symm
    have hc2 : t.code.toList = Fpre1 ++ seg1 := hw.exp.code.2
    have hd : (Fpre1 ++ seg1 ++ Fpost1).drop (Fpre1 ++ seg1).length = Fpost1 := List.drop_left
    rw [hbi, hc2, hd] at hx
    by_cases hin : t1.variables.size ≤ x
    · exact ⟨i, pre1, J1, rest, Fpre1, seg1, Fpost1, t1, t, hw, ⟨hin, hlt⟩, hx⟩
    · have hJ1 : ∀ y ∈ instrVars J1, y < O.variables.size :=
        hO i b0 hb0 J1 (by rw [hsplit1]; exact List.mem_append_right _ (List.mem_cons_self ..))
      obtain ⟨o, z, hcode, hq, -, -, hzf, hzt⟩ := spillStep_shape spilled maxAge _ _ J1 hJ1 t1 () t h3
      cases hex : isExit J1
      · have hz := hzf hex
        subst hz
        have hseg : seg1 = o := by
          rw [hc2, hc1, List.append_nil] at hcode; exact List.append_cancel_left hcode
        have hpreV : ∀ J ∈ pre1, ∀ y ∈ instrVars J, y < O.variables.size := fun J hJ =>
          hO i b0 hb0 J (by rw [hsplit1]; exact List.mem_append_left _ hJ)
        have hE1 := run_eqsLt spilled maxAge _ _ pre1 _ _ hpreV h1 (fr.eqsLt hO hj).1
        have hwb := CrossingCount.spillStep_wb (V0 := O.variables.size) (W := t1.variables.size)
          (C := t1.code.toList) spilled maxAge _ J1 hJ1 t1 rfl rfl hE1 t1 rfl () t h3
        have hsegOf : segOf t1.code.toList t = seg1 := by
          simp only [segOf, hc2, hc1, List.drop_left]
        have hx' : x ∈ (seg1 ++ Fpost1).foldr (liveBefore F) (L.after[i]?.getD {}) := by
          rw [List.foldr_append]
          refine foldr_keep F _ x hx seg1 fun y hy => ⟨(hq y (hseg ▸ hy)).1, fun hd => hin ?_⟩
          exact (hwb.defs x (by rw [hsegOf]; exact List.mem_flatMap.2 ⟨y, hy, hd⟩) hV).1
        refine ihm pre1.length (by simp at hm; omega) pre1 rfl b0 b (J1 :: rest) t1 hb0 hb
          hsplit1 h1 ?_
        rw [hbi, ← hc1, List.append_assoc, List.drop_left]; exact hx'
      · rw [hzt hex] at htemps; simp [temps] at htemps

include hpost in
/-- **W3. The chain.** A fresh variable live at the start of a window's segment was created by
a window at whose end it is live. -/
theorem Frame.window_chain {i : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s') {x : Nat} (hV : O.variables.size ≤ x)
    (hx : x ∈ (seg ++ Fpost).foldr (liveBefore F) (L.after[i]?.getD {})) :
    ∃ i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0',
      Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0' ∧ CrossingCount.In s0 s0' x ∧
      x ∈ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}) := by
  obtain ⟨b0, hb0, hsplit⟩ := hw.exp.orig
  obtain ⟨b, hb, hbi⟩ := hw.exp.block
  refine fr.chain_cut hO hpred hcfg hL hpost hV _ i rfl _ pre rfl b0 b (J :: rest) s hb0 hb hsplit
    hw.run ?_
  rw [hbi, ← hw.exp.code.1, List.append_assoc, List.drop_left]; exact hx

end Chain

/-! ## Chains of equation temporaries -/

section EqChain

variable (hO : OrigVars O)
include hO

/-- **The chain of an equation temporary.** A fresh temporary of the equations at a cut was
created by a window. -/
theorem Frame.eq_chain {x : Nat} (hV : O.variables.size ≤ x) :
    ∀ n i, fr.ord i = n → ∀ m (pre : List XInstruction), pre.length = m →
      ∀ (b0 : XBlock) (rest : List XInstruction) (t : SpillState),
      O.blocks[i]? = some b0 → b0.instructions = pre ++ rest →
      (pre.forM (spillStep spilled maxAge (SpillStep.blockTouches O i))).run (fr.runs i).1 = .ok ((), t) →
      x ∈ temps t.equations →
      ∃ i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0',
        Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0' ∧ CrossingCount.In s0 s0' x := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro i hn m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro pre hm b0 rest t hb0 hsplit ht hx
  have hj : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  rcases List.eq_nil_or_concat pre with hnil | ⟨pre1, J1, rfl⟩
  · subst hnil
    have ht0 := forM_nil_run ht
    subst ht0
    rcases fr.link i hj with h0 | ⟨-, p, bp, hbp, -, hord, hE⟩
    · rw [h0] at hx; simp [temps] at hx
    · have hp : p < O.blocks.size := (Array.getElem?_eq_some_iff.1 hbp).1
      obtain ⟨bp0, -, hbp0, -, -, hrunp, -⟩ := fr.ran p hp
      rw [hbp] at hbp0; cases hbp0
      rw [← SpillStep.blockTouches_eq hbp] at hrunp
      rw [hE] at hx
      exact ihn (fr.ord p) (by omega) p rfl _ bp.instructions rfl bp [] (fr.runs p).2 hbp
        (by simp) hrunp hx
  · rw [List.concat_eq_append] at ht hsplit hm
    have hsplit1 : b0.instructions = pre1 ++ J1 :: rest := by rw [hsplit]; simp
    obtain ⟨t1, h1, h2⟩ := SpillWindows.run_forM_append pre1 [J1] ht
    obtain ⟨t2', h3, h4⟩ := SpillWindows.run_forM_cons h2
    have e := forM_nil_run h4
    subst e
    obtain ⟨Fpre1, seg1, Fpost1, s', hw⟩ := fr.window_of hb0 hsplit1 h1
    have e := hw.exp.run
    rw [h3] at e; cases e
    have hE0 := (fr.eqsLt hO hj).1
    obtain ⟨-, hwb, hft, hseg⟩ := CrossingCount.Win.facts hw hO hE0
    obtain ⟨N, K, hNK, hK, hN⟩ := hft.split
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have hlt : e.temporary < t.variables.size := hwb.eqs e he hV
    have back : e.temporary ∈ temps t1.equations →
        ∃ i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0',
          Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0' ∧
            CrossingCount.In s0 s0' e.temporary := fun h =>
      ihm pre1.length (by simp at hm; omega) pre1 rfl b0 (J1 :: rest) t1 hb0 hsplit1 h1 h
    rw [hNK] at he
    rcases List.mem_append.1 he with he | he
    · rcases (hN e he).2 hV with h | h
      · exact ⟨i, pre1, J1, rest, Fpre1, seg1, Fpost1, t1, t, hw, h, hlt⟩
      · rw [hseg] at h
        rcases CrossingCount.Win.mention hw hO hE0 h hV with h | h
        · exact ⟨i, pre1, J1, rest, Fpre1, seg1, Fpost1, t1, t, hw, h⟩
        · exact back (temps_trim 3 maxAge _ (temps_vis_trim maxAge J1 _ h))
    · refine back ?_
      have h := temps_trim 3 maxAge _ (List.mem_map.2 ⟨e, hK.subset he, rfl⟩)
      cases hb : SpillStep.blockTouches O i
      · rw [hb] at h; exact h
      · rw [hb] at h; simp [temps, SpillStep.clearIf] at h

omit fr hO in
theorem registerTemps_vars {ins : XInstruction} {x : Nat} (h : x ∈ Provenance.registerTemps ins) :
    x ∈ instrVars ins := by
  cases ins <;> simp [Provenance.registerTemps, instrVars] at h ⊢ <;> omega

/-- **W5.** Every fresh member of the degenerate set (an unspillable node) was created by a
window. -/
theorem Frame.window_created (cfg : Config.CompilerConfig) (L : Liveness) {u : Nat}
    (hm : DegenerateOfPeeling.Members F (buildInterference cfg F L) u)
    (hV : O.variables.size ≤ u) :
    ∃ i pre J rest Fpre seg Fpost s s',
      CrossingCount.Win O F spilled maxAge fr.runs i pre J rest Fpre seg Fpost s s' ∧
        CrossingCount.In s s' u := by
  obtain ⟨block, hbl, ins, hins, hx⟩ :=
    UnspillableOrigin.buildInterference_unsp_origin cfg F L u hm.2.1
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.1 hbl
  rw [Array.getElem?_toList] at hget
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hins
  obtain ⟨pre, J, rest, Fpre, seg, Fpost, s, s', a, c, hw, hseg, -, -⟩ :=
    fr.window_of_position hget hAB
  have hj := fr.lt_of_F hget
  have hmem : u ∈ varsL seg := by
    rw [hseg]; exact List.mem_flatMap.2 ⟨ins, by simp, registerTemps_vars hx⟩
  rcases CrossingCount.Win.mention hw hO (fr.eqsLt hO hj).1 hmem hV with h | h
  · exact ⟨i, pre, J, rest, Fpre, seg, Fpost, s, s', hw, h⟩
  · obtain ⟨b0, hb0, hsplit⟩ := hw.exp.orig
    exact fr.eq_chain hO hV _ i rfl _ pre rfl b0 (J :: rest) s hb0 hsplit hw.run
      (temps_trim 3 maxAge _ (temps_vis_trim maxAge J _ h))

end EqChain

/-! ## Variables local to a window -/

section Local

variable (hO : OrigVars O) (hpred : PredWF O) (hcfg : SameCFG F.blocks O.blocks) {L : Liveness}
  (hL : analyzeLiveness F = .ok L) (hpost : PostFixpoint F L)
  (hLR : LiveReaders O F L)
include hO hpred hcfg hL hpost hLR

omit fr hO hpred hcfg hL hpost hLR in
theorem code_prefix {a o z : List XInstruction} {ins : XInstruction} {c : List XInstruction}
    (h : a ++ ins :: c = o ++ z) (hz : z.length ≤ 1) : ∀ y ∈ a, y ∈ o := by
  intro y hy
  have h1 : a <+: o ++ z := ⟨ins :: c, h⟩
  have h2 : o <+: o ++ z := List.prefix_append o z
  have hl : a.length ≤ o.length := by
    have := congrArg List.length h; simp at this; omega
  exact (List.prefix_of_prefix_length_le h1 h2 hl).subset hy

omit hpred hcfg hL hpost in
/-- A fresh variable that a window's instruction mentions, and that the window did not create,
is live at the start of the window's segment. -/
theorem Frame.mention_live {i : Nat} {pre : List XInstruction} {J : XInstruction}
    {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState}
    (hw : Window fr i pre J rest Fpre seg Fpost s s') {a c : List XInstruction}
    {ins : XInstruction} (hseg : seg = a ++ ins :: c) {u : Nat} (hu : u ∈ instrVars ins)
    (hV : O.variables.size ≤ u) (hin : ¬ CrossingCount.In s s' u) :
    u ∈ (seg ++ Fpost).foldr (liveBefore F) (L.after[i]?.getD {}) := by
  obtain ⟨b0, hb0, hsplit⟩ := hw.exp.orig
  have hj : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  have hE0 := (fr.eqsLt hO hj).1
  obtain ⟨-, hwb, -, hsegOf⟩ := CrossingCount.Win.facts hw hO hE0
  have hJ : ∀ y ∈ instrVars J, y < O.variables.size :=
    hO i b0 hb0 J (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨o, z, hcode, hq, hmz, hz1, -, -⟩ := spillStep_shape spilled maxAge _ _ J hJ s () s' hw.exp.run
  have hoz : seg = o ++ z := by
    rw [hw.exp.code.2, hw.exp.code.1.symm, List.append_assoc] at hcode
    exact List.append_cancel_left hcode
  have hmen : MentionOK O.variables.size ins := by
    have : ins ∈ o ++ z := by rw [← hoz, hseg]; simp
    rcases List.mem_append.1 this with h | h
    · exact (hq ins h).2
    · exact hmz ins h
  have hdef : ∀ y ∈ seg, u ∉ xtlDefs y := fun y hy hd =>
    hin (hwb.defs u (by rw [hsegOf]; exact List.mem_flatMap.2 ⟨y, hy, hd⟩) hV)
  have hvars : u ∈ varsL seg := by rw [hseg]; exact List.mem_flatMap.2 ⟨ins, by simp, hu⟩
  have hlt : u < s.variables.size := by
    rcases CrossingCount.Win.mention hw hO hE0 hvars hV with h | h
    · exact absurd h hin
    · exact CrossingCount.Win.vis_lt hw hO hE0 h hV
  have huse : LUse ins u := by
    rcases hmen u hu hV with h | h
    · exact absurd h (hdef ins (by rw [hseg]; simp))
    · exact h
  obtain ⟨b, hb, hbi⟩ := hw.exp.block
  have hpos : b.instructions = (Fpre ++ a) ++ ins :: (c ++ Fpost) := by rw [hbi, hseg]; simp
  have hlive := live_exact F _ ins (hLR i b _ ins _ hb hpos u hV huse) u (.inr huse)
  rw [hseg, List.append_assoc, List.foldr_append, List.cons_append, List.foldr_cons]
  refine foldr_keep F _ u hlive a fun y hy => ⟨?_, hdef y (by rw [hseg]; simp [hy])⟩
  have hyo := code_prefix
    (by rw [← hseg, hoz] : a ++ ins :: c = o ++ z) hz1 y hy
  exact (hq y hyo).1

/-- Under a window `k0` that created `u` with `u` dead at its end, an instruction mentioning
`u` lies in `k0`'s segment. -/
theorem Frame.mention_here {i0 : Nat} {pre0 : List XInstruction} {J0 : XInstruction}
    {rest0 Fpre0 seg0 Fpost0 : List XInstruction} {s0 s0' : SpillState}
    (hw0 : Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0') {u : Nat}
    (hin0 : CrossingCount.In s0 s0' u) (hV : O.variables.size ≤ u)
    (hdead : u ∉ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {}))
    {i : Nat} {b : XBlock} {A B : List XInstruction} {ins : XInstruction}
    (hb : F.blocks[i]? = some b) (hcode : b.instructions = A ++ ins :: B)
    (hu : u ∈ instrVars ins) :
    i = i0 ∧ ∃ a c, seg0 = a ++ ins :: c ∧ A = Fpre0 ++ a ∧ B = c ++ Fpost0 := by
  obtain ⟨pre, J, rest, Fpre, seg, Fpost, s, s', a, c, hw, hseg, hA, hB⟩ :=
    fr.window_of_position hb hcode
  by_cases hin : CrossingCount.In s s' u
  · obtain ⟨rfl, -, rfl, rfl, rfl, -, -⟩ := fr.disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hw0 hin hin0
    exact ⟨rfl, a, c, hseg, hA, hB⟩
  · have hl := fr.mention_live hO hLR hw hseg hu hV hin
    obtain ⟨i1, pre1, J1, rest1, Fpre1, seg1, Fpost1, s1, s1', hw1, hin1, hl1⟩ :=
      fr.window_chain hO hpred hcfg hL hpost hw hV hl
    obtain ⟨rfl, -, -, -, rfl, -, -⟩ :=
      fr.disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw1 hw0 hin1 hin0
    exact absurd hl1 hdead

/-- **W4.** A fresh variable created by a window and dead at its end is local to the window. -/
theorem Frame.window_local (hmach : ∀ m, machineIndex m < O.variables.size)
    {i0 : Nat} {pre0 : List XInstruction} {J0 : XInstruction}
    {rest0 Fpre0 seg0 Fpost0 : List XInstruction} {s0 s0' : SpillState}
    (hw0 : Window fr i0 pre0 J0 rest0 Fpre0 seg0 Fpost0 s0 s0') {u : Nat}
    (hin0 : CrossingCount.In s0 s0' u) (hV : O.variables.size ≤ u)
    (hdead : u ∉ Fpost0.foldr (liveBefore F) (L.after[i0]?.getD {})) :
    LocalCompetitors.Local F L u i0 Fpre0 seg0 Fpost0 := by
  obtain ⟨b0, hb0, -⟩ := hw0.exp.orig
  have hj : i0 < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  have here := @Frame.mention_here _ _ _ _ fr hO hpred hcfg L hL hpost hLR _ _ _ _ _ _ _ _ _ hw0 u
    hin0 hV hdead
  obtain ⟨bF, hbF, hbi⟩ := hw0.exp.block
  refine ⟨hw0.exp.block, ?_, ?_, hdead, ?_, fun m h => by have := hmach m; omega⟩
  · intro i b hb ins hins hu
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hins
    exact (here hb hAB hu).1
  · intro ins hins hu
    rcases List.mem_append.1 hins with h | h
    · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem h
      obtain ⟨-, a, c, -, hA, -⟩ := here hbF
        (by rw [hbi, hPQ]; simp : bF.instructions = P ++ ins :: (Q ++ seg0 ++ Fpost0)) hu
      rw [hPQ] at hA
      have := congrArg List.length hA
      simp only [List.length_append, List.length_cons] at this; omega
    · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem h
      obtain ⟨-, a, c, hseg, hA, -⟩ := here hbF
        (by rw [hbi, hPQ]; simp : bF.instructions = (Fpre0 ++ seg0 ++ P) ++ ins :: Q) hu
      have h1 := congrArg List.length hA
      have h2 := congrArg List.length hseg
      simp only [List.length_append, List.length_cons] at h1 h2; omega
  · intro hx
    have hS : ∀ y ∈ L.after[i0]?.getD {}, O.variables.size ≤ y → LiveLeast.LiveA F i0 y :=
      fun y hy _ => (LiveLeast.analyzeLiveness_live hL i0 y).2 hy
    have hvis := d3_before fr.rec_ok hpred hcfg hO hw0.exp hw0.run _ hS u hx hV
    have := CrossingCount.Win.vis_lt hw0 hO (fr.eqsLt hO hj).1 hvis hV
    exact absurd hin0.1 (by omega)

end Local

end Frame

end CompCert4Lean.Allocator.Complete.SpillChains
