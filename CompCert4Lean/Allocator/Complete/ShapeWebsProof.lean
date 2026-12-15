import CompCert4Lean.Allocator.Complete.ShapeWebs
import CompCert4Lean.Allocator.Complete.SpillProvenance
import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.RangeOrigins
import CompCert4Lean.Allocator.Complete.EntryLiveRoots
import CompCert4Lean.Allocator.Complete.EntryObligation

set_option autoImplicit false

/-!
# Web disjointness at definitions (proof of `ShapeWebs.DefWebs`)

`defWebs` proves `ShapeWebs.DefWebs` with no premises.

* A non-root holding the key of the defined register `res` at the end of a covered operation or
  load block: either no instruction of the block defines a root labelled with that key (then
  `holdsClose` filters it, `lostDefs`), or past the last such definition every non-root holding
  the key was defined there or after, or is the source of the spill making it (`holds_block`,
  `nonRoot_end`). The block shape (`final_shape`: `makeBlock_shape`, `dce_block`, `spill_block`)
  puts that last definition at or after the block's operation or load.
* A root labelled with the key and live at the end is the defined root (`EntryLiveRoots.live_roots`
  and `SplitStable.splitRanges_stable`), which the block then defines after its operation.

## Spill rounds: what one rewritten instruction emits

`Run m R`: every successful run of `m` from `s` to `s'` with result `a` satisfies `R s a s'`.
-/

namespace CompCert4Lean.Allocator.Complete.ShapeWebsProof

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

/-- Successful runs of `m` relate start state, result and end state by `R`. -/
def Run {α : Type} (m : SpillM α) (R : SpillState → α → SpillState → Prop) : Prop :=
  ∀ s a s', m.run s = .ok (a, s') → R s a s'

namespace Run

theorem bind {α β : Type} {m : SpillM α} {f : α → SpillM β} {R : SpillState → α → SpillState → Prop}
    {R' : α → SpillState → β → SpillState → Prop} (h1 : Run m R) (h2 : ∀ a, Run (f a) (R' a)) :
    Run (m >>= f) (fun s b s'' => ∃ a s', R s a s' ∧ R' a s' b s'') := by
  intro s b s'' h
  simp only [StateT.run_bind] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok r =>
      obtain ⟨a, s'⟩ := r
      rw [hm] at h
      exact ⟨a, s', h1 s a s' hm, h2 a s' b s'' h⟩

/-- A run of `spillStep` from a run of `spillInstruction` between the clears. -/
theorem spillStep {sp : IndexSet} {age : Nat} {b : Bool} {x : XInstruction}
    {P : SpillState → Unit → SpillState → Prop} (h : Run (spillInstruction sp age x) P)
    (hP : ∀ s s1, P (SpillStep.clearIf b s) () s1 → P s () (SpillStep.clearIf b s1)) :
    Run (CompCert4Lean.Allocator.Complete.spillStep sp age b x) P := fun s _ _ hr => by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run hr
  exact hP s s1 (h _ () s1 h1)

theorem pure {α : Type} (a : α) : Run (Pure.pure a : SpillM α) (fun s b s' => b = a ∧ s' = s) := by
  intro s b s' h
  simp only [StateT.run_pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem modify (f : SpillState → SpillState) :
    Run (modify f : SpillM Unit) (fun s _ s' => s' = f s) := by
  intro s b s' h
  simp only [StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem get : Run (get : SpillM SpillState) (fun s b s' => b = s ∧ s' = s) := by
  intro s b s' h
  simp only [StateT.run_get, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem mono {α : Type} {m : SpillM α} {R R' : SpillState → α → SpillState → Prop} (h : Run m R)
    (hR : ∀ s a s', R s a s' → R' s a s') : Run m R' :=
  fun s a s' hr => hR s a s' (h s a s' hr)

theorem throw {α : Type} (e : String) (R : SpillState → α → SpillState → Prop) :
    Run (throw e : SpillM α) R := by
  intro s b s' hr
  simp [StateT.run, MonadExcept.throw, MonadExceptOf.throw, throwThe, StateT.lift, bind,
    Except.bind] at hr
  cases hr

end Run

theorem run_spillTemporary (v : Nat) :
    Run (spillTemporary v) (fun s t s' => t = s.variables.size ∧ ∃ x : Variable,
      s' = { s with variables := s.variables.push x }) := by
  intro s t s' h
  obtain ⟨info, -, h1, h2⟩ := Provenance.spillTemporary_run v s t s' h
  exact ⟨h1, _, h2⟩

theorem run_emitSpill (x : XInstruction) :
    Run (emitSpill x) (fun s _ s' => s' = { s with code := s.code.push x }) :=
  Run.modify _

theorem run_killValue (v : Nat) :
    Run (killValue v) (fun s _ s' => s' = { s with equations := killEquation v s.equations }) :=
  Run.modify _

theorem run_rememberValue (v t : Nat) :
    Run (rememberValue v t) (fun s _ s' =>
      s' = { s with equations := { value := v, temporary := t } :: s.equations }) :=
  Run.modify _

/-- What reloading `v` does: nothing new (the value itself, or a reused temporary of one of its
equations), or a fresh reload. -/
def ReloadR (v : Nat) (s : SpillState) (r : Nat) (s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧
    ((s'.code = s.code ∧ s'.equations = s.equations ∧
        (r = v ∨ ∃ e ∈ s.equations, e.value = v ∧ e.temporary = r)) ∨
      (s'.code = s.code.push (.reload v r) ∧ r = s.variables.size ∧
        s'.equations = { value := v, temporary := r } :: s.equations))

theorem run_reloadValue (spilled : IndexSet) (v : Nat) :
    Run (reloadValue spilled v) (ReloadR v) := by
  unfold reloadValue
  split
  · exact (Run.pure _).mono fun s a s' ⟨h1, h2⟩ => by
      subst h2; exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl, .inl h1⟩⟩
  · refine (Run.bind (R' := fun st s1 a s' => s1 = st → ReloadR v s1 a s') Run.get
      fun st => ?_).mono fun s a s' ⟨st, s1, ⟨h1, h2⟩, h⟩ => by
        subst h1 h2; exact h rfl
    split
    · rename_i e he
      refine (Run.bind (Run.modify _) fun _ => Run.pure _).mono
        fun s a s' ⟨_, s1, h1, h2, h3⟩ hs => ?_
      subst h1 h2 h3 hs
      have hm := List.mem_of_find?_eq_some he
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨Nat.le_refl _, .inl ⟨rfl, rfl, .inr ⟨e, hm, hp.1, rfl⟩⟩⟩
    · refine (Run.bind (run_spillTemporary v) fun t => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_rememberValue v t) fun _ => Run.pure _).mono
        fun s a s' ⟨t, s1, ⟨ht, x, h1⟩, _, s2, h2, _, s3, h3, h4, h5⟩ hs => ?_
      subst h1 h2 h3 h4 h5 hs ht
      refine ⟨by simp, .inr ⟨rfl, rfl, rfl⟩⟩

/-- Code `o` was appended: only reloads into variables from `n` on. -/
def Reloads (n : Nat) (o : List XInstruction) : Prop :=
  ∀ y ∈ o, ∃ a t, y = .reload a t ∧ n ≤ t

/-- Reloading a list of values appends reloads into fresh variables and prepends equations. -/
def ReloadsR (s : SpillState) (s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧
    (∃ o, s'.code.toList = s.code.toList ++ o ∧ Reloads s.variables.size o) ∧
    ∃ new, s'.equations = new ++ s.equations

theorem run_reloads (spilled : IndexSet) :
    ∀ l : List Nat, Run (l.mapM (reloadValue spilled)) (fun s _ s' => ReloadsR s s')
  | [] => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by
      subst h; exact ⟨Nat.le_refl _, ⟨[], by simp, by simp [Reloads]⟩, [], by simp⟩
  | a :: l => by
      simp only [List.mapM_cons]
      refine (Run.bind (run_reloadValue spilled a) fun r => Run.bind (run_reloads spilled l)
        fun _ => Run.pure _).mono fun s _ s' ⟨r, s1, h1, _, s2, h2, _, h3⟩ => ?_
      obtain ⟨-, rfl⟩ := h3
      obtain ⟨hs2, ⟨o2, ho2, hr2⟩, new2, hn2⟩ := h2
      obtain ⟨hs1, h1⟩ := h1
      refine ⟨Nat.le_trans hs1 hs2, ?_, ?_⟩
      · rcases h1 with ⟨hc, -, -⟩ | ⟨hc, hr, -⟩
        · refine ⟨o2, by rw [ho2, hc], fun y hy => ?_⟩
          obtain ⟨a', t, rfl, ht⟩ := hr2 y hy
          exact ⟨a', t, rfl, Nat.le_trans hs1 ht⟩
        · refine ⟨.reload a r :: o2, by rw [ho2, hc]; simp, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨a, r, rfl, by omega⟩
          · obtain ⟨a', t, rfl, ht⟩ := hr2 y hy
            exact ⟨a', t, rfl, Nat.le_trans hs1 ht⟩
      · rcases h1 with ⟨-, he, -⟩ | ⟨-, -, he⟩
        · exact ⟨new2, by rw [hn2, he]⟩
        · exact ⟨new2 ++ [{ value := a, temporary := r }], by rw [hn2, he]; simp⟩

theorem run_saveValue (spilled : IndexSet) (v : Nat) :
    Run (saveValue spilled v) (fun s r s' => s'.code = s.code ∧
      s.variables.size ≤ s'.variables.size ∧
      ((r = (v, []) ∧ s'.equations = killEquation v s.equations) ∨
        (r = (s.variables.size, [.spill s.variables.size v]) ∧
          s'.equations = { value := v, temporary := s.variables.size } :: killEquation v s.equations))) := by
  unfold saveValue
  refine (Run.bind (R' := fun _ s1 r s' => s'.code = s1.code ∧
      s1.variables.size ≤ s'.variables.size ∧
      ((r = (v, []) ∧ s'.equations = s1.equations) ∨
        (r = (s1.variables.size, [.spill s1.variables.size v]) ∧
          s'.equations = { value := v, temporary := s1.variables.size } :: s1.equations)))
    (run_killValue v) fun _ => ?_).mono fun s r s' ⟨_, s1, h1, h⟩ => by
    subst h1; exact h
  split
  · exact (Run.pure _).mono fun s r s' ⟨h1, h2⟩ => by
      subst h1 h2; exact ⟨rfl, Nat.le_refl _, .inl ⟨rfl, rfl⟩⟩
  · refine (Run.bind (run_spillTemporary v) fun t => Run.bind (run_rememberValue v t) fun _ =>
      Run.pure _).mono fun s r s' ⟨t, s1, ⟨ht, x, h1⟩, _, s2, h2, h3, h4⟩ => ?_
    subst h1 h2 h3 h4 ht
    exact ⟨rfl, by simp, .inr ⟨rfl, rfl⟩⟩

theorem run_forM_emit : ∀ l : List XInstruction,
    Run (l.forM emitSpill) (fun s _ s' => s' = { s with code := s.code ++ l.toArray })
  | [] => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by subst h; simp
  | x :: l => by
      unfold List.forM
      refine (Run.bind (run_emitSpill x) fun _ => run_forM_emit l).mono
        fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
      subst h1 h2
      cases s
      simp

theorem run_trim (maxAge : Nat) :
    Run (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
      SpillM Unit) (fun s _ s' => s' = { s with equations := trimEquations 3 maxAge s.equations }) :=
  Run.modify _

/-! ### Operations and loads -/

/-- Every definition of `o` is in `D` or fresh (from `n` on). -/
def DefsIn (n : Nat) (D : List Nat) (o : List XInstruction) : Prop :=
  ∀ y ∈ o, ∀ z ∈ SlotSeparation.instrDefs y, z ∈ D ∨ n ≤ z

/-- The rewriting of an operation or load into `a` ends with the operation `w` defining `d'`:
either `d' = a`, or a spill of `d'` into `a` follows. -/
def OpEnd (a d' : Nat) (o : List XInstruction) : Prop :=
  ∃ pre w, ShapeKeys.isDefInstr w = true ∧ SlotSeparation.instrDefs w = [d'] ∧
    ((d' = a ∧ o = pre ++ [w]) ∨ o = pre ++ [w, .spill d' a])

/-- Every reload equation of `a` has temporary `d'`. -/
def EqPost (a d' : Nat) (eqs : List Equation) : Prop :=
  ∀ e ∈ eqs, e.value = a → e.temporary = d'

/-- What spilling an operation or load into `a` does. -/
def OpR (a : Nat) (s s' : SpillState) : Prop :=
  s.variables.size ≤ s'.variables.size ∧ ∃ o, s'.code.toList = s.code.toList ++ o ∧
    DefsIn s.variables.size [a] o ∧ ∃ d', OpEnd a d' o ∧ EqPost a d' s'.equations

theorem killEquation_mem {v : Nat} {eqs : List Equation} {e : Equation} (h : e ∈ killEquation v eqs) :
    e.value ≠ v ∧ e.temporary ≠ v := by
  simp only [killEquation, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h.2

theorem eqPost_kill (a d' : Nat) (eqs : List Equation) : EqPost a d' (killEquation a eqs) :=
  fun e he hv => absurd hv (killEquation_mem he).1

theorem eqPost_remember (a t : Nat) (eqs : List Equation) :
    EqPost a t ({ value := a, temporary := t } :: killEquation a eqs) := by
  intro e he hv
  rcases List.mem_cons.1 he with rfl | he
  · rfl
  · exact absurd hv (killEquation_mem he).1

theorem reloads_defsIn {n m : Nat} {o : List XInstruction} (h : Reloads m o) (hm : n ≤ m)
    (D : List Nat) : DefsIn n D o := by
  intro y hy z hz
  obtain ⟨a, t, rfl, ht⟩ := h y hy
  simp only [SlotSeparation.instrDefs, List.mem_singleton] at hz
  exact .inr (by omega)

theorem defsIn_append {n : Nat} {D : List Nat} {o o' : List XInstruction} (h : DefsIn n D o)
    (h' : DefsIn n D o') : DefsIn n D (o ++ o') := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · exact h' y hy

theorem defsIn_cons {n : Nat} {D : List Nat} {y : XInstruction} {o : List XInstruction}
    (hy : ∀ z ∈ SlotSeparation.instrDefs y, z ∈ D ∨ n ≤ z) (h : DefsIn n D o) :
    DefsIn n D (y :: o) := by
  intro y' hy'
  rcases List.mem_cons.1 hy' with rfl | hy'
  · exact hy
  · exact h y' hy'

theorem defsIn_nil (n : Nat) (D : List Nat) : DefsIn n D [] := fun _ h => nomatch h

/-- The tail of the general case: save the result, emit the operation, then the spill. -/
theorem run_saveEmit (spilled : IndexSet) (a : Nat) (mk : Nat → XInstruction)
    (hmk : ∀ r, ShapeKeys.isDefInstr (mk r) = true ∧ SlotSeparation.instrDefs (mk r) = [r]) :
    Run (do
        let (result, after) ← saveValue spilled a
        emitSpill (mk result)
        after.forM emitSpill)
      (fun s _ s' => OpR a s s') := by
  refine (Run.bind (run_saveValue spilled a) fun p => Run.bind (run_emitSpill (mk p.1)) fun _ =>
    run_forM_emit p.2).mono fun s _ s' ⟨p, s1, ⟨hc, hs, hp⟩, _, s2, h2, h3⟩ => ?_
  subst h2 h3
  refine ⟨by simpa using hs, ?_⟩
  rcases hp with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · refine ⟨[mk a], by simp [hc], ?_, a, ⟨[], mk a, (hmk a).1, (hmk a).2, .inl ⟨rfl, rfl⟩⟩, ?_⟩
    · exact defsIn_cons (fun z hz => by rw [(hmk a).2] at hz; exact .inl hz) (defsIn_nil _ _)
    · simpa [he] using eqPost_kill a a s.equations
  · refine ⟨[mk s.variables.size, .spill s.variables.size a], by simp [hc], ?_, s.variables.size,
      ⟨[], mk s.variables.size, (hmk _).1, (hmk _).2, .inr rfl⟩, ?_⟩
    · refine defsIn_cons (fun z hz => ?_) (defsIn_cons (fun z hz => ?_) (defsIn_nil _ _))
      · rw [(hmk _).2, List.mem_singleton] at hz; exact .inr (by omega)
      · simp only [SlotSeparation.instrDefs, List.mem_singleton] at hz; exact .inl (by simp [hz])
    · simpa [he] using eqPost_remember a s.variables.size s.equations

theorem defsIn_mono {n m : Nat} {D : List Nat} {o : List XInstruction} (h : DefsIn m D o)
    (hnm : n ≤ m) : DefsIn n D o := fun y hy z hz => (h y hy z hz).imp id (by omega)

theorem OpR.prefix {a : Nat} {s s1 s' : SpillState} (hs : s.variables.size ≤ s1.variables.size)
    (o0 : List XInstruction) (hc : s1.code.toList = s.code.toList ++ o0)
    (hd : DefsIn s.variables.size [a] o0) (h : OpR a s1 s') : OpR a s s' := by
  obtain ⟨hs', o, ho, hdo, d', ⟨pre, w, hw, hwd, hend⟩, hep⟩ := h
  refine ⟨Nat.le_trans hs hs', o0 ++ o, by rw [ho, hc, List.append_assoc],
    defsIn_append hd (defsIn_mono hdo hs), d', ⟨o0 ++ pre, w, hw, hwd, ?_⟩, hep⟩
  rcases hend with ⟨h1, h2⟩ | h2
  · exact .inl ⟨h1, by rw [h2, List.append_assoc]⟩
  · exact .inr (by rw [h2, List.append_assoc])

theorem OpR.of_reloads {a : Nat} {s s1 s' : SpillState} (h1 : ReloadsR s s1) (h : OpR a s1 s') :
    OpR a s s' := by
  obtain ⟨hs, ⟨o0, hc, hr⟩, -⟩ := h1
  exact OpR.prefix hs o0 hc (reloads_defsIn hr (Nat.le_refl _) _) h

theorem run_spill_load (spilled : IndexSet) (maxAge : Nat) (chunk : Common.AST.memory_chunk)
    (addr : X86.Op.addressing) (args : List Nat) (a : Nat) :
    Run (spillInstruction spilled maxAge (.load chunk addr args a)) (fun s _ s' => OpR a s s') := by
  unfold spillInstruction
  refine (Run.bind (run_trim maxAge) fun _ => Run.bind (run_reloads spilled args) fun args' =>
    run_saveEmit spilled a (fun r => .load chunk addr args' r) fun _ => ⟨rfl, rfl⟩).mono
    fun s _ s' ⟨_, s1, h1, args', s2, h2, h3⟩ => ?_
  subst h1
  exact (OpR.of_reloads h2 h3 :)

theorem run_spill_op (spilled : IndexSet) (maxAge : Nat) (op : X86.Op.operation) (args : List Nat)
    (a : Nat) :
    Run (spillInstruction spilled maxAge (.op op args a)) (fun s _ s' => OpR a s s') := by
  unfold spillInstruction
  refine (Run.bind (R' := fun _ s1 _ s' => OpR a s1 s') (run_trim maxAge) fun _ => ?_).mono
    fun s _ s' ⟨_, s1, h1, h⟩ => by subst h1; exact (h :)
  dsimp only
  split
  · rename_i first rest htwo
    split
    · -- neither spilled
      refine (Run.bind (run_reloads spilled rest) fun rest' => Run.bind (run_emitSpill _) fun _ =>
        run_killValue a).mono fun s _ s' ⟨rest', s1, h1, _, s2, h2, h3⟩ => ?_
      subst h2 h3
      refine OpR.of_reloads h1 ⟨by simp, [.op op (first :: rest') a], by simp, ?_, a,
        ⟨[], _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, eqPost_kill a a _⟩
      exact defsIn_cons (fun z hz => .inl (by simpa [SlotSeparation.instrDefs] using hz))
        (defsIn_nil _ _)
    · -- result spilled, first not
      refine (Run.bind (run_spillTemporary a) fun t => Run.bind (run_reloads spilled rest)
        fun rest' => Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_killValue a) fun _ =>
        run_rememberValue a t).mono
        fun s _ s' ⟨t, s1, ⟨ht, x, h1⟩, rest', s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6, h7⟩ => ?_
      subst h1 h3 h4 h5 h6 h7 ht
      obtain ⟨hs2, ⟨o0, hc0, hr0⟩, -⟩ := h2
      refine ⟨by simp at hs2 ⊢; omega, o0 ++ [.move first s.variables.size,
          .op op (s.variables.size :: rest') s.variables.size, .spill s.variables.size a],
        by simp at hc0 ⊢; rw [hc0]; simp, ?_, s.variables.size,
        ⟨o0 ++ [.move first s.variables.size], .op op (s.variables.size :: rest') s.variables.size,
          rfl, rfl, .inr (by simp)⟩,
        eqPost_remember a _ _⟩
      refine defsIn_append (reloads_defsIn hr0 (by simp) _) ?_
      refine defsIn_cons (fun z hz => .inr ?_) (defsIn_cons (fun z hz => .inr ?_)
        (defsIn_cons (fun z hz => .inl ?_) (defsIn_nil _ _))) <;>
        simp [SlotSeparation.instrDefs] at hz ⊢ <;> omega
    · -- first spilled, result not
      refine (Run.bind (run_killValue a) fun _ => Run.bind (run_rememberValue first a) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_reloads spilled rest) fun rest' =>
        Run.bind (run_emitSpill _) fun _ => run_killValue a).mono
        fun s _ s' ⟨_, s1, h1, _, s2, h2, _, s3, h3, rest', s4, h4, _, s5, h5, h6⟩ => ?_
      subst h1 h2 h3 h5 h6
      obtain ⟨hs4, ⟨o0, hc0, hr0⟩, -⟩ := h4
      refine ⟨by simpa using hs4, [.move first a] ++ o0 ++ [.op op (a :: rest') a],
        by simp at hc0 ⊢; rw [hc0]; simp, ?_, a, ⟨[.move first a] ++ o0, _, rfl, rfl,
          .inl ⟨rfl, rfl⟩⟩, eqPost_kill a a _⟩
      refine defsIn_append (defsIn_append (defsIn_cons (fun z hz => .inl ?_) (defsIn_nil _ _))
        (reloads_defsIn hr0 (by simp) _)) (defsIn_cons (fun z hz => .inl ?_) (defsIn_nil _ _)) <;>
        simpa [SlotSeparation.instrDefs] using hz
    · -- both spilled
      refine (Run.bind (run_spillTemporary a) fun t => Run.bind (run_rememberValue first t) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_reloads spilled rest) fun rest' =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_killValue a) fun _ => Run.bind (run_killValue t) fun _ =>
        run_rememberValue a t).mono
        fun s _ s' ⟨t, s1, ⟨ht, x, h1⟩, _, s2, h2, _, s3, h3, rest', s4, h4, _, s5, h5, _, s6, h6,
          _, s7, h7, _, s8, h8, h9⟩ => ?_
      subst h1 h2 h3 h5 h6 h7 h8 h9 ht
      obtain ⟨hs4, ⟨o0, hc0, hr0⟩, -⟩ := h4
      refine ⟨by simp at hs4 ⊢; omega, [.reload first s.variables.size] ++ o0 ++
          [.op op (s.variables.size :: rest') s.variables.size, .spill s.variables.size a],
        by simp at hc0 ⊢; rw [hc0]; simp, ?_, s.variables.size,
        ⟨[.reload first s.variables.size] ++ o0, .op op (s.variables.size :: rest') s.variables.size,
          rfl, rfl, .inr (by simp)⟩, ?_⟩
      · refine defsIn_append (defsIn_append (defsIn_cons (fun z hz => .inr ?_) (defsIn_nil _ _))
          (reloads_defsIn hr0 (by simp) _)) (defsIn_cons (fun z hz => .inr ?_)
          (defsIn_cons (fun z hz => .inl ?_) (defsIn_nil _ _))) <;>
          simp [SlotSeparation.instrDefs] at hz ⊢ <;> omega
      · intro e he hv
        rcases List.mem_cons.1 he with rfl | he
        · rfl
        · exact absurd hv (killEquation_mem (List.mem_filter.1 he).1).1
  · refine (Run.bind (R' := fun _ s1 _ s' => OpR a s1 s') (run_reloads spilled _)
      fun args' => ?_).mono fun s _ s' ⟨args', s1, h1, h2⟩ => OpR.of_reloads h1 h2
    have h := run_saveEmit spilled a (fun r => .op op args' r) fun _ => ⟨rfl, rfl⟩
    have e : (do
        let x ← saveValue spilled a
        emitSpill (.op op args' x.fst)
        x.snd.forM emitSpill : SpillM Unit) = (do
        let (result, after) ← saveValue spilled a
        emitSpill (.op op args' result)
        after.forM emitSpill) :=
      congrArg (bind _) (funext fun x => by cases x; rfl)
    rw [e]; exact h

/-! ### Moves and branches -/

theorem mem_trim {e : Equation} : ∀ (n maxAge : Nat) (eqs : List Equation),
    e ∈ trimEquations n maxAge eqs → ∃ e' ∈ eqs, e'.value = e.value ∧ e'.temporary = e.temporary
  | 0, _, _, h => by simp [trimEquations] at h
  | _ + 1, _, [], h => by simp [trimEquations] at h
  | n + 1, maxAge, e0 :: rest, h => by
      simp only [trimEquations] at h
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨e0, List.mem_cons_self .., rfl, rfl⟩
        · obtain ⟨e', he', h1, h2⟩ := mem_trim n maxAge rest h
          exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
      · simp at h

/-- What rewriting `move a d` emits. -/
def MoveO (a d : Nat) (s : SpillState) (o : List XInstruction) : Prop :=
  o = [.move a d] ∨
    (∃ r, o = [.spill r d] ∧ (r = a ∨ ∃ e ∈ s.equations, e.value = a ∧ e.temporary = r)) ∨
    (∃ r, o = [.reload a r, .spill r d] ∧ r = s.variables.size)

theorem run_spill_move (spilled : IndexSet) (maxAge : Nat) (a d : Nat) :
    Run (spillInstruction spilled maxAge (.move a d)) (fun s _ s' =>
      s.variables.size ≤ s'.variables.size ∧
        ∃ o, s'.code.toList = s.code.toList ++ o ∧ MoveO a d s o) := by
  unfold spillInstruction
  refine (Run.bind (R' := fun _ s1 _ s' => s1.variables.size ≤ s'.variables.size ∧
      ∃ o, s'.code.toList = s1.code.toList ++ o ∧
        (o = [.move a d] ∨ (∃ r, o = [.spill r d] ∧ (r = a ∨ ∃ e ∈ s1.equations, e.value = a ∧
          e.temporary = r)) ∨ (∃ r, o = [.reload a r, .spill r d] ∧ r = s1.variables.size)))
      (run_trim maxAge) fun _ => ?_).mono fun s _ s' ⟨_, s1, h1, h⟩ => by
    subst h1
    obtain ⟨hs, o, hc, ho⟩ := h
    refine ⟨hs, o, hc, ?_⟩
    rcases ho with ho | ⟨r, ho, hr⟩ | ho
    · exact .inl ho
    · refine .inr (.inl ⟨r, ho, ?_⟩)
      rcases hr with hr | ⟨e, he, h1, h2⟩
      · exact .inl hr
      · obtain ⟨e', he', h1', h2'⟩ := mem_trim _ _ _ he
        exact .inr ⟨e', he', h1'.trans h1, h2'.trans h2⟩
    · exact .inr (.inr ho)
  dsimp only
  split
  · refine (Run.bind (Run.modify (fun state : SpillState => { state with equations := [] })) fun _ =>
      Run.bind (run_emitSpill _) fun _ =>
        Run.modify (fun state : SpillState => { state with equations := [] })).mono
      fun s _ s' ⟨_, s1, h1, _, s2, h2, h3⟩ => ?_
    subst h1 h2 h3
    exact ⟨Nat.le_refl _, [.move a d], by simp, .inl rfl⟩
  split
  · refine (Run.bind (run_reloadValue spilled a) fun r => Run.bind (run_emitSpill _) fun _ =>
      Run.bind (run_killValue d) fun _ => run_rememberValue d r).mono
      fun s _ s' ⟨r, s1, h1, _, s2, h2, _, s3, h3, h4⟩ => ?_
    subst h2 h3 h4
    obtain ⟨hs, ⟨hc, -, hr⟩ | ⟨hc, rfl, -⟩⟩ := h1
    · exact ⟨by simpa using hs, [.spill r d], by simp [hc], .inr (.inl ⟨r, rfl, hr⟩)⟩
    · exact ⟨by simpa using hs, [.reload a s.variables.size, .spill s.variables.size d],
        by simp [hc], .inr (.inr ⟨_, rfl, rfl⟩)⟩
  · refine (Run.bind (run_emitSpill _) fun _ => run_killValue d).mono
      fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
    subst h1 h2
    exact ⟨Nat.le_refl _, [.move a d], by simp, .inl rfl⟩

theorem run_spill_branch (spilled : IndexSet) (maxAge : Nat) (n : Backend.RTL.node) :
    Run (spillInstruction spilled maxAge (.branch n)) (fun s _ s' =>
      s.variables.size ≤ s'.variables.size ∧ s'.code.toList = s.code.toList ++ [.branch n]) := by
  unfold spillInstruction
  refine (Run.bind (run_trim maxAge) fun _ => run_emitSpill _).mono
    fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
  subst h1 h2
  exact ⟨Nat.le_refl _, by simp⟩


/-! ### A whole block -/

theorem forM_append' (l1 l2 : List XInstruction) (f : XInstruction → SpillM Unit) :
    (l1 ++ l2).forM f = (l1.forM f >>= fun _ => l2.forM f) := by simp

theorem forM_cons' (a : XInstruction) (l : List XInstruction) (f : XInstruction → SpillM Unit) :
    (a :: l).forM f = (f a >>= fun _ => l.forM f) := by simp

theorem forM_nil' (f : XInstruction → SpillM Unit) :
    ([] : List XInstruction).forM f = (Pure.pure () : SpillM Unit) := by simp

theorem run_spill_def (spilled : IndexSet) (maxAge : Nat) {x : XInstruction} {a : Nat}
    (hx : ShapeKeys.isDefInstr x = true) (hd : SlotSeparation.instrDefs x = [a]) :
    Run (spillInstruction spilled maxAge x) (fun s _ s' => OpR a s s') := by
  cases x <;> simp [ShapeKeys.isDefInstr, SlotSeparation.instrDefs] at hx hd
  · subst hd; exact run_spill_op _ _ _ _ _
  · subst hd; exact run_spill_load _ _ _ _ _ _

theorem run_step_move (spilled : IndexSet) (maxAge : Nat) (b : Bool) (a d : Nat) :
    Run (spillStep spilled maxAge b (.move a d)) (fun s _ s' =>
      s.variables.size ≤ s'.variables.size ∧
        ∃ o, s'.code.toList = s.code.toList ++ o ∧ MoveO a d s o) :=
  Run.spillStep (run_spill_move spilled maxAge a d) fun s s1 h => by
    cases b
    · exact h
    · obtain ⟨h1, o, hc, hm⟩ := h
      refine ⟨h1, o, hc, ?_⟩
      rcases hm with hm | ⟨r, ho, hr | ⟨e, he, -⟩⟩ | hm
      · exact .inl hm
      · exact .inr (.inl ⟨r, ho, .inl hr⟩)
      · simp at he
      · exact .inr (.inr hm)

theorem run_step_branch (spilled : IndexSet) (maxAge : Nat) (b : Bool) (n : Backend.RTL.node) :
    Run (spillStep spilled maxAge b (.branch n)) (fun s _ s' =>
      s.variables.size ≤ s'.variables.size ∧ s'.code.toList = s.code.toList ++ [.branch n]) :=
  Run.spillStep (run_spill_branch spilled maxAge n) fun _ _ h => by cases b <;> exact h

theorem run_step_def (spilled : IndexSet) (maxAge : Nat) (b : Bool) {x : XInstruction} {a : Nat}
    (hx : ShapeKeys.isDefInstr x = true) (hd : SlotSeparation.instrDefs x = [a]) :
    Run (spillStep spilled maxAge b x) (fun s _ s' => OpR a s s') :=
  Run.spillStep (run_spill_def spilled maxAge hx hd) fun _ _ h => by
    cases b
    · exact h
    · obtain ⟨h1, o, hc, hdo, d', he, -⟩ := h
      exact ⟨h1, o, hc, hdo, d', he, fun e he => by simp at he⟩

section Block

variable (NR : Nat → Prop) (N : Nat)

/-- Code whose definitions are all non-roots. -/
def AllNR (o : List XInstruction) : Prop := ∀ y ∈ o, ∀ z ∈ SlotSeparation.instrDefs y, NR z

theorem allNR_append {o o' : List XInstruction} (h : AllNR NR o) (h' : AllNR NR o') :
    AllNR NR (o ++ o') := fun y hy => by
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy
  · exact h' y hy

variable {NR N}

theorem run_moves (spilled : IndexSet) (maxAge : Nat) (b : Bool) (hN : ∀ z, N ≤ z → NR z) :
    ∀ A : List XInstruction, (∀ y ∈ A, ∃ a d, y = .move a d ∧ NR d) →
      Run (A.forM (spillStep spilled maxAge b)) (fun s _ s' => N ≤ s.variables.size →
        s.variables.size ≤ s'.variables.size ∧
          ∃ o, s'.code.toList = s.code.toList ++ o ∧ AllNR NR o)
  | [], _ => by
      rw [forM_nil']
      exact (Run.pure _).mono fun s _ s' ⟨_, h⟩ _ => by
        subst h; exact ⟨Nat.le_refl _, [], by simp, fun _ h => nomatch h⟩
  | y :: A, hA => by
      obtain ⟨a, d, rfl, hd⟩ := hA _ (List.mem_cons_self ..)
      rw [forM_cons']
      refine (Run.bind (run_step_move spilled maxAge b a d) fun _ =>
        run_moves spilled maxAge b hN A fun y hy => hA y (List.mem_cons_of_mem _ hy)).mono
        fun s _ s' ⟨_, s1, ⟨hs1, o1, hc1, ho1⟩, h2⟩ hN0 => ?_
      obtain ⟨hs2, o2, hc2, ho2⟩ := h2 (by omega)
      refine ⟨by omega, o1 ++ o2, by rw [hc2, hc1, List.append_assoc], allNR_append NR ?_ ho2⟩
      intro y hy z hz
      rcases ho1 with rfl | ⟨r, rfl, -⟩ | ⟨r, rfl, rfl⟩ <;>
        simp at hy <;> (try rcases hy with rfl | rfl) <;>
        (try subst hy) <;> simp [SlotSeparation.instrDefs] at hz <;> subst hz
      all_goals first | exact hd | exact hN _ hN0

/-- The tail of a covered operation or load block after dead-code elimination: just the branch,
the operation, or the operation and the move of its result into the root `v`. -/
def TForm (v : Nat) (T : List XInstruction) : Prop :=
  ∃ n, T = [.branch n] ∨ ∃ x0 a0, ShapeKeys.isDefInstr x0 = true ∧
    SlotSeparation.instrDefs x0 = [a0] ∧
    ((T = [x0, .branch n] ∧ (a0 = v ∨ NR a0)) ∨
      (T = [x0, .move a0 v, .branch n] ∧ NR a0 ∧ a0 ≠ v))

/-- Spills into `v` copy a source defined earlier in the list. -/
def SpillSrc (v : Nat) (L : List XInstruction) : Prop :=
  ∀ p t q, L = p ++ .spill t v :: q → ∃ y ∈ p, t ∈ SlotSeparation.instrDefs y

/-- The shape of a rewritten block, in terms of non-roots `NR` and the root `v`. -/
def DefShapeV (v : Nat) (o : List XInstruction) : Prop :=
  AllNR NR o ∨ ∃ pre x post, o = pre ++ x :: post ∧ ShapeKeys.isDefInstr x = true ∧
    (∀ y ∈ pre, ∀ z ∈ SlotSeparation.instrDefs y, NR z ∨ z = v) ∧
    (∃ y ∈ x :: post, v ∈ SlotSeparation.instrDefs y) ∧
    (∀ y ∈ x :: post, ∀ z ∈ SlotSeparation.instrDefs y, NR z ∨ z = v) ∧
    SpillSrc v (x :: post)

variable (NR) in
theorem spillSrc_append {v : Nat} {L1 L2 : List XInstruction} (h1 : ∀ t, .spill t v ∉ L1)
    (h2 : ∀ p t q, L2 = p ++ .spill t v :: q → ∃ y ∈ L1 ++ p, t ∈ SlotSeparation.instrDefs y) :
    SpillSrc v (L1 ++ L2) := by
  intro p t q h
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', rfl, h'⟩
  · exact h2 a' t q h'
  · cases c' with
    | nil =>
        simp only [List.nil_append] at h'
        obtain ⟨y, hy, ht⟩ := h2 [] t q h'.symm
        exact ⟨y, by simpa using hy, ht⟩
    | cons c c'' =>
        simp only [List.cons_append, List.cons.injEq] at h'
        exact absurd (by rw [h'.1]; simp) (h1 t)

theorem oneSpill {v r t : Nat} {n : Backend.RTL.node} {p q : List XInstruction}
    (h : [XInstruction.spill r v, .branch n] = p ++ .spill t v :: q) : p = [] ∧ t = r := by
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;> simp at h
  exact ⟨rfl, h.1.symm⟩

theorem reloadSpill {v a r t : Nat} {n : Backend.RTL.node} {p q : List XInstruction}
    (h : [XInstruction.reload a r, .spill r v, .branch n] = p ++ .spill t v :: q) :
    p = [.reload a r] ∧ t = r := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, p⟩⟩⟩ <;> simp at h
  exact ⟨by rw [h.1], h.2.1.symm⟩

theorem run_self {α : Type} (m : SpillM α) : Run m (fun s a s' => m.run s = .ok (a, s')) :=
  fun _ _ _ h => h

theorem ne_spill_of_isDef {w : XInstruction} (hw : ShapeKeys.isDefInstr w = true) (t v : Nat) :
    w ≠ .spill t v := by
  rintro rfl; simp [ShapeKeys.isDefInstr] at hw

theorem not_mem_spill_of_isDef {w : XInstruction} (hw : ShapeKeys.isDefInstr w = true) (v : Nat) :
    ∀ t, XInstruction.spill t v ∉ [w] := by
  intro t h; exact ne_spill_of_isDef hw t v (List.mem_singleton.1 h).symm

theorem noSpill_branch {v t : Nat} {n : Backend.RTL.node} {p q : List XInstruction}
    (h : [XInstruction.branch n] = p ++ .spill t v :: q) : False := by
  rcases p with _ | ⟨a, p⟩ <;> simp at h

theorem noSpill_move {v t a d : Nat} {n : Backend.RTL.node} {p q : List XInstruction}
    (h : [XInstruction.move a d, .branch n] = p ++ .spill t v :: q) : False := by
  rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩ <;> simp at h

/-- **Spilling a covered operation or load block** gives `DefShapeV`, and keeps a definition
of `v`. -/
theorem spill_block (spilled : IndexSet) (maxAge : Nat) (b : Bool) (hN : ∀ z, N ≤ z → NR z) {v : Nat}
    {A T : List XInstruction} (hA : ∀ y ∈ A, ∃ a d, y = .move a d ∧ NR d)
    (hT : TForm (NR := NR) v T) {s0 s1 : SpillState} (hs0 : N ≤ s0.variables.size) (hc : s0.code = #[])
    (h : ((A ++ T).forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    DefShapeV (NR := NR) v s1.code.toList ∧
      ((∃ y ∈ T, v ∈ SlotSeparation.instrDefs y) →
        ∃ y ∈ s1.code.toList, v ∈ SlotSeparation.instrDefs y) := by
  rw [forM_append'] at h
  obtain ⟨_, sA, hA', hTrun⟩ := Run.bind (run_moves spilled maxAge b hN A hA) (fun _ => run_self _)
    s0 () s1 h
  obtain ⟨hsA, oA, hcA, hoA⟩ := hA' hs0
  rw [hc] at hcA
  simp only [Array.toList_empty, List.nil_append] at hcA
  have hNA : N ≤ sA.variables.size := by omega
  obtain ⟨n, hT | ⟨x0, a0, hx0, hd0, ⟨rfl, ha0⟩ | ⟨rfl, ha0, hav⟩⟩⟩ := hT
  · subst hT
    rw [forM_cons', forM_nil'] at hTrun
    obtain ⟨_, s2, ⟨-, hc2⟩, _, -, rfl⟩ := Run.bind (run_step_branch spilled maxAge b n)
      (fun _ => Run.pure ()) sA () s1 hTrun
    rw [hc2, hcA]
    refine ⟨.inl (allNR_append NR hoA fun y hy z hz => ?_), fun ⟨y, hy, hvy⟩ => ?_⟩
    · simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hz
    · simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hvy
  · rw [forM_cons', forM_cons', forM_nil'] at hTrun
    obtain ⟨_, sx, hOp, _, s2, ⟨-, hc2⟩, _, -, rfl⟩ := Run.bind (run_step_def spilled maxAge b hx0 hd0)
      (fun _ => Run.bind (run_step_branch spilled maxAge b n) fun _ => Run.pure ()) sA () s1 hTrun
    obtain ⟨hsx, ox, hcx, hdx, d', hend, -⟩ := hOp
    have hox : ∀ y ∈ ox, ∀ z ∈ SlotSeparation.instrDefs y, NR z ∨ z = a0 := fun y hy z hz => by
      rcases hdx y hy z hz with h | h
      · exact .inr (List.mem_singleton.1 h)
      · exact .inl (hN _ (by omega))
    rw [hc2, hcx, hcA]
    by_cases hav : a0 = v
    · subst hav
      clear ha0
      obtain ⟨pre', w, hw, hwd, ⟨rfl, rfl⟩ | rfl⟩ := hend
      · refine ⟨.inr ⟨oA ++ pre', w, [.branch n], by simp, hw, fun y hy z hz => ?_,
          ⟨w, by simp, by simp [hwd]⟩, fun y hy z hz => ?_, ?_⟩, fun _ => ⟨w, by simp, by simp [hwd]⟩⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact .inl (hoA y hy z hz)
          · exact hox y (by simp [hy]) z hz
        · simp at hy
          rcases hy with rfl | rfl
          · exact hox _ (by simp) z hz
          · simp [SlotSeparation.instrDefs] at hz
        · intro p t q h
          rcases p with _ | ⟨a, p⟩
          · simp at h; exact absurd h.1 (ne_spill_of_isDef hw t _)
          · simp at h; exact (noSpill_branch h.2).elim
      · refine ⟨.inr ⟨oA ++ pre', w, [.spill d' a0, .branch n], by simp, hw, fun y hy z hz => ?_,
          ⟨.spill d' a0, by simp, by simp [SlotSeparation.instrDefs]⟩, fun y hy z hz => ?_, ?_⟩,
          fun _ => ⟨.spill d' a0, by simp, by simp [SlotSeparation.instrDefs]⟩⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact .inl (hoA y hy z hz)
          · exact hox y (by simp [hy]) z hz
        · simp at hy
          rcases hy with rfl | rfl | rfl
          · exact hox _ (by simp) z hz
          · simp [SlotSeparation.instrDefs] at hz; exact .inr hz
          · simp [SlotSeparation.instrDefs] at hz
        · refine spillSrc_append (L1 := [w]) (not_mem_spill_of_isDef hw _) fun p t q h => ?_
          obtain ⟨rfl, rfl⟩ := oneSpill h
          exact ⟨w, by simp, by simp [hwd]⟩
    · have ha0 : NR a0 := ha0.resolve_left hav
      refine ⟨.inl (allNR_append NR (allNR_append NR hoA fun y hy z hz => ?_) fun y hy z hz => ?_),
        fun ⟨y, hy, hvy⟩ => ?_⟩
      · rcases hox y hy z hz with h | rfl
        · exact h
        · exact ha0
      · simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hz
      · simp at hy
        rcases hy with rfl | rfl
        · rw [hd0, List.mem_singleton] at hvy; subst hvy; exact absurd rfl hav
        · simp [SlotSeparation.instrDefs] at hvy
  · rw [forM_cons', forM_cons', forM_cons', forM_nil'] at hTrun
    obtain ⟨_, sx, hOp, _, sm, ⟨-, om, hcm, hom⟩, _, s2, ⟨-, hc2⟩, _, -, rfl⟩ :=
      Run.bind (run_step_def spilled maxAge b hx0 hd0) (fun _ =>
        Run.bind (run_step_move spilled maxAge b a0 v) fun _ =>
        Run.bind (run_step_branch spilled maxAge b n) fun _ => Run.pure ()) sA () s1 hTrun
    obtain ⟨hsx, ox, hcx, hdx, d', hend, heq⟩ := hOp
    have hox : AllNR NR ox := fun y hy z hz => by
      rcases hdx y hy z hz with h | h
      · rw [List.mem_singleton.1 h]; exact ha0
      · exact hN _ (by omega)
    -- the move's code defines `v`, and fresh reload temporaries
    have hom1 : ∀ y ∈ om, ∀ z ∈ SlotSeparation.instrDefs y, NR z ∨ z = v := fun y hy z hz => by
      rcases hom with rfl | ⟨r, rfl, -⟩ | ⟨r, rfl, rfl⟩ <;> simp at hy <;>
        (try rcases hy with rfl | rfl) <;> (try subst hy) <;>
        simp [SlotSeparation.instrDefs] at hz <;> subst hz
      all_goals first | exact .inr rfl | exact .inl (hN _ (by omega))
    have hom2 : ∃ y ∈ om, v ∈ SlotSeparation.instrDefs y := by
      rcases hom with rfl | ⟨r, rfl, -⟩ | ⟨r, rfl, rfl⟩
      · exact ⟨_, List.mem_singleton_self _, by simp [SlotSeparation.instrDefs]⟩
      · exact ⟨_, List.mem_singleton_self _, by simp [SlotSeparation.instrDefs]⟩
      · exact ⟨.spill sx.variables.size v, by simp, by simp [SlotSeparation.instrDefs]⟩
    rw [hc2, hcm, hcx, hcA]
    refine ⟨.inr ?_, fun _ => by obtain ⟨y, hy, hvy⟩ := hom2; exact ⟨y, by simp [hy], hvy⟩⟩
    obtain ⟨pre', w, hw, hwd, hox'⟩ := hend
    -- `tx`: what follows the operation in its rewriting
    obtain ⟨tx, rfl, htx1, htx2, htx3⟩ : ∃ tx, ox = pre' ++ w :: tx ∧
        (∀ y ∈ tx, ∀ z ∈ SlotSeparation.instrDefs y, NR z) ∧ (∀ t, .spill t v ∉ tx) ∧
        (a0 = d' ∨ ∃ y ∈ tx, a0 ∈ SlotSeparation.instrDefs y) := by
      rcases hox' with ⟨rfl, rfl⟩ | rfl
      · exact ⟨[], by simp, by simp, by simp, .inl rfl⟩
      · refine ⟨[.spill d' a0], by simp, fun y hy z hz => ?_, fun t h => ?_,
          .inr ⟨_, List.mem_singleton_self _, by simp [SlotSeparation.instrDefs]⟩⟩
        · simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hz; subst hz; exact ha0
        · simp at h; exact hav h.2.symm
    have hwd' : ∀ z ∈ SlotSeparation.instrDefs w, NR z := fun z hz =>
      hox w (by simp) z hz
    refine ⟨oA ++ pre', w, tx ++ om ++ [.branch n], by simp, hw, fun y hy z hz => .inl ?_,
      ⟨_, ?_, hom2.choose_spec.2⟩, fun y hy z hz => ?_, ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hoA y hy z hz
      · exact hox y (by simp [hy]) z hz
    · simp [hom2.choose_spec.1]
    · simp only [List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | (hy | hy) | hy
      · exact .inl (hwd' z hz)
      · exact .inl (htx1 y hy z hz)
      · exact hom1 y hy z hz
      · simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hz
    · have e : w :: (tx ++ om ++ [.branch n]) = ([w] ++ tx) ++ (om ++ [.branch n]) := by simp
      rw [e]
      refine spillSrc_append (fun t h => ?_) fun p t q h => ?_
      · rcases List.mem_append.1 h with h | h
        · exact not_mem_spill_of_isDef hw v t h
        · exact htx2 t h
      · rcases hom with rfl | ⟨r, rfl, hr⟩ | ⟨r, rfl, -⟩
        · exact (noSpill_move h).elim
        · obtain ⟨rfl, rfl⟩ := oneSpill h
          have hd : t = a0 ∨ t = d' := by
            rcases hr with hr | ⟨e, he, h1, h2⟩
            · exact .inl hr
            · exact .inr (h2 ▸ heq e he h1)
          rcases hd with rfl | rfl
          · rcases htx3 with rfl | ⟨y, hy, hty⟩
            · exact ⟨w, by simp, by simp [hwd]⟩
            · exact ⟨y, by simp [hy], hty⟩
          · exact ⟨w, by simp, by simp [hwd]⟩
        · obtain ⟨rfl, rfl⟩ := reloadSpill h
          exact ⟨.reload a0 t, by simp, by simp [SlotSeparation.instrDefs]⟩


theorem allNR_moves {A : List XInstruction} (hA : ∀ y ∈ A, ∃ a d, y = .move a d ∧ NR d) :
    AllNR NR A := fun y hy z hz => by
  obtain ⟨a, d, rfl, hd⟩ := hA y hy
  simp [SlotSeparation.instrDefs] at hz; subst hz; exact hd

/-- The round-0 case: the block after dead-code elimination, unspilled. -/
theorem unspilled_shape {v : Nat} {A T : List XInstruction}
    (hA : ∀ y ∈ A, ∃ a d, y = .move a d ∧ NR d) (hT : TForm (NR := NR) v T) :
    DefShapeV (NR := NR) v (A ++ T) ∧
      ((∃ y ∈ T, v ∈ SlotSeparation.instrDefs y) →
        ∃ y ∈ A ++ T, v ∈ SlotSeparation.instrDefs y) := by
  refine ⟨?_, fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_right _ hy, h⟩⟩
  have hAN := allNR_moves hA
  obtain ⟨n, rfl | ⟨x0, a0, hx0, hd0, ⟨rfl, ha0⟩ | ⟨rfl, ha0, hav⟩⟩⟩ := hT
  · exact .inl (allNR_append NR hAN fun y hy z hz => by
      simp at hy; subst hy; simp [SlotSeparation.instrDefs] at hz)
  · by_cases hav : a0 = v
    · subst hav
      refine .inr ⟨A, x0, [.branch n], rfl, hx0, fun y hy z hz => .inl (hAN y hy z hz),
        ⟨x0, by simp, by simp [hd0]⟩, fun y hy z hz => ?_, fun p t q h => ?_⟩
      · simp at hy
        rcases hy with rfl | rfl
        · rw [hd0, List.mem_singleton] at hz; exact .inr hz
        · simp [SlotSeparation.instrDefs] at hz
      · rcases p with _ | ⟨a, p⟩
        · simp at h; exact absurd h.1 (ne_spill_of_isDef hx0 t _)
        · simp at h; exact (noSpill_branch h.2).elim
    · have ha0 : NR a0 := ha0.resolve_left hav
      refine .inl (allNR_append NR hAN fun y hy z hz => ?_)
      simp at hy
      rcases hy with rfl | rfl
      · rw [hd0, List.mem_singleton] at hz; subst hz; exact ha0
      · simp [SlotSeparation.instrDefs] at hz
  · refine .inr ⟨A, x0, [.move a0 v, .branch n], rfl, hx0, fun y hy z hz => .inl (hAN y hy z hz),
      ⟨.move a0 v, by simp, by simp [SlotSeparation.instrDefs]⟩, fun y hy z hz => ?_,
      fun p t q h => ?_⟩
    · simp at hy
      rcases hy with rfl | rfl | rfl
      · rw [hd0, List.mem_singleton] at hz; subst hz; exact .inl ha0
      · simp [SlotSeparation.instrDefs] at hz; exact .inr hz
      · simp [SlotSeparation.instrDefs] at hz
    · rcases p with _ | ⟨a, p⟩
      · simp at h; exact absurd h.1 (ne_spill_of_isDef hx0 t _)
      · simp at h; exact (noSpill_move h.2).elim

end Block


/-! ### Spill rewriting only adds variables -/

/-- `m` never shrinks the variable array. -/
def Grows {α : Type} (m : SpillM α) : Prop :=
  Run m (fun s _ s' => s.variables.size ≤ s'.variables.size)

theorem grows_bind {α β : Type} {m : SpillM α} {f : α → SpillM β} (h1 : Grows m)
    (h2 : ∀ a, Grows (f a)) : Grows (m >>= f) :=
  (Run.bind h1 h2).mono fun _ _ _ ⟨_, _, a, b⟩ => Nat.le_trans a b

theorem grows_pure {α : Type} (a : α) : Grows (Pure.pure a : SpillM α) :=
  (Run.pure a).mono fun _ _ _ ⟨_, h⟩ => by subst h; exact Nat.le_refl _

theorem grows_modify (f : SpillState → SpillState) (hf : ∀ s, (f s).variables = s.variables) :
    Grows (modify f : SpillM Unit) :=
  (Run.modify f).mono fun s _ s' h => by subst h; rw [hf]; exact Nat.le_refl _

theorem grows_throw {α : Type} (e : String) : Grows (throw e : SpillM α) := Run.throw e _

theorem grows_emit (x : XInstruction) : Grows (emitSpill x) := grows_modify _ fun _ => rfl
theorem grows_kill (v : Nat) : Grows (killValue v) := grows_modify _ fun _ => rfl
theorem grows_remember (v t : Nat) : Grows (rememberValue v t) := grows_modify _ fun _ => rfl

theorem grows_map {α β : Type} (g : α → β) {m : SpillM α} (h : Grows m) : Grows (g <$> m) := by
  rw [← bind_pure_comp]; exact grows_bind h fun _ => grows_pure _

theorem grows_reload (spilled : IndexSet) (v : Nat) : Grows (reloadValue spilled v) :=
  (run_reloadValue spilled v).mono fun _ _ _ h => h.1

theorem grows_save (spilled : IndexSet) (v : Nat) : Grows (saveValue spilled v) :=
  (run_saveValue spilled v).mono fun _ _ _ h => h.2.1

theorem grows_mapM {α β : Type} {f : α → SpillM β} (hf : ∀ a, Grows (f a)) :
    ∀ l : List α, Grows (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact grows_pure _
  | a :: l => by
      simp only [List.mapM_cons]
      exact grows_bind (hf a) fun b => grows_bind (grows_mapM hf l) fun bs => grows_pure _

theorem grows_forM {α : Type} {f : α → SpillM PUnit} (hf : ∀ a, Grows (f a)) :
    ∀ l : List α, Grows (l.forM f)
  | [] => grows_pure _
  | a :: l => by
      unfold List.forM
      exact grows_bind (hf a) fun _ => grows_forM hf l

theorem grows_reloadBuiltin (spilled : IndexSet) :
    ∀ a : Common.AST.builtin_arg Nat, Grows (reloadBuiltin spilled a)
  | .BA v => by
      unfold reloadBuiltin
      exact grows_bind (grows_reload spilled v) fun _ => grows_pure _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact grows_bind (grows_reloadBuiltin spilled h) fun _ =>
        grows_bind (grows_reloadBuiltin spilled l) fun _ => grows_pure _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact grows_bind (grows_reloadBuiltin spilled h) fun _ =>
        grows_bind (grows_reloadBuiltin spilled l) fun _ => grows_pure _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact grows_pure _

theorem grows_saveBuiltin (spilled : IndexSet) :
    ∀ r : Common.AST.builtin_res Nat, Grows (saveBuiltin spilled r)
  | .BR v => by
      unfold saveBuiltin
      exact grows_bind (grows_save spilled v) fun _ => grows_pure _
  | .BR_none => by unfold saveBuiltin; exact grows_pure _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact grows_bind (grows_saveBuiltin spilled h) fun _ =>
        grows_bind (grows_saveBuiltin spilled l) fun _ => grows_pure _

theorem grows_spillInstruction (spilled : IndexSet) (maxAge : Nat) (x : XInstruction) :
    Grows (spillInstruction spilled maxAge x) := by
  unfold spillInstruction
  refine grows_bind (grows_modify _ fun _ => rfl) fun _ => ?_
  split
  all_goals repeat' first
    | exact grows_pure _
    | exact grows_throw _
    | exact grows_emit _
    | exact grows_kill _
    | exact grows_remember _ _
    | exact grows_reload _ _
    | exact grows_save _ _
    | exact grows_modify _ fun _ => rfl
    | exact grows_mapM (grows_reload _) _
    | exact grows_mapM (grows_reloadBuiltin _) _
    | exact grows_saveBuiltin _ _
    | exact grows_forM grows_kill _
    | exact grows_forM grows_emit _
    | exact (run_spillTemporary _).mono fun _ _ _ h => by rw [h.2.choose_spec]; simp
    | refine grows_bind ?_ fun _ => ?_
    | refine grows_map _ ?_
    | split

theorem grows_forM_spill (spilled : IndexSet) (maxAge : Nat) (l : List XInstruction) :
    Grows (l.forM (spillInstruction spilled maxAge)) :=
  grows_forM (grows_spillInstruction spilled maxAge) l

theorem grows_forM_step (spilled : IndexSet) (maxAge : Nat) (b : Bool) (l : List XInstruction) :
    Grows (l.forM (spillStep spilled maxAge b)) :=
  grows_forM (fun x => Run.spillStep (grows_spillInstruction spilled maxAge x)
    fun _ _ h => by cases b <;> exact h) l

/-! ## Dead-code elimination of a covered operation or load block -/

section DCE

/-- The step of `eliminateDeadCode`'s fold over a block. -/
def dceStep (fn : XFunction) (ins : XInstruction) (acc : IndexSet × List XInstruction) :
    IndexSet × List XInstruction :=
  (liveBefore fn ins acc.1, eliminateInstruction fn ins acc.1 ++ acc.2)

variable {NR : Nat → Prop}

theorem dce_moves (fn : XFunction) : ∀ (A : List XInstruction),
    (∀ y ∈ A, ∃ a d, y = .move a d ∧ NR d) → ∀ acc : IndexSet × List XInstruction,
      ∃ A', (A.foldr (dceStep fn) acc).2 = A' ++ acc.2 ∧ ∀ y ∈ A', ∃ a d, y = .move a d ∧ NR d
  | [], _, acc => ⟨[], by simp, by simp⟩
  | y :: A, hA, acc => by
      obtain ⟨A', h1, h2⟩ := dce_moves fn A (fun y hy => hA y (List.mem_cons_of_mem _ hy)) acc
      obtain ⟨a, d, rfl, hd⟩ := hA _ (List.mem_cons_self ..)
      simp only [List.foldr_cons, dceStep, eliminateInstruction]
      split
      · exact ⟨.move a d :: A', by rw [h1]; simp, fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨a, d, rfl, hd⟩
          · exact h2 y hy⟩
      · exact ⟨A', by rw [h1]; simp, h2⟩

theorem dce_def (fn : XFunction) {x : XInstruction} {a : Nat} (hx : ShapeKeys.isDefInstr x = true)
    (hd : SlotSeparation.instrDefs x = [a]) (acc : IndexSet × List XInstruction) :
    dceStep fn x acc = (liveBefore fn x acc.1,
      (if acc.1.contains a then [x] else []) ++ acc.2) := by
  cases x <;> simp [ShapeKeys.isDefInstr, SlotSeparation.instrDefs] at hx hd <;> subst hd <;> rfl

theorem dce_tail (fn : XFunction) {v : Nat} {x0 : XInstruction} {a0 : Nat} {n : Backend.RTL.node}
    (hx : ShapeKeys.isDefInstr x0 = true) (hd : SlotSeparation.instrDefs x0 = [a0])
    (hT : (a0 = v ∧ True) ∨ NR a0) (L : IndexSet) :
    let T0 := if a0 = v then [x0, .branch n] else [x0, .move a0 v, .branch n]
    TForm (NR := NR) v (T0.foldr (dceStep fn) (L, [])).2 ∧
      (L.contains v = true → ∃ y ∈ (T0.foldr (dceStep fn) (L, [])).2,
        v ∈ SlotSeparation.instrDefs y) := by
  intro T0
  by_cases hav : a0 = v
  · subst hav
    simp only [T0, ite_true, List.foldr_cons, List.foldr_nil]
    rw [dce_def fn hx hd]
    simp only [dceStep, eliminateInstruction, liveBefore]
    by_cases hc : L.contains a0 = true
    · simp only [hc, ite_true]
      exact ⟨⟨n, .inr ⟨x0, a0, hx, hd, .inl ⟨by simp, .inl rfl⟩⟩⟩,
        fun _ => ⟨x0, by simp, by simp [hd]⟩⟩
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact ⟨⟨n, .inl (by simp)⟩, fun h => absurd h (by simpa using hc)⟩
  · have ha0 : NR a0 := hT.resolve_left fun h => hav h.1
    simp only [T0, hav, ite_false, List.foldr_cons, List.foldr_nil]
    rw [dce_def fn hx hd]
    simp only [dceStep, eliminateInstruction, liveBefore]
    by_cases hkeep : (L.contains v || fixedStack fn a0) = true
    · simp only [hkeep, ite_true, Std.TreeSet.contains_insert, Std.compare_self]
      refine ⟨⟨n, .inr ⟨x0, a0, hx, hd, .inr ⟨by simp, ha0, hav⟩⟩⟩,
        fun _ => ⟨.move a0 v, by simp, by simp [SlotSeparation.instrDefs]⟩⟩
    · have hv : L.contains v = false := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hkeep; exact hkeep.1
      simp only [hkeep, Bool.false_eq_true, ite_false]
      refine ⟨?_, fun h => absurd h (by simp [hv])⟩
      by_cases hc : L.contains a0 = true
      · simp only [hc, ite_true]
        exact ⟨n, .inr ⟨x0, a0, hx, hd, .inl ⟨by simp, .inr ha0⟩⟩⟩
      · simp only [hc, Bool.false_eq_true, ite_false]
        exact ⟨n, .inl (by simp)⟩


theorem foldr_dceStep (fn : XFunction) : ∀ (is : List XInstruction) (acc : IndexSet × List XInstruction),
    is.foldr (fun instruction (after, code) =>
      (liveBefore fn instruction after, eliminateInstruction fn instruction after ++ code)) acc =
    is.foldr (dceStep fn) acc
  | [], _ => rfl
  | i :: is, acc => by
      simp only [List.foldr_cons]
      rw [foldr_dceStep fn is acc]
      rfl

theorem dce_block (fn : XFunction) {v : Nat} {A0 : List XInstruction} {x0 : XInstruction} {a0 : Nat}
    {n : Backend.RTL.node} (hA : ∀ y ∈ A0, ∃ a d, y = .move a d ∧ NR d)
    (hx : ShapeKeys.isDefInstr x0 = true) (hd : SlotSeparation.instrDefs x0 = [a0])
    (hT : a0 = v ∨ NR a0) (L : IndexSet) :
    ∃ A' T', LivenessSound.eliminateBlock fn (A0 ++ (if a0 = v then [x0, .branch n]
        else [x0, .move a0 v, .branch n])) L = A' ++ T' ∧
      (∀ y ∈ A', ∃ a d, y = .move a d ∧ NR d) ∧ TForm (NR := NR) v T' ∧
      (L.contains v = true → ∃ y ∈ T', v ∈ SlotSeparation.instrDefs y) := by
  unfold LivenessSound.eliminateBlock
  rw [foldr_dceStep, List.foldr_append]
  obtain ⟨A', h1, h2⟩ := dce_moves fn A0 hA (List.foldr (dceStep fn) (L, [])
    (if a0 = v then [x0, .branch n] else [x0, .move a0 v, .branch n]))
  have := dce_tail (NR := NR) fn (n := n) hx hd (hT.imp (fun h => ⟨h, trivial⟩) id) L
  exact ⟨A', _, h1, h2, this.1, this.2⟩

end DCE

/-! ## Range-origin labels (the invariant of `RangeOrigins.rangeOrigins_ok`) -/

section Labels
open BudgetAnnotation RangeOrigins

/-- Each `rangeOrigins` label is empty or the single key owning its root. -/
theorem rangeOrigins_labels {t : Trace} {owner : Nat → Option Nat} (h : RangeOrigins.Owned owner t.ranges)
    (hp : RangeOrigins.Good owner t.parameters) {origin : Array (List Nat)}
    (hor : rangeOrigins t = .ok origin)
    (hq : ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
      ∀ k i, m[k]? = some i → ∃ reg, regKey reg = k) :
    ∀ r l, origin[r]? = some l → l = [] ∨
      ∃ k, l = [k] ∧ owner r = some k ∧ ∃ reg, regKey reg = k := by
  have hmaps : ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
      Good owner m := by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hp
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hg := h.entries j
      rw [Array.getElem?_eq_getElem (by simpa using hj)] at hg
      simp only [Option.getD_some, Array.getElem_toList] at hg hm ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hg.1
      · exact hg.2.1
      · exact hg.2.2.1
      · exact hg.2.2.2
  let Inv : Array (List Nat) → Prop := fun origin =>
    ∀ r l, origin[r]? = some l → l = [] ∨
      ∃ k, l = [k] ∧ owner r = some k ∧ ∃ reg, regKey reg = k
  have hinit : Inv (Array.replicate t.function.variables.size []) := by
    intro r l hl
    rw [Array.getElem?_replicate] at hl
    split at hl
    · cases hl; exact .inl rfl
    · cases hl
  have ho : Outcome [] Inv (rangeOrigins t) := by
    unfold rangeOrigins
    refine Outcome.bind (Outcome.forIn Inv _ _ _ hinit fun m hm origin hinv => ?_)
      fun o ho => Outcome.pure ho
    refine Outcome.bind (Outcome.forIn Inv _ _ _ hinv fun p hp' origin hinv => ?_)
      fun o ho => Outcome.pure ho
    obtain ⟨key, index⟩ := p
    have hown : owner (rangeRoot t.ranges.parents index) = some key :=
      (owner_rangeRoot h index).trans (good_of_mem (hmaps m hm) hp')
    dsimp only
    split
    · next hr =>
      refine Outcome.pure fun r l hl => ?_
      simp only [ForInStep.value, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl
      split at hl
      · next he =>
        split at hl
        · cases hl
          exact .inr ⟨key, rfl, he ▸ hown,
            hq m hm key index (Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp')⟩
        · cases hl
      · exact hinv r l hl
    · next previous hr =>
      split
      · next hne =>
        exfalso
        rcases hinv _ _ hr with h1 | ⟨k, h1, h2, -⟩
        · cases h1
        · simp only [List.cons.injEq, and_true] at h1
          subst h1
          rw [hown] at h2
          cases h2
          simp at hne
      · exact Outcome.pure hinv
    · exact Outcome.pure hinv
  exact Outcome.of_ok ho hor

end Labels

/-! ## The initial block of a covered operation or load -/

section MakeBlock

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof EntryLiveRoots

theorem zip_constrain : ∀ (vs : List Nat) (cs : List (Option X86.Machregs.mreg)) (x y : Nat),
    (x, y) ∈ vs.zip (constrainRegisters vs cs) → y = x ∨ ∃ m, y = machineIndex m
  | [], _, x, y, h => by simp [constrainRegisters] at h
  | v :: vs, [], x, y, h => by
      simp only [constrainRegisters] at h
      exact .inl (List.of_mem_zip_self h)
  | v :: vs, c :: cs, x, y, h => by
      simp only [constrainRegisters, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · cases c with
        | none => exact .inl rfl
        | some m => exact .inr ⟨m, rfl⟩
      · exact zip_constrain vs cs x y h
where
  /-- Pairs of `l.zip l` are equal. -/
  List.of_mem_zip_self {l : List Nat} {x y : Nat} (h : (x, y) ∈ l.zip l) : y = x := by
    induction l with
    | nil => simp at h
    | cons a l ih =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · rfl
        · exact ih h

theorem zip_tail_mem {α β : Type} {l : List α} {l' : List β} {p : α × β}
    (h : p ∈ l.tail.zip l'.tail) : p ∈ l.zip l' := by
  cases l <;> cases l' <;> simp_all

theorem defResult_mem {ins : RTL.instruction} {res : reg} (h : ShapeWebs.defResult ins = some res) :
    res ∈ (RTL.instr_defs ins).toList := by
  cases ins <;> simp_all [ShapeWebs.defResult, RTL.instr_defs]

theorem makeBlock_defs {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {ins : RTL.instruction}
    {s s' : BuildState} {code : List XInstruction}
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) (r : reg)
    (hr : r ∈ (RTL.instr_defs ins).toList) : info.definitions.contains (regKey r) = true := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  · rename_i hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    exact hchk.2 r hr
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1

theorem zip_temp {L M : List Nat} {t x y : Nat} (h : (x, y) ∈ L.zip (t :: M.tail)) :
    y = t ∨ (x, y) ∈ L.zip M := by
  cases L with
  | nil => simp at h
  | cons a rest =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨-, rfl⟩ | h
      · exact .inl rfl
      · exact .inr (zip_tail_mem (l := a :: rest) h)

/-- `makeBlock` on a covered operation or load: argument moves into created or fixed
variables, the operation into `a0`, and the move of `a0` into the defined root if they differ. -/
theorem makeBlock_shape {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {ins : RTL.instruction}
    {s s' : BuildState} {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) (hcov : ShapeKeys.Covered ins)
    {res : reg} (hres : ShapeWebs.defResult ins = some res) :
    ∃ A x0 a0 n, code = A ++ (if a0 = defV R info res then [x0, .branch n]
        else [x0, .move a0 (defV R info res), .branch n]) ∧
      ShapeKeys.isDefInstr x0 = true ∧ SlotSeparation.instrDefs x0 = [a0] ∧
      (∀ y ∈ A, ∃ a d, y = .move a d ∧ Gs s s' d) ∧ (a0 = defV R info res ∨ Gs s s' a0) := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  cases ins
  all_goals try (simp [ShapeWebs.defResult] at hres; done)
  case Iload chunk addr args dst succ _ =>
    simp only [ShapeWebs.defResult, Option.some.injEq] at hres
    subst hres
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨[], .load chunk addr (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (defV R info dst), defV R info dst, succ,
      by simp [defV], rfl, rfl, by simp, .inl rfl⟩
  case Iop op args dst succ _ =>
    simp only [ShapeWebs.defResult, Option.some.injEq] at hres
    subst hres
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq; simp [ShapeKeys.Covered, X86.Op.is_move_operation] at hcov
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have fin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ x y, (x, y) ∈ (args.map (useV R info)).zip aa → x ≠ y → Gs s s' y) →
          (ar = defV R info dst ∨ Gs s s' ar) →
          ∃ A x0 a0 n, c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ] =
            A ++ (if a0 = defV R info dst then [x0, .branch n]
              else [x0, .move a0 (defV R info dst), .branch n]) ∧
            ShapeKeys.isDefInstr x0 = true ∧ SlotSeparation.instrDefs x0 = [a0] ∧
            (∀ y ∈ A, ∃ a d, y = .move a d ∧ Gs s s' d) ∧ (a0 = defV R info dst ∨ Gs s s' a0) := by
        intro aa ar c1 c2 hm1 hm2 haa har
        obtain ⟨-, m1, -⟩ := moveList_mem hm1
        refine ⟨c1, .op op aa ar, ar, succ, ?_, rfl, rfl, fun y hy => ?_, har⟩
        · have hc2 : c2 = if ar = defV R info dst then [] else [.move ar (defV R info dst)] := by
            unfold moveList at hm2
            simp only [List.length_singleton, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, List.zip_cons_cons, List.zip_nil_right, pure, Except.pure] at hm2
            cases hm2
            by_cases he : ar = defV R info dst <;> simp [he]
          subst hc2
          by_cases he : ar = defV R info dst <;> simp [he]
        · obtain ⟨a, b, hab, hne, rfl⟩ := m1 y hy
          exact ⟨a, b, rfl, haa a b hab hne⟩
      have hcr : ∀ x y, (x, y) ∈ (args.map (useV R info)).zip
          (constrainRegisters (args.map (useV R info)) (operationConstraints op).1) → x ≠ y →
          Gs s s' y := by
        intro x y hxy hne
        rcases zip_constrain _ _ x y hxy with rfl | ⟨m, rfl⟩
        · exact absurd rfl hne
        · exact Gs.machine hs hP m
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, -⟩ := run_fresh_eq _ h1
        have hts : Gs s s' t := .inl (by omega)
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine fin _ _ c1 c2 hm1 hm2 (fun x y hxy hne => ?_) (.inr hts)
        rcases zip_temp hxy with rfl | hxy
        · exact hts
        · exact hcr x y hxy hne
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine fin _ _ c1 c2 hm1 hm2 hcr ?_
        cases (operationConstraints op).2 with
        | none => exact .inl rfl
        | some m => exact .inr (Gs.machine hs hP m)
    all_goals (rename_i heq; cases heq)

end MakeBlock

/-! ## The trace -/

section TraceParts

open BudgetAnnotation XTLFixed

theorem trace_parts {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context f = .ok t) :
    ∃ types I, Backend.RTLtyping.type_function cfg f = .OK types ∧
      splitLiveRanges f types = .ok (t.ranges, t.parameters, I) ∧
      buildXTL cfg f types = .ok t.initial ∧ analyzeLiveness t.initial = .ok t.initialLiveness ∧
      t.source = f := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · rename_i types htypes
    obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨⟨R, P, I⟩, hs, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨L0, hL0, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨_, I, htypes, hs, hinit, hL0, rfl⟩
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem eliminateDeadCode_entry (fn : XFunction) (L : Liveness) :
    (eliminateDeadCode fn L).1.entry = fn.entry := by
  unfold eliminateDeadCode; rfl

theorem eliminateDeadCode_variables (fn : XFunction) (L : Liveness) :
    (eliminateDeadCode fn L).1.variables = fn.variables := by
  unfold eliminateDeadCode; rfl

end TraceParts

/-! ## Holds through one block

`origin` labels each range root with (at most) one RTL key. A variable is a non-root when its
label is empty. -/

section Holds

open BudgetAnnotation

variable (origin : Array (List Nat))

/-- `z` is not a range root: `holdsOf` reads its entry in the holds map. -/
def NonRoot (z : Nat) : Prop := ∀ l, origin[z]? = some l → l = []

/-- Every label has at most one key (`rangeOrigins` fails otherwise). -/
def Single : Prop := ∀ (z : Nat) (l : List Nat), origin[z]? = some l → l = [] ∨ ∃ k, l = [k]

variable {origin}

theorem holdsOf_nonRoot {z : Nat} (hz : NonRoot origin z) (H : Holds) :
    holdsOf origin H z = H.getD z [] := by
  unfold holdsOf
  split
  · rename_i key rest h; cases hz _ h
  · rfl

theorem mem_getD_map {H : Holds} {f : Nat → List Nat → List Nat} {z k : Nat}
    (h : k ∈ (H.map f).getD z []) : ∃ l, H.getD z [] = l ∧ k ∈ f z l := by
  rw [Std.TreeMap.getD_map] at h
  rw [Std.TreeMap.getD_eq_getD_getElem?]
  cases hz : H[z]? with
  | none => simp [hz] at h
  | some l => simp only [hz, Option.map_some, Option.getD_some] at h; exact ⟨l, rfl, h⟩

/-- What `setHolds` can put in an entry: the old entry, or `keys` at `x`. -/
theorem mem_setHolds {x z k : Nat} {keys : List Nat} {H : Holds}
    (h : k ∈ (setHolds origin x keys H).getD z []) :
    k ∈ H.getD z [] ∨ (z = x ∧ NonRoot origin x ∧ k ∈ keys) := by
  unfold setHolds at h
  cases hx : origin[x]? with
  | none =>
      simp only [hx, Std.TreeMap.getD_insert] at h
      split at h
      · rename_i he
        have : x = z := Std.LawfulEqCmp.eq_of_compare he
        subst this
        exact .inr ⟨rfl, fun l hl => by simp [hx] at hl, h⟩
      · exact .inl h
  | some l =>
      cases l with
      | nil =>
          simp only [hx, Std.TreeMap.getD_insert] at h
          split at h
          · rename_i he
            have : x = z := Std.LawfulEqCmp.eq_of_compare he
            subst this
            exact .inr ⟨rfl, fun l hl => by simp [hx] at hl; exact hl, h⟩
          · exact .inl h
      | cons a b =>
          simp only [hx] at h
          obtain ⟨l, hl, hk⟩ := mem_getD_map h
          subst hl
          exact .inl (List.mem_filter.1 hk).1

/-- Defining a root labelled `[k]` removes `k` from every entry. -/
theorem not_mem_setHolds {x z k : Nat} {keys : List Nat} {H : Holds} (hx : origin[x]? = some [k]) :
    k ∉ (setHolds origin x keys H).getD z [] := by
  intro h
  unfold setHolds at h
  rw [hx] at h
  obtain ⟨l, -, hk⟩ := mem_getD_map h
  simp at hk

/-- A fold of `setHolds` over destination/key pairs. -/
theorem mem_foldSet {k z : Nat} : ∀ (L : List (Nat × List Nat)) (H : Holds),
    k ∈ (L.foldl (fun h (p : Nat × List Nat) => setHolds origin p.1 p.2 h) H).getD z [] →
      (∃ p ∈ L, p.1 = z) ∨ (k ∈ H.getD z [] ∧ ∀ p ∈ L, origin[p.1]? ≠ some [k])
  | [], H, h => .inr ⟨h, by simp⟩
  | p :: L, H, h => by
      rcases mem_foldSet L _ h with ⟨q, hq, rfl⟩ | ⟨h1, h2⟩
      · exact .inl ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · by_cases hp : origin[p.1]? = some [k]
        · exact absurd h1 (not_mem_setHolds hp)
        · rcases mem_setHolds h1 with h1 | ⟨rfl, -, -⟩
          · refine .inr ⟨h1, fun q hq => ?_⟩
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hp
            · exact h2 q hq
          · exact .inl ⟨p, List.mem_cons_self .., rfl⟩

theorem foldSet_nil (L : List Nat) (H : Holds) :
    L.foldl (fun h d => setHolds origin d [] h) H =
      (L.map fun d => (d, ([] : List Nat))).foldl
        (fun h (p : Nat × List Nat) => setHolds origin p.1 p.2 h) H := by
  rw [List.foldl_map]

theorem mem_foldSet_nil {k z : Nat} (L : List Nat) (H : Holds)
    (h : k ∈ (L.foldl (fun h d => setHolds origin d [] h) H).getD z []) :
    z ∈ L ∨ (k ∈ H.getD z [] ∧ ∀ d ∈ L, origin[d]? ≠ some [k]) := by
  rw [foldSet_nil] at h
  rcases mem_foldSet _ _ h with ⟨p, hp, rfl⟩ | ⟨h1, h2⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hp
    exact .inl hd
  · exact .inr ⟨h1, fun d hd => h2 _ (List.mem_map_of_mem hd)⟩

/-- One step: a non-root holding `k` afterwards held it before, is defined by the instruction,
or is the source of a spill into a root labelled `[k]`; in the first case the instruction defines
no root labelled `[k]`. -/
theorem mem_holdsStep {k z : Nat} (hs : Single origin) (hz : NonRoot origin z) (H : Holds)
    (y : XInstruction)
    (hy : ∀ s d a b, y = .parmove s d a b → d.length = s.length) (h : k ∈ (holdsStep origin H y).getD z []) :
    z ∈ SlotSeparation.instrDefs y ∨
      (k ∈ H.getD z [] ∧ ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) ∨
      ∃ w, y = .spill z w ∧ origin[w]? = some [k] := by
  have single : ∀ (x : Nat) (keys : List Nat), k ∈ (setHolds origin x keys H).getD z [] →
      z = x ∨ (k ∈ H.getD z [] ∧ origin[x]? ≠ some [k]) := fun x keys h => by
    by_cases hx : origin[x]? = some [k]
    · exact absurd h (not_mem_setHolds hx)
    · rcases mem_setHolds h with h | ⟨rfl, -⟩
      · exact .inr ⟨h, hx⟩
      · exact .inl rfl
  cases y with
  | move source destination =>
      rcases single _ _ h with rfl | ⟨h, hx⟩
      · exact .inl (by simp [SlotSeparation.instrDefs])
      · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
  | reload source destination =>
      rcases single _ _ h with rfl | ⟨h, hx⟩
      · exact .inl (by simp [SlotSeparation.instrDefs])
      · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
  | op _ _ destination =>
      rcases single _ _ h with rfl | ⟨h, hx⟩
      · exact .inl (by simp [SlotSeparation.instrDefs])
      · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
  | load _ _ _ destination =>
      rcases single _ _ h with rfl | ⟨h, hx⟩
      · exact .inl (by simp [SlotSeparation.instrDefs])
      · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
  | spill temporary value =>
      simp only [holdsStep] at h
      by_cases hv : z = value
      · subst hv; exact .inl (by simp [SlotSeparation.instrDefs])
      rcases mem_setHolds h with h | ⟨rfl, -, h⟩
      · -- `z` is not the spill source
        by_cases hx : origin[value]? = some [k]
        · exact absurd h (not_mem_setHolds hx)
        · rcases mem_setHolds h with h | ⟨rfl, -⟩
          · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
          · exact absurd rfl hv
      · rcases List.mem_append.1 h with h | h
        · rw [holdsOf_nonRoot hz] at h
          by_cases hx : origin[value]? = some [k]
          · exact absurd h (not_mem_setHolds hx)
          · rcases mem_setHolds h with h | ⟨rfl, -⟩
            · exact .inr (.inl ⟨h, by simpa [SlotSeparation.instrDefs] using hx⟩)
            · exact absurd rfl hv
        · have h := (List.mem_filter.1 h).1
          unfold holdsOf at h
          split at h
          · rename_i key rest hkr
            by_cases hx : origin[value]? = some [k]
            · exact .inr (.inr ⟨value, rfl, hx⟩)
            · exfalso
              rcases hs _ _ hkr with hkr' | ⟨k', hk'⟩
              · cases hkr'
              · rw [hk'] at h hkr
                rw [List.mem_singleton.1 h] at hx
                exact hx hkr
          · rename_i hnr
            have hnr' : NonRoot origin value := fun l hl => by
              cases l with
              | nil => rfl
              | cons a b => exact absurd hl (hnr a b)
            unfold setHolds at h
            split at h
            · rename_i d a b hd; exact absurd hd (by intro e; cases hnr' _ e)
            · simp at h
  | parmove sources destinations _ _ =>
      simp only [holdsStep] at h
      rcases mem_foldSet _ _ h with ⟨p, hp, rfl⟩ | ⟨h1, h2⟩
      · exact .inl (by simpa [SlotSeparation.instrDefs] using List.of_mem_zip hp |>.1)
      · refine .inr (.inl ⟨h1, fun w hw => ?_⟩)
        have hl := hy _ _ _ _ rfl
        simp only [SlotSeparation.instrDefs] at hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        have hi' : i < (destinations.zip (sources.map (holdsOf origin H))).length := by
          simp [List.length_zip]; omega
        have := h2 _ (List.getElem_mem hi')
        simpa using this
  | call _ _ _ results =>
      simp only [holdsStep] at h
      rcases mem_foldSet_nil _ _ h with h | ⟨h1, h2⟩
      · exact .inl (by simpa [SlotSeparation.instrDefs] using h)
      · exact .inr (.inl ⟨h1, by simpa [SlotSeparation.instrDefs] using h2⟩)
  | builtin _ _ result =>
      simp only [holdsStep] at h
      rcases mem_foldSet_nil _ _ h with h | ⟨h1, h2⟩
      · exact .inl (by simpa [SlotSeparation.instrDefs] using h)
      · exact .inr (.inl ⟨h1, by simpa [SlotSeparation.instrDefs] using h2⟩)
  | _ => exact .inr (.inl ⟨by simpa [holdsStep] using h, by simp [SlotSeparation.instrDefs]⟩)


/-- Parallel moves list a source for each destination. -/
def ParmovesOK (o : List XInstruction) : Prop :=
  ∀ y ∈ o, ∀ s d a b, y = .parmove s d a b → d.length = s.length

/-- Past the last definition of a root labelled `[k]`, every non-root holding `k` is defined at or
after that definition, or is the source of the spill making it. -/
theorem holds_after_last {k : Nat} (hs : Single origin) {S : List XInstruction} :
    ∀ (q : List XInstruction) (H : Holds),
      (∀ y' ∈ q, ∀ w ∈ SlotSeparation.instrDefs y', origin[w]? ≠ some [k]) → ParmovesOK q →
      (∀ z, NonRoot origin z → k ∈ H.getD z [] → ∃ y' ∈ S, z ∈ SlotSeparation.instrDefs y') →
      (∀ y' ∈ q, y' ∈ S) →
      ∀ z, NonRoot origin z → k ∈ (q.foldl (holdsStep origin) H).getD z [] →
        ∃ y' ∈ S, z ∈ SlotSeparation.instrDefs y'
  | [], H, _, _, hH, _ => hH
  | y :: q, H, hq, hpm, hH, hS => by
      refine holds_after_last hs q _ (fun y' hy' => hq y' (List.mem_cons_of_mem _ hy'))
        (fun y' hy' => hpm y' (List.mem_cons_of_mem _ hy'))
        (fun z hz h => ?_) (fun y' hy' => hS y' (List.mem_cons_of_mem _ hy'))
      rcases mem_holdsStep hs hz H y (hpm y (List.mem_cons_self ..)) h with h | ⟨h, -⟩ | ⟨w, rfl, hw⟩
      · exact ⟨y, hS y (List.mem_cons_self ..), h⟩
      · exact hH z hz h
      · exact absurd hw (hq _ (List.mem_cons_self ..) w (by simp [SlotSeparation.instrDefs]))

theorem holds_block {k : Nat} (hs : Single origin) {pre post p q : List XInstruction}
    {x y : XInstruction} (hxp : x :: post = p ++ y :: q)
    (hy : ∃ w ∈ SlotSeparation.instrDefs y, origin[w]? = some [k])
    (hq : ∀ y' ∈ q, ∀ w ∈ SlotSeparation.instrDefs y', origin[w]? ≠ some [k])
    (hsp : ∀ t w, y = .spill t w → ∃ y' ∈ p, t ∈ SlotSeparation.instrDefs y')
    (hpm : ParmovesOK (pre ++ x :: post)) (H : Holds) (z : Nat) (hz : NonRoot origin z)
    (h : k ∈ ((pre ++ x :: post).foldl (holdsStep origin) H).getD z []) :
    ∃ y' ∈ x :: post, z ∈ SlotSeparation.instrDefs y' := by
  rw [hxp, ← List.append_assoc, List.foldl_append, List.foldl_cons] at h
  rw [hxp, ← List.append_assoc] at hpm
  refine holds_after_last hs q _ hq (fun y' hy' => hpm y' (by simp [hy'])) (fun z hz h => ?_)
    (fun y' hy' => by rw [hxp]; simp [hy']) z hz h
  obtain ⟨w, hw, hwk⟩ := hy
  rcases mem_holdsStep hs hz _ y (hpm y (by simp)) h with h | ⟨-, h⟩ | ⟨w', rfl, -⟩
  · exact ⟨y, by rw [hxp]; simp, h⟩
  · exact absurd hwk (h w hw)
  · obtain ⟨y', hy', ht⟩ := hsp _ _ rfl
    exact ⟨y', by rw [hxp]; simp [hy'], ht⟩


theorem xtlDefs_eq (y : XInstruction) : xtlDefs y = SlotSeparation.instrDefs y := by
  cases y <;> rfl

/-- The last element of a list satisfying `P`, if any. -/
theorem last_split {α : Type} (P : α → Prop) : ∀ L : List α,
    (∀ y ∈ L, ¬ P y) ∨ ∃ p y q, L = p ++ y :: q ∧ P y ∧ ∀ y' ∈ q, ¬ P y'
  | [] => .inl (by simp)
  | a :: L => by
      rcases last_split P L with h | ⟨p, y, q, rfl, hy, hq⟩
      · by_cases ha : P a
        · exact .inr ⟨[], a, L, rfl, ha, h⟩
        · exact .inl fun y hy => by
            rcases List.mem_cons.1 hy with rfl | hy
            · exact ha
            · exact h y hy
      · exact .inr ⟨a :: p, y, q, rfl, hy, hq⟩

/-- The shape of a block realising the definition of a register with key `k`: no root labelled
`[k]` is defined, or every such definition comes at or after an operation or load `x`, and the
source of a spill into such a root is defined between `x` and the spill. -/
def DefShape (k : Nat) (o : List XInstruction) : Prop :=
  (∀ y ∈ o, ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) ∨
  ∃ pre x post, o = pre ++ x :: post ∧ ShapeKeys.isDefInstr x = true ∧
    ((∀ y ∈ x :: post, ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) →
      ∀ y ∈ pre, ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) ∧
    ∀ p t w q, x :: post = p ++ .spill t w :: q → origin[w]? = some [k] →
      ∃ y ∈ p, t ∈ SlotSeparation.instrDefs y

/-- A covered instruction is no self-move: the block realises all its definitions. -/
theorem closedDefs_covered {ins : Backend.RTL.instruction} (h : ShapeKeys.Covered ins) :
    closedDefs ins = (Backend.RTL.instr_defs ins).toList.map regKey := by
  unfold closedDefs selfMove
  cases ins <;> simp only [ShapeKeys.Covered] at h <;> simp [h]

/-- **The non-root case.** A non-root holding `k` at the end of a block whose RTL instruction
defines `k` is defined at or after an operation or load of the block. -/
theorem nonRoot_end {t : Trace} (hs : Single origin) {b : XBlock} {ins : Backend.RTL.instruction}
    (hget : Lib.Maps.PTree.get b.source t.source.fn_code = some ins) {k : Nat}
    (hk : k ∈ closedDefs ins) (hshape : DefShape (origin := origin) k b.instructions)
    (hpm : ParmovesOK b.instructions) (H : Holds) {z : Nat} (hz : NonRoot origin z)
    (h : k ∈ (blockHolds (holdsStep origin) (holdsClose t origin) b H).getD z []) :
    ∃ pre x post, b.instructions = pre ++ x :: post ∧ ShapeKeys.isDefInstr x = true ∧
      ∃ y ∈ x :: post, z ∈ SlotSeparation.instrDefs y := by
  unfold blockHolds holdsClose at h
  rw [hget] at h
  obtain ⟨l, hl, hkl⟩ := mem_getD_map h
  have hz' : (origin[z]?.getD []).isEmpty = true := by
    cases hoz : origin[z]? with
    | none => rfl
    | some l' => rw [hz _ hoz]; rfl
  rw [hz'] at hkl
  simp only [ite_true, List.mem_filter, Bool.not_eq_true'] at hkl
  obtain ⟨hkl, hlost⟩ := hkl
  subst hl
  -- `k` is realised: some instruction defines a root labelled `[k]`
  have hreal : ∀ L : List XInstruction, (∀ y ∈ L, y ∈ b.instructions) →
      (∀ y ∈ L, ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) →
      (∀ y ∈ b.instructions, y ∉ L → ∀ w ∈ SlotSeparation.instrDefs y, origin[w]? ≠ some [k]) →
      False := by
    intro L _ hL hrest
    rw [Bool.eq_false_iff] at hlost
    apply hlost
    simp only [lostDefs, List.contains_eq_mem, decide_eq_true_eq]
    simp only [List.mem_filter, hk, true_and, Bool.not_eq_true', decide_eq_false_iff_not,
      List.mem_flatMap]
    rintro ⟨w, ⟨y, hy, hw⟩, hkw⟩
    rw [xtlDefs_eq] at hw
    have hw' : origin[w]? = some [k] := by
      cases how : origin[w]? with
      | none => simp [how] at hkw
      | some l' =>
          rw [how] at hkw
          rcases hs _ _ how with rfl | ⟨k', rfl⟩
          · simp at hkw
          · simp only [Option.getD_some, List.mem_singleton] at hkw; rw [hkw]
    by_cases hyL : y ∈ L
    · exact hL y hyL w hw hw'
    · exact hrest y hy hyL w hw hw'
  rcases hshape with hnone | ⟨pre, x, post, ho, hx, hpre, hsp⟩
  · exact (hreal [] (by simp) (by simp) fun y hy _ => hnone y hy).elim
  rcases last_split (fun y => ∃ w ∈ SlotSeparation.instrDefs y, origin[w]? = some [k]) (x :: post)
    with hnone | ⟨p, y, q, hxp, hy, hq⟩
  · refine (hreal (x :: post) (fun y hy => by rw [ho]; simp_all) (fun y hy w hw hw' =>
      hnone y hy ⟨w, hw, hw'⟩) fun y hy hyL => ?_).elim
    rw [ho] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hpre (fun y hy w hw hw' => hnone y hy ⟨w, hw, hw'⟩) y hy
    · exact absurd hy hyL
  refine ⟨pre, x, post, ho, hx, ?_⟩
  rw [ho] at hkl hpm
  exact holds_block hs hxp hy (fun y' hy' w hw hw' => hq y' hy' ⟨w, hw, hw'⟩)
    (fun t' w hyw => by
      subst hyw
      obtain ⟨w', hw', hwk⟩ := hy
      simp only [SlotSeparation.instrDefs, List.mem_singleton] at hw'
      subst hw'
      exact hsp p t' w' q hxp hwk) hpm H z hz hkl


theorem defShape_of {NR : Nat → Prop} (hNR : ∀ z, NR z → NonRoot origin z) {v k : Nat}
    {o : List XInstruction} (h : DefShapeV (NR := NR) v o) : DefShape (origin := origin) k o := by
  have nr : ∀ z, NR z → origin[z]? ≠ some [k] := fun z hz e => by cases hNR z hz _ e
  rcases h with h | ⟨pre, x, post, ho, hx, hpre, ⟨y0, hy0, hv0⟩, hall, hsp⟩
  · exact .inl fun y hy w hw => nr w (h y hy w hw)
  refine .inr ⟨pre, x, post, ho, hx, fun hnone y hy w hw => ?_, fun p t w q hxp hw => ?_⟩
  · rcases hpre y hy w hw with h | rfl
    · exact nr w h
    · exact hnone y0 hy0 w hv0
  · have hmem : XInstruction.spill t w ∈ x :: post := by rw [hxp]; simp
    rcases hall _ hmem w (by simp [SlotSeparation.instrDefs]) with h | rfl
    · exact absurd hw (nr w h)
    · exact hsp p t q hxp

end Holds

open BudgetAnnotation in
/-- Every key of the trace's range maps is a register key. -/
theorem trace_keys {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} (ht : allocateTrace cfg context f = .ok t) :
    ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
      ∀ k i, m[k]? = some i → ∃ reg, regKey reg = k := by
  obtain ⟨types, I, -, hsplit, -⟩ := trace_parts ht
  have hT := BuiltinFacts.splitLiveRanges_types hsplit
  have hP := EntryLayoutProof.splitLiveRanges_paramsT hsplit
  intro m hm k i hk
  rcases List.mem_cons.1 hm with rfl | hm
  · obtain ⟨r, hr, -⟩ := hP k i hk; exact ⟨r, hr⟩
  · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
    have := hT.maps e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨r, hr, -⟩ := this.1 k i hk; exact ⟨r, hr⟩
    · obtain ⟨r, hr, -⟩ := this.2.1 k i hk; exact ⟨r, hr⟩
    · obtain ⟨r, hr, -⟩ := this.2.2.1 k i hk; exact ⟨r, hr⟩
    · obtain ⟨r, hr, -⟩ := this.2.2.2 k i hk; exact ⟨r, hr⟩

/-! ## The final block of a covered operation or load -/

section Final

open BudgetAnnotation XTLFixed EntryBlockProof EntryLiveRoots LivenessSound

/-- **The final block's shape.** In the final round, a non-entry block whose RTL instruction is a
covered operation or load has `DefShapeV` for the defined root `v`, and defines `v` whenever `v`
is live after it in the initial liveness. -/
theorem final_shape {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (hor : rangeOrigins t = .ok origin)
    {i : Nat} {b : XBlock} (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry)
    {ins : Backend.RTL.instruction} (hget : Lib.Maps.PTree.get b.source f.fn_code = some ins)
    (hcov : ShapeKeys.Covered ins) {res : Backend.Registers.reg}
    (hres : ShapeWebs.defResult ins = some res) :
    DefShapeV (NR := NonRoot origin) (defV t.ranges (entryOf t.ranges i) res) b.instructions ∧
      ((t.initialLiveness.after[i]?.getD {}).contains (defV t.ranges (entryOf t.ranges i) res) =
          true →
        ∃ y ∈ b.instructions, defV t.ranges (entryOf t.ranges i) res ∈ SlotSeparation.instrDefs y) ∧
      ∀ z, z ∈ t.liveness.after[i]?.getD {} → origin[z]? = some [regKey res] →
        z = defV t.ranges (entryOf t.ranges i) res ∧
          (t.initialLiveness.after[i]?.getD {}).contains z = true := by
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -, hlast, hrv, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have labels := rangeOrigins_labels ho hg hor (trace_keys ht)
  have nr_of : ∀ z, owner z = none → NonRoot origin z := fun z hz l hl => by
    rcases labels z l hl with h | ⟨k, rfl, hk, -⟩
    · exact h
    · rw [hz] at hk; cases hk
  have hfresh : ∀ z, t.ranges.parents.size ≤ z → NonRoot origin z :=
    fun z hz => nr_of z (ho.fresh z hz)
  have hN0 : t.ranges.parents.size ≤ t.initial.variables.size := by rw [← ho.sizes]; exact hrv
  -- the block after dead-code elimination
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  have hDb : ∀ j, D.blocks[j]? = (t.initial.blocks[j]?).map
      (eliminatedBlock t.initial t.initialLiveness j) := fun j => eliminateDeadCode_blocks _ _ j
  have hDentry : D.entry = t.initial.entry := eliminateDeadCode_entry _ _
  obtain ⟨⟨round, spilled, reused, hround⟩, -⟩ := EntryLayoutProof.trace_round ht
  -- the final block is `bD`, or a spill rewriting of it
  obtain ⟨bD, hbD, hsrc, hrel, hent⟩ : ∃ bD, D.blocks[i]? = some bD ∧ b.source = bD.source ∧
      (b.instructions = bD.instructions ∨ ∃ (s0 s1 : SpillState) (maxAge : Nat),
        t.ranges.parents.size ≤ s0.variables.size ∧ s0.code = #[] ∧
        (bD.instructions.forM (spillStep spilled maxAge (touchesOutside bD))).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList) ∧ t.function.entry = t.initial.entry := by
    by_cases h0 : round = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hround
      obtain ⟨hfun, -⟩ := hround
      rw [← hfun] at hb hi ⊢
      exact ⟨b, hb, rfl, .inl rfl, hDentry⟩
    · have h0' : (round == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hround
      have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ hround i
      rw [hb] at hcfg
      cases hDi : D.blocks[i]? with
      | none => rw [hDi] at hcfg; cases hcfg
      | some bD =>
          rw [hDi] at hcfg
          simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape,
            Prod.mk.injEq] at hcfg
          have hpredD : PredWF D := LivenessSound.predWF_of_sameCFG
            (LivenessSound.sameCFG_eliminateDeadCode _ _) (SlotSeparation.trace_predWF ht)
          obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runs
            (step := holdsStep origin) (close := holdsClose t origin)
            (I := fun _ _ _ => True) (S := fun s => t.ranges.parents.size ≤ s.variables.size)
            (R := fun _ _ => True) round hpredD (fun _ _ => trivial) (fun _ _ h => h)
            (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ _ s0 s1 _ hS0 _ _ hrun =>
              ⟨Nat.le_trans hS0 (grows_forM_step _ _ _ _ s0 () s1 hrun), trivial, trivial⟩)
            (by simp only [D, eliminateDeadCode_variables]; exact hN0) hround
          obtain ⟨visited, hd⟩ := hall i b hb
          unfold SpillTraversal.Done at hd
          obtain ⟨b0, b', E, s0, s1, hb0, hb', hS0, hc0, -, hrun, hins, -⟩ := hd
          rw [hb] at hb'; cases hb'
          rw [hDi] at hb0; cases hb0
          have hlastD : D.blocks[D.entry]? ≠ none := by
            rw [hDb, hDentry, hentry, hlast]; simp
          obtain ⟨blk, hblk'⟩ := Option.ne_none_iff_exists'.1 hlastD
          refine ⟨bD, rfl, hcfg.1, .inr ⟨s0, s1, _, hS0, hc0, hrun, hins⟩, ?_⟩
          rw [(insertSpills_entry hblk' hround).1, hDentry]
  -- the initial block
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      bD = eliminatedBlock t.initial t.initialLiveness i bX := by
    rw [hDb] at hbD
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hbD; cases hbD
    | some bX => rw [hX'] at hbD; cases hbD; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hent, hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, -⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  -- the RTL instruction is the one the block was built from
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    rw [hsrc, eliminatedBlock, hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  subst hins
  have hP : Prefix tk.variables tk'.variables := by
    have := g_makeBlock tk.variables cfg f.fn_sig types t.ranges (entryOf t.ranges i) I[i].2
    unfold Pres at this
    exact (this tk ⟨hBI, Prefix.refl _⟩ code tk' hmk).2
  obtain ⟨A, x0, a0, n, hcode, hx0, hd0, hA, ha0⟩ := makeBlock_shape hBI hmk hcov hres
  have nrG : ∀ z, Gs tk tk' z → NonRoot origin z := fun z hz =>
    nr_of z (owner_none_of_Gs ho hpre1 hP hz)
  obtain ⟨A', T', heq, hA', hT, hlive⟩ := dce_block (NR := NonRoot origin) t.initial
    (fun y hy => by obtain ⟨a, d, h1, h2⟩ := hA y hy; exact ⟨a, d, h1, nrG d h2⟩) hx0 hd0
    (ha0.imp id (nrG a0)) (n := n) (t.initialLiveness.after[i]?.getD {})
  have hbDins : (eliminatedBlock t.initial t.initialLiveness i bX).instructions = A' ++ T' := by
    simp only [eliminatedBlock]; rw [hinsX, hcode]; exact heq
  -- the root case: a live root labelled with the defined register is the defined root
  have hroot : ∀ z, z ∈ t.liveness.after[i]?.getD {} → origin[z]? = some [regKey res] →
      z = defV t.ranges (entryOf t.ranges i) res ∧
        (t.initialLiveness.after[i]?.getD {}).contains z = true := by
    intro z hz hoz
    have hown : owner z = some (regKey res) := by
      rcases labels z _ hoz with h | ⟨k, hk, ho', -⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at hk; rw [hk]; exact ho'
    have hlt : z < t.ranges.parents.size := Nat.lt_of_not_le fun hge => by
      rw [ho.fresh z hge] at hown; cases hown
    have hx0 := (SpillLiveness.trace_live_original ht i z (by omega)).2 hz
    have hwt := Backend.RTLtyping.type_function_correct cfg f _ htypes
    have hpred0 := SlotSeparation.trace_predWF ht
    obtain ⟨hpost0, -, -⟩ := trace_liveness cfg context f t ht hpred0
    have hcl := cfgClosed_of_wt cfg f _ hwt
    obtain ⟨j, hj, hjz⟩ := (live_roots hX hsplit hL0 hpost0 hcl ho i hk z (regKey res) hown).2 hx0
    obtain ⟨e, -, -, hsr⟩ := splitLiveRanges_unfold hsplit
    have hst := SplitStable.splitRanges_stable f types I (compactIndices I) e
    rw [hsr] at hst
    obtain ⟨d, hd⟩ : ∃ d, (entryOf t.ranges i).definitions[regKey res]? = some d := by
      have := makeBlock_defs hmk res (defResult_mem hres)
      exact Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact this)
    have := (hst.2.1 i).2.2.1 (regKey res) d j hd hj
    refine ⟨?_, Std.TreeSet.mem_iff_contains.1 hx0⟩
    simp only [defV, hd, Option.getD_some]
    rw [this, hjz]
  rcases hrel with hrel | ⟨s0, s1, maxAge, hs0, hc0, hrun, hins⟩
  · rw [hrel, hbDins]
    have := unspilled_shape (NR := NonRoot origin) hA' hT
    exact ⟨this.1, fun h => this.2 (hlive h), hroot⟩
  · rw [hbDins] at hrun
    rw [hins]
    have := spill_block (NR := NonRoot origin) spilled maxAge _ hfresh hA' hT hs0 hc0 hrun
    exact ⟨this.1, fun h => this.2 (hlive h), hroot⟩

end Final

/-! ## Web disjointness at definitions -/

section Main

open BudgetAnnotation XTLFixed

/-- The labels of a trace's origins: empty, or one register key. -/
theorem trace_labels {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (hor : rangeOrigins t = .ok origin) :
    ∀ (r : Nat) (l : List Nat), origin[r]? = some l → l = [] ∨ ∃ reg, l = [regKey reg] := by
  obtain ⟨types, I, -, hsplit, -⟩ := trace_parts ht
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  intro r l hl
  rcases rangeOrigins_labels ho hg hor (trace_keys ht) r l hl with h | ⟨k, rfl, -, reg, rfl⟩
  · exact .inl h
  · exact .inr ⟨reg, rfl⟩

theorem trace_parmovesOK {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} (ht : allocateTrace cfg context f = .ok t)
    {i : Nat} {b : XBlock} (hb : t.function.blocks[i]? = some b) : ParmovesOK b.instructions := by
  have hwf := (TraceConflicts.trace_wf ht).2 b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb))
  intro y hy s d a c hyp
  subst hyp
  exact ((hwf.2 _ hy).2 : s.length = d.length).symm

/-- **Web disjointness at definitions.** -/
theorem defWebs (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : Backend.RTL.function) : ShapeWebs.DefWebs cfg context f := by
  intro t origin ht hor i b hb hi ins res hget hcov hres z hz k hk hkres
  obtain ⟨hshape, hlive, hroot⟩ := final_shape ht hor hb hi hget hcov hres
  have labels := trace_labels ht hor
  have hs : Single origin := fun r l hl => (labels r l hl).imp id fun ⟨reg, h⟩ => ⟨_, h⟩
  -- `k` is the key of `res`
  have hkey : ∀ w : Nat, k ∈ origin[w]?.getD [] → k = regKey res := fun w hw => by
    cases how : origin[w]? with
    | none => rw [how] at hw; simp at hw
    | some l =>
        rw [how] at hw
        rcases labels w l how with rfl | ⟨reg, rfl⟩
        · simp at hw
        · simp only [Option.getD_some, List.mem_singleton] at hw
          subst hw
          have e : Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat (regKey reg) = reg :=
            Foundation.Numbers.Rocq.Coq.posOfNat_posToNat reg
          rw [e] at hkres
          rw [hkres]
  have toDef : ∀ {x : XInstruction}, ShapeKeys.isDefInstr x = true → ShapeWebs.defVar x ≠ none :=
    fun {x} hx => by cases x <;> simp_all [ShapeKeys.isDefInstr, ShapeWebs.defVar]
  unfold holdsOf at hk
  split at hk
  · -- a range root: it is the defined root, which the block defines after its operation
    rename_i key rest hoz
    have hk' := hkey z (by rw [hoz]; exact hk)
    subst hk'
    have hoz' : origin[z]? = some [regKey res] := by
      rcases labels z _ hoz with h | ⟨reg, h⟩
      · cases h
      · rw [h, List.mem_singleton] at hk
        rw [hoz, h, hk]
    obtain ⟨rfl, hz0⟩ := hroot z hz hoz'
    rcases hshape with hall | ⟨pre, x, post, ho, hx, -, ⟨y, hy, hvy⟩, -⟩
    · obtain ⟨y, hy, hvy⟩ := hlive hz0
      exact absurd hoz' (fun e => by cases hall y hy _ hvy _ e)
    · exact ⟨pre, x, post, ho, toDef hx, y, hy, hvy⟩
  · -- a non-root
    rename_i hnr
    have hz' : NonRoot origin z := fun l hl => by
      cases l with
      | nil => rfl
      | cons a l => exact absurd hl (hnr a l)
    obtain ⟨w, hw⟩ := EntryObligation.holdsAtBlocks_keys t origin i z k (.inr hk)
    have hk' := hkey w hw
    subst hk'
    have hpred : LivenessSound.PredWF t.function := LivenessSound.predWF_of_sameCFG
      (LivenessSound.trace_liveness cfg context f t ht (SlotSeparation.trace_predWF ht)).2.2
      (SlotSeparation.trace_predWF ht)
    obtain ⟨-, -, -, -, -, -, hsrc⟩ := trace_parts ht
    have hget' : Lib.Maps.PTree.get b.source t.source.fn_code = some ins := by rw [hsrc]; exact hget
    have hdefs : regKey res ∈ closedDefs ins := by
      rw [closedDefs_covered hcov]; exact List.mem_map_of_mem (defResult_mem hres)
    have hshape' := defShape_of (origin := origin) (k := regKey res) (fun z h => h) hshape
    have hpm := trace_parmovesOK ht hb
    rcases AnnotationEdges.holdsAtBlocks_close t origin hpred i b hb with he | he | he
    · rw [he] at hk; simp at hk
    · rw [he] at hk
      obtain ⟨pre, x, post, ho, hx, y, hy, hzy⟩ := nonRoot_end hs hget' hdefs hshape' hpm _ hz' hk
      exact ⟨pre, x, post, ho, toDef hx, y, hy, hzy⟩
    · rw [he] at hk
      obtain ⟨pre, x, post, ho, hx, y, hy, hzy⟩ := nonRoot_end hs hget' hdefs hshape' hpm _ hz' hk
      exact ⟨pre, x, post, ho, toDef hx, y, hy, hzy⟩

end Main

end CompCert4Lean.Allocator.Complete.ShapeWebsProof
