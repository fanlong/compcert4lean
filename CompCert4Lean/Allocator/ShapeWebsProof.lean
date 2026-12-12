import CompCert4Lean.Allocator.ShapeWebs
import CompCert4Lean.Allocator.SpillProvenance
import CompCert4Lean.Allocator.SpillTraversal

set_option autoImplicit false

/-!
# Web disjointness at definitions (proof of `ShapeWebs.DefWebs`)

Work in progress.

## Spill rounds: what one rewritten instruction emits

`Run m R`: every successful run of `m` from `s` to `s'` with result `a` satisfies `R s a s'`.
-/

namespace CompCert4Lean.Allocator.ShapeWebsProof

open CompCert4Lean.Allocator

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

end CompCert4Lean.Allocator.ShapeWebsProof
