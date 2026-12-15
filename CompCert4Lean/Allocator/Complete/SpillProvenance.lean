import CompCert4Lean.Allocator.Complete.ProvenanceProof
import CompCert4Lean.Allocator.Complete.SpillStep

/-!
# Provenance of spill temporaries (plan §2.1 step (a), §2.3)

`insertSpills_spec`: spill insertion extends the variable table with unfixed variables. Every
register temporary of the rewritten function is in range and not stack-fixed, and every fresh
variable is a reload destination or spill source. The proof is a partial-correctness (`Hoare`)
argument over `SpillM`. The invariant `SInv` tracks the temporaries an instruction has created
but not yet emitted. `TInv` carries this over the block traversal.

The premise `SpillReady` asks that the original function's register temporaries
(parallel-move temporaries), and the results of its two-address operations, are in range and not
stack-fixed.

`round_registers` and `round_spills` combine this with `findColoring_registerTemp`. In every
allocation round, register temporaries and fresh spill temporaries receive machine registers.
So `neededSpills` never fails with "machine register required", and the "spill temporary could
not be allocated" check never fires.
-/
namespace CompCert4Lean.Allocator.Complete.Provenance
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open Common.AST Backend.Locations X86.Machregs

/-! ## Spill-insertion provenance -/

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Partial-correctness triples for `SpillM`. -/
def Hoare {α : Type} (P : SpillState → Prop) (m : SpillM α) (Q : α → SpillState → Prop) : Prop :=
  ∀ s, P s → ∀ a s', m.run s = .ok (a, s') → Q a s'

/-- A `spillInstruction` invariant that clearing the equations keeps is a `forM` invariant of
`spillStep`. -/
theorem Hoare.forM_spillStep {P : SpillState → Prop} {spilled : IndexSet} {maxAge : Nat}
    {b : Bool} (hclear : ∀ s, P s → P { s with equations := [] }) (l : List XInstruction)
    (h : ∀ x ∈ l, Hoare P (spillInstruction spilled maxAge x) (fun _ => P)) :
    Hoare P (l.forM (spillStep spilled maxAge b)) (fun _ => P) := fun _ hs _ _ hr =>
  SpillStep.forM_spillStep_inv P hclear l (fun x hx t t' ht hr' => h x hx t ht () t' hr') hs hr

theorem Hoare.bind {α β : Type} {P : SpillState → Prop} {Q : α → SpillState → Prop}
    {R : β → SpillState → Prop} {m : SpillM α} {f : α → SpillM β}
    (h1 : Hoare P m Q) (h2 : ∀ a, Hoare (Q a) (f a) R) : Hoare P (m >>= f) R := by
  intro s hs b s'' h
  simp only [StateT.run_bind] at h
  cases hm : m.run s with
  | error e => rw [hm] at h; cases h
  | ok r =>
      obtain ⟨a, s'⟩ := r
      rw [hm] at h
      exact h2 a s' (h1 s hs a s' hm) b s'' h

theorem Hoare.pure {α : Type} {P : SpillState → Prop} {Q : α → SpillState → Prop} (a : α)
    (h : ∀ s, P s → Q a s) : Hoare P (Pure.pure a) Q := by
  intro s hs b s' hr
  simp only [StateT.run_pure, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr; exact h s hs

theorem Hoare.modify {P : SpillState → Prop} {Q : Unit → SpillState → Prop}
    (f : SpillState → SpillState) (h : ∀ s, P s → Q () (f s)) :
    Hoare P (modify f : SpillM Unit) Q := by
  intro s hs b s' hr
  simp only [StateT.run_modify, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr; exact h s hs

theorem Hoare.get {P : SpillState → Prop} {Q : SpillState → SpillState → Prop}
    (h : ∀ s, P s → Q s s) : Hoare P (get : SpillM SpillState) Q := by
  intro s hs b s' hr
  simp only [StateT.run_get, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr; exact h s hs

theorem Hoare.set {P : SpillState → Prop} {Q : PUnit → SpillState → Prop} (t : SpillState)
    (h : ∀ s, P s → Q ⟨⟩ t) : Hoare P (set t : SpillM PUnit) Q := by
  intro s hs b s' hr
  simp only [StateT.run_set, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl⟩ := hr; exact h s hs

theorem Hoare.throw {α : Type} {P : SpillState → Prop} {Q : α → SpillState → Prop} (e : String) :
    Hoare P (throw e : SpillM α) Q := by
  intro s hs b s' hr
  simp [StateT.run, MonadExcept.throw, MonadExceptOf.throw, throwThe, StateT.lift, bind,
    Except.bind] at hr
  cases hr

theorem Hoare.map {α β : Type} {P : SpillState → Prop} {Q : β → SpillState → Prop}
    {m : SpillM α} (f : α → β) (h : Hoare P m (fun a s => Q (f a) s)) : Hoare P (f <$> m) Q := by
  intro s hs b s' hr
  simp only [StateT.run_map] at hr
  cases hm : m.run s with
  | error e => rw [hm] at hr; cases hr
  | ok r =>
      rw [hm] at hr
      simp only [Functor.map, Except.map, Except.ok.injEq] at hr
      obtain ⟨a, s''⟩ := r
      cases hr
      exact h s hs a s'' hm

theorem Hoare.mono {α : Type} {P P' : SpillState → Prop} {Q Q' : α → SpillState → Prop}
    {m : SpillM α} (h : Hoare P m Q) (hP : ∀ s, P' s → P s) (hQ : ∀ a s, Q a s → Q' a s) :
    Hoare P' m Q' := fun s hs a s' hr => hQ a s' (h s (hP s hs) a s' hr)

theorem spillTemporary_run (value : Nat) (s : SpillState) (r : Nat) (s' : SpillState)
    (h : (spillTemporary value).run s = .ok (r, s')) :
    ∃ info, s.variables[value]? = some info ∧ r = s.variables.size ∧
      s' = { s with variables := s.variables.push { type := info.type } } := by
  unfold spillTemporary at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hv : s.variables[value]? with
  | none =>
      simp only [hv] at h
      simp [StateT.run, MonadExcept.throw, MonadExceptOf.throw, throwThe, StateT.lift] at h
      cases h
  | some info =>
      simp only [hv, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] at h
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨info, rfl, h.1.symm, h.2.symm⟩

def vinfo (st : SpillState) (x : Nat) : Variable := st.variables[x]?.getD { type := .Tint }

def NotStack (v : Variable) : Prop := ∀ sl d t, v.fixed ≠ some (.S sl d t)

/-- `x` is an in-range variable that is not fixed to a stack slot. -/
def Good (st : SpillState) (x : Nat) : Prop := x < st.variables.size ∧ NotStack (vinfo st x)

def TempsGood (st : SpillState) (l : List XInstruction) : Prop :=
  ∀ ins ∈ l, ∀ x ∈ registerTemps ins, Good st x

/-- The spill-insertion invariant: the variable table extends `orig`'s with unfixed fresh
variables; emitted and pending register temporaries and remembered temporaries are good; and
every fresh variable is covered elsewhere (`cov`), or is a register temporary of the code emitted
so far or of the `pending` instructions still to be emitted. -/
structure SInv (orig : XFunction) (cov : Nat → Prop) (pending : List XInstruction)
    (st : SpillState) : Prop where
  grow : orig.variables.size ≤ st.variables.size
  same : ∀ x < orig.variables.size, st.variables[x]? = orig.variables[x]?
  fresh : ∀ x, orig.variables.size ≤ x → x < st.variables.size → (vinfo st x).fixed = none
  code : TempsGood st st.code.toList
  pend : TempsGood st pending
  eqs : ∀ e ∈ st.equations, Good st e.temporary
  cover : ∀ v, orig.variables.size ≤ v → v < st.variables.size →
    cov v ∨ ∃ ins ∈ st.code.toList ++ pending, v ∈ registerTemps ins

theorem SInv.equations {orig : XFunction} {cov : Nat → Prop} {p : List XInstruction}
    {s : SpillState} (h : SInv orig cov p s) (eqs : List Equation)
    (he : ∀ e ∈ eqs, Good s e.temporary) : SInv orig cov p { s with equations := eqs } :=
  ⟨h.grow, h.same, h.fresh, h.code, h.pend, he, h.cover⟩

theorem SInv.reused {orig : XFunction} {cov : Nat → Prop} {p : List XInstruction}
    {s : SpillState} (h : SInv orig cov p s) (k : Nat) :
    SInv orig cov p { s with reloadsReused := k } :=
  ⟨h.grow, h.same, h.fresh, h.code, h.pend, h.eqs, h.cover⟩

theorem SInv.emit {orig : XFunction} {cov : Nat → Prop} {p : List XInstruction}
    {s : SpillState} (ins : XInstruction) (h : SInv orig cov (ins :: p) s) :
    SInv orig cov p { s with code := s.code.push ins } := by
  refine ⟨h.grow, h.same, h.fresh, ?_, fun i hi => h.pend i (by simp [hi]), h.eqs, ?_⟩
  · intro i hi x hx
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h.code i hi x hx
    · exact h.pend _ (by simp) x hx
  · intro v h1 h2
    rcases h.cover v h1 h2 with hc | ⟨i, hi, hv⟩
    · exact .inl hc
    · right; refine ⟨i, ?_, hv⟩
      simp only [Array.toList_push, List.mem_append, List.mem_cons] at hi ⊢
      rcases hi with hi | rfl | hi
      · exact .inl (.inl hi)
      · exact .inl (.inr (.inl rfl))
      · exact .inr hi

theorem SInv.pend_cons {orig : XFunction} {cov : Nat → Prop} {p : List XInstruction}
    {s : SpillState} (ins : XInstruction) (h : SInv orig cov p s)
    (hg : ∀ x ∈ registerTemps ins, Good s x) : SInv orig cov (ins :: p) s := by
  refine ⟨h.grow, h.same, h.fresh, h.code, ?_, h.eqs, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hg
    · exact h.pend i hi
  · intro v h1 h2
    rcases h.cover v h1 h2 with hc | ⟨i, hi, hv⟩
    · exact .inl hc
    · right; refine ⟨i, ?_, hv⟩
      simp only [List.mem_append, List.mem_cons] at hi ⊢
      rcases hi with hi | hi
      · exact .inl hi
      · exact .inr (.inr hi)

theorem good_push {s : SpillState} {x : Nat} (v : Variable) (h : Good s x) :
    Good { s with variables := s.variables.push v } x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  unfold vinfo at h2 ⊢
  simp only [Array.getElem?_push]
  rw [ite_neg' (by omega)]; exact h2

theorem spillTemporary_spec (orig : XFunction) (cov : Nat → Prop) (p : List XInstruction)
    (value : Nat) (mk : Nat → XInstruction) (hmk : ∀ r, registerTemps (mk r) = [r]) :
    Hoare (SInv orig cov p) (spillTemporary value)
      (fun r s' => SInv orig cov (mk r :: p) s' ∧ Good s' r ∧ orig.variables.size ≤ r) := by
  intro s h r s' hr
  obtain ⟨info, _, rfl, rfl⟩ := spillTemporary_run value s r s' hr
  have hgood : Good { s with variables := s.variables.push { type := info.type } } s.variables.size := by
    refine ⟨by simp, ?_⟩
    intro sl d t
    unfold vinfo; simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hgood, h.grow⟩
  · simp; have := h.grow; omega
  · intro x hx
    simp only [Array.getElem?_push]
    rw [ite_neg' (by have := h.grow; omega)]; exact h.same x hx
  · intro x h1 h2
    unfold vinfo
    simp only [Array.getElem?_push]
    split
    · simp
    · simp at h2; have := h.fresh x h1 (by omega); unfold vinfo at this; exact this
  · intro i hi x hx; exact good_push _ (h.code i hi x hx)
  · intro i hi x hx
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [hmk] at hx; simp at hx; subst hx; exact hgood
    · exact good_push _ (h.pend i hi x hx)
  · intro e he; exact good_push _ (h.eqs e he)
  · intro v h1 h2
    by_cases hv : v = s.variables.size
    · subst hv; right; exact ⟨mk s.variables.size, by simp, by rw [hmk]; simp⟩
    · simp at h2
      rcases h.cover v h1 (by omega) with hc | ⟨i, hi, hvi⟩
      · exact .inl hc
      · right; refine ⟨i, ?_, hvi⟩
        simp only [List.mem_append, List.mem_cons] at hi ⊢
        rcases hi with hi | hi
        · exact .inl hi
        · exact .inr (.inr hi)

theorem SInv.perm {orig : XFunction} {cov : Nat → Prop} {p q : List XInstruction}
    {s : SpillState} (h : SInv orig cov p s) (hpq : ∀ i, i ∈ p ↔ i ∈ q) : SInv orig cov q s := by
  refine ⟨h.grow, h.same, h.fresh, h.code, fun i hi => h.pend i ((hpq i).mpr hi), h.eqs, ?_⟩
  intro v h1 h2
  rcases h.cover v h1 h2 with hc | ⟨i, hi, hv⟩
  · exact .inl hc
  · right; refine ⟨i, ?_, hv⟩
    simp only [List.mem_append] at hi ⊢
    rcases hi with hi | hi
    · exact .inl hi
    · exact .inr ((hpq i).mp hi)

section Specs

variable (orig : XFunction) (cov : Nat → Prop) (spilled : IndexSet)

/-- In-range in `orig` and not stack-fixed there. -/
def GoodOrig (x : Nat) : Prop := x < orig.variables.size ∧ NotStack (variableInfo orig x)

theorem SInv.good {p : List XInstruction} {s : SpillState} (h : SInv orig cov p s) {x : Nat}
    (hx : GoodOrig orig x) : Good s x := by
  refine ⟨by have := h.grow; have := hx.1; omega, ?_⟩
  unfold vinfo; rw [h.same x hx.1]; exact hx.2

theorem trimEquations_mem : ∀ (count maxAge : Nat) (eqs : List Equation),
    ∀ e ∈ trimEquations count maxAge eqs, ∃ e' ∈ eqs, e.temporary = e'.temporary
  | 0, _, _ => by simp [trimEquations]
  | _ + 1, _, [] => by simp [trimEquations]
  | count + 1, maxAge, eq :: rest => by
      intro e he
      simp only [trimEquations] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨eq, by simp, rfl⟩
        · obtain ⟨e', he', ht⟩ := trimEquations_mem count maxAge rest e he
          exact ⟨e', by simp [he'], ht⟩
      · simp at he

theorem Hoare.seq {α β : Type} {P : SpillState → Prop} {Q : SpillState → Prop}
    {R : β → SpillState → Prop} {m : SpillM α} {f : SpillM β}
    (h1 : Hoare P m (fun _ => Q)) (h2 : Hoare Q f R) : Hoare P (m >>= fun _ => f) R :=
  Hoare.bind h1 (fun _ => h2)

/-- A side condition that survives every state change spill insertion makes. -/
structure Stable (W : SpillState → Prop) : Prop where
  vars : ∀ s v, W s → W { s with variables := s.variables.push v }
  code : ∀ s ins, W s → W { s with code := s.code.push ins }
  eqs : ∀ s eqs, W s → W { s with equations := eqs }
  reused : ∀ s k, W s → W { s with reloadsReused := k }

theorem stable_good (t : Nat) : Stable (fun s => Good s t) :=
  ⟨fun _ v h => good_push v h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem stable_and {W W' : SpillState → Prop} (h : Stable W) (h' : Stable W') :
    Stable (fun s => W s ∧ W' s) :=
  ⟨fun s v hw => ⟨h.vars s v hw.1, h'.vars s v hw.2⟩, fun s i hw => ⟨h.code s i hw.1, h'.code s i hw.2⟩,
   fun s e hw => ⟨h.eqs s e hw.1, h'.eqs s e hw.2⟩, fun s k hw => ⟨h.reused s k hw.1, h'.reused s k hw.2⟩⟩

theorem stable_true : Stable (fun _ => True) := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial,
  fun _ _ _ => trivial, fun _ _ _ => trivial⟩

variable {W : SpillState → Prop} (hW : Stable W)
include hW

theorem emitSpill_spec (p : List XInstruction) (ins : XInstruction) :
    Hoare (fun s => SInv orig cov (ins :: p) s ∧ W s) (emitSpill ins)
      (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.modify _ fun s h => ⟨h.1.emit ins, hW.code _ _ h.2⟩

theorem emitSpill_good (p : List XInstruction) (ins : XInstruction) :
    Hoare (fun s => (SInv orig cov p s ∧ ∀ x ∈ registerTemps ins, Good s x) ∧ W s)
      (emitSpill ins) (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.modify _ fun s h => ⟨(h.1.1.pend_cons ins h.1.2).emit ins, hW.code _ _ h.2⟩

theorem killValue_spec (p : List XInstruction) (v : Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (killValue v)
      (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.modify _ fun s h =>
    ⟨h.1.equations _ fun e he => h.1.eqs e (List.mem_filter.mp he).1, hW.eqs _ _ h.2⟩

theorem rememberValue_spec (p : List XInstruction) (v t : Nat) :
    Hoare (fun s => (SInv orig cov p s ∧ Good s t) ∧ W s) (rememberValue v t)
      (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.modify _ fun s h => ⟨h.1.1.equations _ fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1.2
    · exact h.1.1.eqs e he, hW.eqs _ _ h.2⟩

theorem spillTemporary_specW (p : List XInstruction) (value : Nat) (mk : Nat → XInstruction)
    (hmk : ∀ r, registerTemps (mk r) = [r]) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (spillTemporary value)
      (fun r s' => (SInv orig cov (mk r :: p) s' ∧ Good s' r ∧ orig.variables.size ≤ r) ∧ W s') := by
  intro s h r s' hr
  refine ⟨spillTemporary_spec orig cov p value mk hmk s h.1 r s' hr, ?_⟩
  obtain ⟨info, _, rfl, rfl⟩ := spillTemporary_run value s r s' hr
  exact hW.vars _ _ h.2

theorem reloadValue_spec (p : List XInstruction) (v : Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (reloadValue spilled v)
      (fun r s => (SInv orig cov p s ∧ (Good s r ∨ (r = v ∧ spilled.contains v = false))) ∧ W s) := by
  unfold reloadValue
  split
  · next hc => exact Hoare.pure v fun s h => ⟨⟨h.1, .inr ⟨rfl, by simpa using hc⟩⟩, h.2⟩
  · refine Hoare.bind (Q := fun st s => (SInv orig cov p s ∧ W s) ∧ st = s)
      (Hoare.get fun s h => ⟨h, rfl⟩) fun st => ?_
    split
    · next eq heq =>
      refine Hoare.seq (Q := fun s => (SInv orig cov p s ∧ Good s eq.temporary) ∧ W s)
        (Hoare.modify _ fun s h => ⟨⟨h.1.1.reused _, ?_⟩, hW.reused _ _ h.1.2⟩)
        (Hoare.pure _ fun s h => ⟨⟨h.1.1, .inl h.1.2⟩, h.2⟩)
      obtain ⟨h1, rfl⟩ := h
      exact h1.1.eqs eq (List.mem_of_find?_eq_some heq)
    · refine Hoare.bind (Hoare.mono (spillTemporary_specW orig cov hW p v (fun r => .reload v r)
        (fun _ => rfl)) (fun s h => h.1) (fun _ _ h => h)) fun t => ?_
      have hW' := stable_and hW (stable_good t)
      refine Hoare.seq (Q := fun s => SInv orig cov p s ∧ (W s ∧ Good s t))
        (Hoare.mono (emitSpill_spec orig cov hW' p _) (fun s h => ⟨h.1.1, h.2, h.1.2.1⟩)
          (fun _ _ h => h)) ?_
      exact Hoare.seq (Q := fun s => SInv orig cov p s ∧ (W s ∧ Good s t))
          (Hoare.mono (rememberValue_spec orig cov hW' p v t) (fun s h => ⟨⟨h.1, h.2.2⟩, h.2⟩)
            (fun _ _ h => h))
          (Hoare.pure _ fun s h => ⟨⟨h.1, .inl h.2.2⟩, h.2.1⟩)

theorem mapM_reload_spec (p : List XInstruction) (l : List Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (l.mapM (reloadValue spilled))
      (fun _ s => SInv orig cov p s ∧ W s) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons x rest ih =>
      simp only [List.mapM_cons]
      refine Hoare.bind (Q := fun _ s => SInv orig cov p s ∧ W s)
        (Hoare.mono (reloadValue_spec orig cov spilled hW p x) (fun s h => h)
        (fun _ _ h => ⟨h.1.1, h.2⟩)) fun _ => ?_
      exact Hoare.bind ih fun _ => Hoare.pure _ fun s h => h

theorem forM_emit_spec (p : List XInstruction) (after : List XInstruction) :
    Hoare (fun s => SInv orig cov (after ++ p) s ∧ W s) (after.forM emitSpill)
      (fun _ s => SInv orig cov p s ∧ W s) := by
  induction after with
  | nil => exact Hoare.pure _ fun s h => h
  | cons ins rest ih =>
      simp only [List.forM]
      exact Hoare.bind (emitSpill_spec orig cov hW (rest ++ p) ins) fun _ => ih

theorem saveValue_spec (p : List XInstruction) (v : Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (saveValue spilled v)
      (fun r s => SInv orig cov (r.2 ++ p) s ∧ W s) := by
  unfold saveValue
  refine Hoare.bind (killValue_spec orig cov hW p v) fun _ => ?_
  split
  · exact Hoare.pure _ fun s h => h
  · refine Hoare.bind (Hoare.mono (spillTemporary_specW orig cov hW p v (fun r => .spill r v)
      (fun _ => rfl)) (fun s h => h) (fun _ _ h => h)) fun t => ?_
    refine Hoare.bind (Q := fun _ s => SInv orig cov (.spill t v :: p) s ∧ W s)
      (Hoare.mono (rememberValue_spec orig cov hW (.spill t v :: p) v t)
        (fun s h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) (fun _ _ h => h)) fun _ => ?_
    exact Hoare.pure _ fun s h => h

theorem reloadBuiltin_spec (p : List XInstruction) :
    ∀ a : builtin_arg Nat, Hoare (fun s => SInv orig cov p s ∧ W s) (reloadBuiltin spilled a)
      (fun _ s => SInv orig cov p s ∧ W s)
  | .BA v => by
      simp only [reloadBuiltin]
      exact Hoare.bind (Hoare.mono (reloadValue_spec orig cov spilled hW p v) (fun s h => h)
        (fun _ _ h => ⟨h.1.1, h.2⟩)) fun _ => Hoare.pure _ fun s h => h
  | .BA_splitlong hi lo => by
      simp only [reloadBuiltin]
      exact Hoare.bind (reloadBuiltin_spec p hi) fun _ =>
        Hoare.bind (reloadBuiltin_spec p lo) fun _ => Hoare.pure _ fun s h => h
  | .BA_addptr hi lo => by
      simp only [reloadBuiltin]
      exact Hoare.bind (reloadBuiltin_spec p hi) fun _ =>
        Hoare.bind (reloadBuiltin_spec p lo) fun _ => Hoare.pure _ fun s h => h
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      simp only [reloadBuiltin]; exact Hoare.pure _ fun s h => h

theorem saveBuiltin_spec (p : List XInstruction) :
    ∀ r : builtin_res Nat, Hoare (fun s => SInv orig cov p s ∧ W s) (saveBuiltin spilled r)
      (fun r s => SInv orig cov (r.2 ++ p) s ∧ W s)
  | .BR v => by
      simp only [saveBuiltin]
      exact Hoare.bind (saveValue_spec orig cov spilled hW p v) fun _ => Hoare.pure _ fun s h => h
  | .BR_none => by simp only [saveBuiltin]; exact Hoare.pure _ fun s h => h
  | .BR_splitlong hi lo => by
      simp only [saveBuiltin]
      refine Hoare.bind (saveBuiltin_spec p hi) fun r1 => ?_
      refine Hoare.bind (Hoare.mono (saveBuiltin_spec (r1.2 ++ p) lo) (fun s h => h)
        (fun _ _ h => h)) fun r2 => ?_
      exact Hoare.pure _ fun s h => ⟨h.1.perm (fun i => by
        simp only [List.mem_append, or_assoc]; exact or_left_comm), h.2⟩

theorem mapM_spec {α β : Type} (p : List XInstruction) (f : α → SpillM β)
    (hf : ∀ x, Hoare (fun s => SInv orig cov p s ∧ W s) (f x) (fun _ s => SInv orig cov p s ∧ W s))
    (l : List α) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (l.mapM f) (fun _ s => SInv orig cov p s ∧ W s) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons x rest ih =>
      simp only [List.mapM_cons]
      exact Hoare.bind (hf x) fun _ => Hoare.bind ih fun _ => Hoare.pure _ fun s h => h

theorem forM_kill_spec (p : List XInstruction) (l : List Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (l.forM killValue)
      (fun _ s => SInv orig cov p s ∧ W s) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons x rest ih =>
      simp only [List.forM]
      exact Hoare.bind (killValue_spec orig cov hW p x) fun _ => ih

theorem clearEquations_spec (p : List XInstruction) :
    Hoare (fun s => SInv orig cov p s ∧ W s)
      (modify fun state => { state with equations := [] } : SpillM Unit)
      (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.modify _ fun s h => ⟨h.1.equations _ (by simp), hW.eqs _ _ h.2⟩

theorem emit_plain (p : List XInstruction) (ins : XInstruction) (h : registerTemps ins = []) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (emitSpill ins) (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.mono (emitSpill_good orig cov hW p ins) (fun s hs => ⟨⟨hs.1, by simp [h]⟩, hs.2⟩)
    (fun _ _ h => h)

theorem reloads_spec (p : List XInstruction) (l : List Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (l.mapM (reloadValue spilled))
      (fun _ s => SInv orig cov p s ∧ W s) :=
  mapM_spec orig cov hW p _ (fun x => Hoare.mono (reloadValue_spec orig cov spilled hW p x)
    (fun s h => h) (fun _ _ h => ⟨h.1.1, h.2⟩)) l

theorem reload_spec (p : List XInstruction) (v : Nat) :
    Hoare (fun s => SInv orig cov p s ∧ W s) (reloadValue spilled v)
      (fun _ s => SInv orig cov p s ∧ W s) :=
  Hoare.mono (reloadValue_spec orig cov spilled hW p v) (fun s h => h) (fun _ _ h => ⟨h.1.1, h.2⟩)

/-- The original instruction's register temporaries, and the result of a two-address operation,
are in range and not stack-fixed. -/
def OrigReady (ins : XInstruction) : Prop :=
  (∀ x ∈ registerTemps ins, GoodOrig orig x) ∧
    ∀ op args result, ins = .op op args result → twoAddress op = true → GoodOrig orig result

theorem spillInstruction_spec (maxAge : Nat) (ins : XInstruction) (hins : OrigReady orig ins) :
    Hoare (fun s => SInv orig cov [] s ∧ W s) (spillInstruction spilled maxAge ins)
      (fun _ s => SInv orig cov [] s ∧ W s) := by
  unfold spillInstruction
  refine Hoare.bind (Q := fun _ s => SInv orig cov [] s ∧ W s) (Hoare.modify _ fun s h =>
    ⟨h.1.equations _ fun e he => by
      obtain ⟨e', he', ht⟩ := trimEquations_mem _ _ _ e he
      rw [ht]; exact h.1.eqs e' he', hW.eqs _ _ h.2⟩) fun _ => ?_
  have plain := fun (p : List XInstruction) (i : XInstruction) (h : registerTemps i = []) =>
    emit_plain orig cov hW p i h
  split
  · -- move
    next src dst =>
    split
    · exact Hoare.seq (clearEquations_spec orig cov hW [])
        (Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW []))
    split
    · next hc =>
      have hs : spilled.contains src = true := by simp at hc; exact hc.1
      refine Hoare.bind (Q := fun t st => (SInv orig cov [] st ∧ W st) ∧ Good st t)
        (Hoare.mono (reloadValue_spec orig cov spilled hW [] src) (fun s h => h)
          (fun t st h => ⟨⟨h.1.1, h.2⟩, by
            rcases h.1.2 with g | ⟨_, hf⟩
            · exact g
            · simp [hs] at hf⟩)) fun t => ?_
      have hW' := stable_and hW (stable_good t)
      refine Hoare.seq (Q := fun st => SInv orig cov [] st ∧ (W st ∧ Good st t))
        (Hoare.mono (emitSpill_good orig cov hW' [] (.spill t dst))
          (fun st h => ⟨⟨h.1.1, by simp [registerTemps]; exact h.2⟩, h.1.2, h.2⟩)
          (fun _ _ h => h)) ?_
      refine Hoare.seq (killValue_spec orig cov hW' [] dst) ?_
      exact Hoare.mono (rememberValue_spec orig cov hW [] dst t)
        (fun st h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) (fun _ _ h => h)
    · exact Hoare.seq (plain [] _ rfl) (killValue_spec orig cov hW [] dst)
  · exact Hoare.throw _
  · exact Hoare.throw _
  · -- parmove
    next srcs dsts it ft =>
    refine Hoare.seq (Hoare.mono (emitSpill_good orig cov hW [] _)
      (fun st h => ⟨⟨h.1, fun x hx => h.1.good orig cov (hins.1 x hx)⟩, h.2⟩) (fun _ _ h => h)) ?_
    exact forM_kill_spec orig cov hW [] dsts
  · -- op
    next operation arguments result =>
    split
    · next first rest htwo =>
      split
      · exact Hoare.bind (reloads_spec orig cov spilled hW [] rest) fun _ =>
          Hoare.seq (plain [] _ rfl) (killValue_spec orig cov hW [] result)
      · refine Hoare.bind (spillTemporary_specW orig cov hW [] result (fun r => .spill r result)
          (fun _ => rfl)) fun t => ?_
        have hW' := stable_and hW (stable_good t)
        let q := [XInstruction.spill t result]
        refine Hoare.bind (Q := fun _ st => SInv orig cov q st ∧ (W st ∧ Good st t))
          (Hoare.mono (reloads_spec orig cov spilled hW' q rest) (fun st h => ⟨h.1.1, h.2, h.1.2.1⟩)
            (fun _ _ h => h)) fun _ => ?_
        refine Hoare.seq (emit_plain orig cov hW' q _ rfl) ?_
        refine Hoare.seq (emit_plain orig cov hW' q _ rfl) ?_
        refine Hoare.seq (emitSpill_spec orig cov hW' [] _) ?_
        refine Hoare.seq (killValue_spec orig cov hW' [] result) ?_
        exact Hoare.mono (rememberValue_spec orig cov hW [] result t)
          (fun st h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) (fun _ _ h => h)
      · have hg := hins.2 operation _ result rfl htwo
        refine Hoare.seq (killValue_spec orig cov hW [] result) ?_
        refine Hoare.seq (Hoare.mono (rememberValue_spec orig cov hW [] first result)
          (fun st h => ⟨⟨h.1, h.1.good orig cov hg⟩, h.2⟩) (fun _ _ h => h)) ?_
        refine Hoare.seq (plain [] _ rfl) ?_
        exact Hoare.bind (reloads_spec orig cov spilled hW [] rest) fun _ =>
          Hoare.seq (plain [] _ rfl) (killValue_spec orig cov hW [] result)
      · refine Hoare.bind (spillTemporary_specW orig cov hW [] result (fun r => .reload first r)
          (fun _ => rfl)) fun t => ?_
        have hW' := stable_and hW (stable_good t)
        refine Hoare.seq (Q := fun st => SInv orig cov [.reload first t] st ∧ (W st ∧ Good st t))
          (Hoare.mono (rememberValue_spec orig cov hW' _ first t)
            (fun st h => ⟨⟨h.1.1, h.1.2.1⟩, h.2, h.1.2.1⟩) (fun _ _ h => h)) ?_
        refine Hoare.seq (emitSpill_spec orig cov hW' [] _) ?_
        refine Hoare.bind (reloads_spec orig cov spilled hW' [] rest) fun _ => ?_
        refine Hoare.seq (emit_plain orig cov hW' [] _ rfl) ?_
        refine Hoare.seq (Hoare.mono (emitSpill_good orig cov hW' [] (.spill t result))
          (fun st h => ⟨⟨h.1, by simp [registerTemps]; exact h.2.2⟩, h.2⟩) (fun _ _ h => h)) ?_
        refine Hoare.seq (killValue_spec orig cov hW' [] result) ?_
        refine Hoare.seq (killValue_spec orig cov hW' [] t) ?_
        exact Hoare.mono (rememberValue_spec orig cov hW [] result t)
          (fun st h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩) (fun _ _ h => h)
    · refine Hoare.bind (reloads_spec orig cov spilled hW [] _) fun _ => ?_
      refine Hoare.bind (saveValue_spec orig cov spilled hW [] result) fun r => ?_
      obtain ⟨r, after⟩ := r
      exact Hoare.seq (plain _ _ rfl) (Hoare.mono (forM_emit_spec orig cov hW [] after)
        (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h))
  · -- load
    refine Hoare.bind (reloads_spec orig cov spilled hW [] _) fun _ => ?_
    refine Hoare.bind (saveValue_spec orig cov spilled hW [] _) fun r => ?_
    obtain ⟨r, after⟩ := r
    exact Hoare.seq (plain _ _ rfl) (Hoare.mono (forM_emit_spec orig cov hW [] after)
      (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h))
  · -- store
    refine Hoare.bind (reloads_spec orig cov spilled hW [] _) fun _ => ?_
    exact Hoare.bind (reload_spec orig cov spilled hW [] _) fun _ => plain [] _ rfl
  · -- call
    refine Hoare.seq (clearEquations_spec orig cov hW []) ?_
    split
    · refine Hoare.bind (Q := fun _ st => SInv orig cov [] st ∧ W st) ?_ fun _ =>
        Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW [])
      exact Hoare.map _ (reload_spec orig cov spilled hW [] _)
    · exact Hoare.bind (Hoare.pure _ fun s h => h) fun _ =>
        Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW [])
  · -- tailcall
    refine Hoare.seq (clearEquations_spec orig cov hW []) ?_
    split
    · refine Hoare.bind (Q := fun _ st => SInv orig cov [] st ∧ W st) ?_ fun _ =>
        Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW [])
      exact Hoare.map _ (reload_spec orig cov spilled hW [] _)
    · exact Hoare.bind (Hoare.pure _ fun s h => h) fun _ =>
        Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW [])
  · try refine Hoare.bind (forM_kill_spec orig cov hW [] _) fun _ => ?_
    refine Hoare.bind (saveBuiltin_spec orig cov spilled hW [] _) fun r => ?_
    obtain ⟨r, after⟩ := r
    exact Hoare.seq (plain _ _ rfl) (Hoare.mono (forM_emit_spec orig cov hW [] after)
      (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h))
  · try refine Hoare.bind (forM_kill_spec orig cov hW [] _) fun _ => ?_
    refine Hoare.bind (saveBuiltin_spec orig cov spilled hW [] _) fun r => ?_
    obtain ⟨r, after⟩ := r
    exact Hoare.seq (plain _ _ rfl) (Hoare.mono (forM_emit_spec orig cov hW [] after)
      (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h))
  · -- builtin
    dsimp only
    split
    · refine Hoare.bind (clearEquations_spec orig cov hW []) fun _ => ?_
      refine Hoare.bind (mapM_spec orig cov hW [] _ (reloadBuiltin_spec orig cov spilled hW []) _)
        fun _ => ?_
      refine Hoare.bind (saveBuiltin_spec orig cov spilled hW [] _) fun r => ?_
      obtain ⟨r, after⟩ := r
      refine Hoare.seq (plain _ _ rfl) ?_
      refine Hoare.seq (Hoare.mono (forM_emit_spec orig cov hW [] after)
        (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h)) ?_
      first
        | exact clearEquations_spec orig cov hW []
        | exact Hoare.pure _ fun s h => h
        | split <;> first | exact clearEquations_spec orig cov hW [] | exact Hoare.pure _ fun s h => h
    · refine Hoare.bind (mapM_spec orig cov hW [] _ (reloadBuiltin_spec orig cov spilled hW []) _)
        fun _ => ?_
      refine Hoare.bind (saveBuiltin_spec orig cov spilled hW [] _) fun r => ?_
      obtain ⟨r, after⟩ := r
      refine Hoare.seq (plain _ _ rfl) ?_
      refine Hoare.seq (Hoare.mono (forM_emit_spec orig cov hW [] after)
        (fun st h => ⟨by simpa using h.1, h.2⟩) (fun _ _ h => h)) ?_
      first
        | exact clearEquations_spec orig cov hW []
        | exact Hoare.pure _ fun s h => h
        | split <;> first | exact clearEquations_spec orig cov hW [] | exact Hoare.pure _ fun s h => h
  · refine Hoare.bind (reloads_spec orig cov spilled hW [] _) fun _ => plain [] _ rfl
  · exact Hoare.bind (reload_spec orig cov spilled hW [] _) fun _ => plain [] _ rfl
  · exact Hoare.seq (plain [] _ rfl) (clearEquations_spec orig cov hW [])
  · exact plain [] _ rfl

theorem forM_spill_spec (maxAge : Nat) (l : List XInstruction)
    (hready : ∀ ins ∈ l, OrigReady orig ins) :
    Hoare (fun s => SInv orig cov [] s ∧ W s) (l.forM (spillInstruction spilled maxAge))
      (fun _ s => SInv orig cov [] s ∧ W s) := by
  induction l with
  | nil => exact Hoare.pure _ fun s h => h
  | cons ins rest ih =>
      simp only [List.forM]
      exact Hoare.bind (spillInstruction_spec orig cov spilled hW maxAge ins (hready ins (by simp)))
        fun _ => ih (fun i hi => hready i (by simp [hi]))

/-- `forM_spill_spec` for the steps of a block. -/
theorem forM_spillStep_spec (maxAge : Nat) (b : Bool) (l : List XInstruction)
    (hready : ∀ ins ∈ l, OrigReady orig ins) :
    Hoare (fun s => SInv orig cov [] s ∧ W s) (l.forM (spillStep spilled maxAge b))
      (fun _ s => SInv orig cov [] s ∧ W s) := fun s hs _ s' h =>
  SpillStep.forM_spillStep_inv (fun s => SInv orig cov [] s ∧ W s)
    (fun _ h => ⟨h.1.equations [] (by simp), hW.eqs _ _ h.2⟩) l
    (fun x hx t t' ht hr => spillInstruction_spec orig cov spilled hW maxAge x (hready x hx) t ht () t' hr)
    hs h

end Specs

/-! ## The spill traversal -/

/-- `v` is a register temporary of a block that has already been rewritten. -/
def Covered (blocks : Array XBlock) (visited : IndexSet) (v : Nat) : Prop :=
  ∃ j, visited.contains j = true ∧ ∃ blk, blocks[j]? = some blk ∧
    ∃ ins ∈ blk.instructions, v ∈ registerTemps ins

/-- The spill-traversal invariant between blocks. -/
structure TInv (orig : XFunction) (visited : IndexSet) (blocks : Array XBlock) (st : SpillState) :
    Prop where
  size : blocks.size = orig.blocks.size
  unvisited : ∀ j, visited.contains j = false → blocks[j]? = orig.blocks[j]?
  grow : orig.variables.size ≤ st.variables.size
  same : ∀ x < orig.variables.size, st.variables[x]? = orig.variables[x]?
  fresh : ∀ x, orig.variables.size ≤ x → x < st.variables.size → (vinfo st x).fixed = none
  done : ∀ j, visited.contains j = true → ∀ blk, blocks[j]? = some blk →
    TempsGood st blk.instructions
  cover : ∀ v, orig.variables.size ≤ v → v < st.variables.size → Covered blocks visited v

/-- All instructions of `orig` are ready for spilling. -/
def SpillReady (orig : XFunction) : Prop :=
  ∀ blk ∈ orig.blocks.toList, ∀ ins ∈ blk.instructions, OrigReady orig ins

theorem stable_goodFrom (st : SpillState) : Stable (fun s => ∀ x, Good st x → Good s x) :=
  ⟨fun _ v h x hx => good_push v (h x hx), fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem block_step (orig : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (hready : SpillReady orig) {visited : IndexSet} {blocks : Array XBlock} {st : SpillState}
    (h : TInv orig visited blocks st) {index : Nat} {block : XBlock}
    (hvis : visited.contains index = false) (hblock : orig.blocks[index]? = some block)
    (eqs : List Equation) (heqs : ∀ e ∈ eqs, Good st e.temporary) (st1 : SpillState)
    (hrun : (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run
      { st with equations := eqs, code := #[] } = .ok ((), st1)) :
    TInv orig (visited.insert index) (blocks.set! index { block with instructions := st1.code.toList })
      st1 ∧ (∀ x, Good st x → Good st1 x) ∧ (∀ e ∈ st1.equations, Good st1 e.temporary) := by
  have hb : block ∈ orig.blocks.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hblock
  have hilt : index < blocks.size := by
    rw [h.size]; exact (Array.getElem?_eq_some_iff.mp hblock).1
  have h0 : SInv orig (Covered blocks visited) [] { st with equations := eqs, code := #[] } :=
    ⟨h.grow, h.same, h.fresh, by simp [TempsGood], by simp [TempsGood], heqs,
      fun v h1 h2 => .inl (h.cover v h1 h2)⟩
  obtain ⟨h1, hW⟩ := forM_spillStep_spec orig (Covered blocks visited) spilled (stable_goodFrom st)
    maxAge _ block.instructions (hready block hb) _ ⟨h0, fun x hx => hx⟩ () st1 hrun
  have hset : ∀ j, (blocks.set! index { block with instructions := st1.code.toList })[j]? =
      if j = index then some { block with instructions := st1.code.toList } else blocks[j]? := by
    intro j
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hj : index = j
    · subst hj; simp [hilt]
    · simp [hj, Ne.symm hj]
  refine ⟨⟨by simp [h.size], ?_, h1.grow, h1.same, h1.fresh, ?_, ?_⟩, hW, h1.eqs⟩
  · intro j hj
    have hne : j ≠ index := fun e => by subst e; simp at hj
    rw [hset, ite_neg' hne]
    exact h.unvisited j (by simpa [Measures.contains_insert, Ne.symm hne] using hj)
  · intro j hj blk hblk
    rw [hset] at hblk
    split at hblk
    · cases hblk; exact h1.code
    · next hne =>
      have hj' : visited.contains j = true := by
        simpa [Measures.contains_insert, Ne.symm hne] using hj
      intro ins hins x hx
      exact hW x (h.done j hj' blk hblk ins hins x hx)
  · intro v hv1 hv2
    rcases h1.cover v hv1 hv2 with ⟨j, hj, blk, hblk, ins, hins, hvi⟩ | ⟨ins, hins, hvi⟩
    · have hne : j ≠ index := fun e => by subst e; rw [hj] at hvis; cases hvis
      refine ⟨j, by simp [Measures.contains_insert, hj], blk, ?_, ins, hins, hvi⟩
      rw [hset, ite_neg' hne]; exact hblk
    · refine ⟨index, by simp [Measures.contains_insert], { block with instructions := st1.code.toList },
        by rw [hset]; simp, ins, ?_, hvi⟩
      simpa using hins

theorem filterMap_attach_match {α β : Type} (l : List α) (g : α → Option β) :
    List.filterMap (fun x : {x // x ∈ l} => match x with | ⟨a, _⟩ => g a) l.attach =
      l.filterMap g := by
  have : (fun x : {x // x ∈ l} => match x with | ⟨a, _⟩ => g a) = fun x => g x.1 := by
    funext x; obtain ⟨a, _⟩ := x; rfl
  rw [this]
  show List.filterMap (g ∘ Subtype.val) l.attach = _
  rw [← List.filterMap_map, List.attach_map_subtype_val]

theorem filterMap_attach_val {α β : Type} (l : List α) (g : α → Option β) :
    List.filterMap (fun x : {x // x ∈ l} => g x.val) l.attach = l.filterMap g := by
  show List.filterMap (g ∘ Subtype.val) l.attach = _
  rw [← List.filterMap_map, List.attach_map_subtype_val]

theorem spillTraversal_spec (orig : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (hready : SpillReady orig) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (st : SpillState), TInv orig visited blocks st →
      (∀ q ∈ pending, ∀ e ∈ q.2, Good st e.temporary) →
      ∀ r, spillTraversal orig spilled maxAge pending visited blocks st = .ok r →
        TInv orig r.2.2 r.1 r.2.1 := by
  intro pending visited blocks st
  induction pending, visited, blocks, st using spillTraversal.induct orig with
  | case1 visited blocks st =>
      intro h _ r hr
      rw [spillTraversal] at hr; cases hr; exact h
  | case2 visited blocks st index eqs pending hvis ih =>
      intro h hp r hr
      rw [spillTraversal, dif_pos hvis] at hr
      exact ih h (fun q hq => hp q (by simp [hq])) r hr
  | case3 visited blocks st index eqs pending hvis hnone =>
      intro h hp r hr
      rw [spillTraversal, dif_neg hvis] at hr
      split at hr
      · simp [throw, throwThe, MonadExceptOf.throw] at hr
      · next heq => rw [hnone] at heq; cases heq
  | case4 visited blocks st index eqs pending hvis block hblock ih =>
      intro h hp r hr
      rw [spillTraversal, dif_neg hvis] at hr
      split at hr
      · next heq => rw [hblock] at heq; cases heq
      · next block' heq =>
        rw [hblock] at heq; cases heq
        dsimp only at hr
        obtain ⟨⟨u, st1⟩, h1, h2⟩ := Colorability.except_bind_ok hr
        have hvis' : visited.contains index = false := Bool.eq_false_iff.mpr hvis
        obtain ⟨hT, hW, heq1⟩ := block_step orig spilled maxAge hready h hvis' hblock eqs
          (fun e he => hp (index, eqs) (by simp) e he) st1 h1
        have key := ih st1
        simp only [dite_eq_ite] at key
        erw [filterMap_attach_val block.successors (fun succ => match orig.blocks[succ]? with
          | some next => if (next.predecessors.length == 1) = true then some (succ, st1.equations)
            else none
          | none => none)] at key
        refine key hT ?_ r h2
        intro q hq e he
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨succ, _, hq⟩ := List.mem_filterMap.mp hq
          revert hq
          split
          · split
            · intro hq; cases hq; exact heq1 e he
            · intro hq; cases hq
          · intro hq; cases hq
        · exact hW _ (hp q (by simp [hq]) e he)

theorem registerNode_of_notStack {f : XFunction} {x : Nat} (h : NotStack (variableInfo f x)) :
    registerNode f x = true := by
  unfold registerNode
  split
  · next sl d t hfix => exact absurd hfix (h sl d t)
  · rfl

/-- **Spill-insertion provenance.** `insertSpills` extends the variable table, every register
temporary of its result is in range and not stack-fixed, and every fresh variable is a register
temporary (a reload destination or spill source). -/
theorem insertSpills_spec (orig : XFunction) (spilled : IndexSet) (round : Nat)
    (hready : SpillReady orig) (f : XFunction) (reused : Nat)
    (h : insertSpills orig spilled round = .ok (f, reused)) :
    orig.variables.size ≤ f.variables.size ∧
      (∀ x < orig.variables.size, f.variables[x]? = orig.variables[x]?) ∧
      (∀ x, IsRegisterTemp f x → x < f.variables.size ∧ registerNode f x = true) ∧
      (∀ v, orig.variables.size ≤ v → v < f.variables.size → IsRegisterTemp f v) := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  have hT := spillTraversal_spec orig spilled _ hready _ {} orig.blocks { variables := orig.variables }
    ⟨rfl, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, fun x h1 h2 => absurd h2 (by simpa using h1),
      fun j hj => by simp at hj, fun v h1 h2 => absurd h2 (by simpa using h1)⟩
    (by intro q hq e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; simp at he) _ h1
  simp only at hT
  refine ⟨hT.grow, hT.same, ?_, ?_⟩
  · rintro x ⟨blk, hblk, ins, hins, hx⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hblk
    rw [Array.getElem?_toList] at hj
    cases hv : visited.contains j
    · rw [hT.unvisited j hv] at hj
      have hb : blk ∈ orig.blocks.toList := by
        rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hj
      obtain ⟨hlt, hns⟩ := (hready blk hb ins hins).1 x hx
      refine ⟨by show x < st.variables.size; have := hT.grow; omega, registerNode_of_notStack ?_⟩
      show NotStack (st.variables[x]?.getD _)
      rw [hT.same x hlt]; exact hns
    · obtain ⟨hlt, hns⟩ := hT.done j hv blk hj ins hins x hx
      exact ⟨hlt, registerNode_of_notStack hns⟩
  · intro v h1 h2
    obtain ⟨j, _, blk, hblk, ins, hins, hv⟩ := hT.cover v h1 h2
    refine ⟨blk, ?_, ins, hins, hv⟩
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hblk

theorem push_loop_size {β : Type} (g : Nat → Array β → Except String (ForInStep (Array β)))
    (hg : ∀ i ls step, g i ls = .ok step → ∃ l, step = .yield (ls.push l)) :
    ∀ (n a : Nat) (locs result : Array β), forIn (List.range' a n) locs g = .ok result →
      result.size = locs.size + n
  | 0, a, locs, result, h => by simp [List.range'] at h; cases h; rfl
  | n + 1, a, locs, result, h => by
      rw [List.range'_succ, List.forIn_cons] at h
      cases hgi : g a locs with
      | error e => rw [hgi] at h; cases h
      | ok step =>
          rw [hgi] at h
          obtain ⟨l, rfl⟩ := hg a locs step hgi
          have := push_loop_size g hg n (a + 1) (locs.push l) result h
          simp at this; omega

theorem assignColors_size (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (coloring : Coloring)
    (h : assignColors context function state = .ok coloring) :
    coloring.locations.size = function.variables.size := by
  unfold assignColors at h
  obtain ⟨s1, _, h2⟩ := Colorability.except_bind_ok h
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have := push_loop_size _ ?_ _ 0 #[] locs h3
  · simpa using this
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals intro hs; subst hs; exact ⟨_, rfl⟩

theorem findColoring_size (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : XFunction) (liveness : Liveness) (coloring : Coloring)
    (h : findColoring cfg context f liveness = .ok coloring) :
    coloring.locations.size = f.variables.size := by
  unfold findColoring at h
  exact assignColors_size _ _ _ _ h

/-- **Round provenance.** In every allocation round over a spill-ready original function, all
register temporaries receive machine registers and so do all fresh spill temporaries. -/
theorem round_registers (cfg : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (spilled : IndexSet) (round : Nat) (function : XFunction)
    (reused : Nat) (liveness : Liveness) (coloring : Coloring) (hready : SpillReady original)
    (h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat)))
    (h2 : findColoring cfg context function liveness = .ok coloring) :
    FreshInRegisters original.variables.size coloring ∧
      ∀ x, IsRegisterTemp function x → ∃ r, coloring.locations[x]? = some (.R r) := by
  have hsize := findColoring_size cfg context function liveness coloring h2
  have key : (orig_le : original.variables.size ≤ function.variables.size) →
      (∀ x, IsRegisterTemp function x → x < function.variables.size ∧ registerNode function x = true) →
      (∀ v, original.variables.size ≤ v → v < function.variables.size → IsRegisterTemp function v) →
      FreshInRegisters original.variables.size coloring ∧
        ∀ x, IsRegisterTemp function x → ∃ r, coloring.locations[x]? = some (.R r) := by
    intro _ htemp hfresh
    have hreg : ∀ x, IsRegisterTemp function x → ∀ l, coloring.locations[x]? = some l → ∃ r, l = .R r :=
      fun x hx l hl => findColoring_registerTemp cfg context function liveness coloring h2 x hx
        (htemp x hx).1 (htemp x hx).2 l hl
    refine ⟨fun v l hv hl => hreg v (hfresh v hv ?_) l hl, fun x hx => ?_⟩
    · rw [← hsize]; exact (Array.getElem?_eq_some_iff.mp hl).1
    · have hlt : x < coloring.locations.size := by rw [hsize]; exact (htemp x hx).1
      obtain ⟨r, hr⟩ := hreg x hx _ (Array.getElem?_eq_getElem hlt)
      exact ⟨r, by rw [Array.getElem?_eq_getElem hlt, hr]⟩
  by_cases hr : (round == 0) = true
  · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    refine key (Nat.le_refl _) ?_ (fun v h1 h2 => absurd h2 (by omega))
    rintro x ⟨blk, hblk, ins, hins, hx⟩
    obtain ⟨hlt, hns⟩ := (hready blk hblk ins hins).1 x hx
    exact ⟨hlt, registerNode_of_notStack hns⟩
  · simp only [hr, Bool.false_eq_true, ite_false] at h1
    obtain ⟨h1, _, h3, h4⟩ := insertSpills_spec original spilled round hready function reused h1
    exact key h1 h3 h4

/-- **§2.3.** Over a spill-ready original function, `neededSpills` never fails with "machine
register required", and a round that requests spills always continues to the next round: the
"spill temporary could not be allocated" check never fires. -/
theorem round_spills (cfg : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (dead round : Nat) (spilled : IndexSet) (function : XFunction)
    (reused : Nat) (liveness : Liveness) (coloring : Coloring) (hready : SpillReady original)
    (h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat)))
    (h2 : analyzeLiveness function = .ok liveness)
    (h3 : findColoring cfg context function liveness = .ok coloring) :
    (∀ e, neededSpills function coloring = .error e → e ≠ machineRegisterError) ∧
      ∀ needed, neededSpills function coloring = .ok needed → needed.isEmpty = false →
        allocationRounds cfg context original dead round spilled =
          if spilled.size < (setUnion spilled needed).size ∧
              (setUnion spilled needed).size ≤ original.variables.size then
            allocationRounds cfg context original dead (round + 1) (setUnion spilled needed)
          else .error noProgressError := by
  obtain ⟨hfresh, htemps⟩ := round_registers cfg context original spilled round function reused
    liveness coloring hready h1 h3
  exact ⟨fun e he => neededSpills_error function coloring e htemps he,
    fun needed hn hne => allocationRounds_spill_step cfg context original dead round spilled
      function reused liveness coloring needed h1 h2 h3 hn hne hfresh⟩

end CompCert4Lean.Allocator.Complete.Provenance
