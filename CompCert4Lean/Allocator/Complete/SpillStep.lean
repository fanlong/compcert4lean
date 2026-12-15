import CompCert4Lean.Allocator.Complete.Spilling
import CompCert4Lean.Allocator.Complete.Errors

set_option autoImplicit false

/-!
# Runs of `spillStep`

`spillStep spilled maxAge b` is `spillInstruction spilled maxAge`, except that when `b` holds
(the block `touchesOutside`) it clears the reload equations before and after the instruction.
A run of it is a run of `spillInstruction` between those clears; an invariant `spillInstruction`
keeps and clearing the equations keeps, `spillStep` keeps too, and so does a `forM` of it.
-/

namespace CompCert4Lean.Allocator.Complete.SpillStep

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

/-- Clear the reload equations when `b` holds. -/
def clearIf (b : Bool) (s : SpillState) : SpillState := if b then { s with equations := [] } else s

@[simp] theorem clearIf_false (s : SpillState) : clearIf false s = s := rfl
@[simp] theorem clearIf_true (s : SpillState) : clearIf true s = { s with equations := [] } := rfl

@[simp] theorem clearIf_code (b : Bool) (s : SpillState) : (clearIf b s).code = s.code := by
  cases b <;> rfl
@[simp] theorem clearIf_variables (b : Bool) (s : SpillState) :
    (clearIf b s).variables = s.variables := by cases b <;> rfl
@[simp] theorem clearIf_reloadsReused (b : Bool) (s : SpillState) :
    (clearIf b s).reloadsReused = s.reloadsReused := by cases b <;> rfl

/-- Whether block `j` of `O` `touchesOutside`, so that `spillTraversal` isolates its steps. -/
def blockTouches (O : XFunction) (j : Nat) : Bool := (O.blocks[j]?.map touchesOutside).getD false

theorem blockTouches_eq {O : XFunction} {j : Nat} {b0 : XBlock} (h : O.blocks[j]? = some b0) :
    blockTouches O j = touchesOutside b0 := by simp [blockTouches, h]

theorem mem_clearIf {b : Bool} {s : SpillState} {e : Equation}
    (h : e ∈ (clearIf b s).equations) : e ∈ s.equations := by
  cases b
  · exact h
  · simp at h

theorem spillStep_false (spilled : IndexSet) (maxAge : Nat) :
    spillStep spilled maxAge false = spillInstruction spilled maxAge := rfl

theorem run_bind' {α β : Type} {m : SpillM α} {k : α → SpillM β} {s s'' : SpillState} {b : β}
    (h : (m >>= k).run s = .ok (b, s'')) :
    ∃ a s1, m.run s = .ok (a, s1) ∧ (k a).run s1 = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok r => rw [hm] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem run_modify' {f : SpillState → SpillState} {s s' : SpillState} {u : Unit}
    (h : (modify f : SpillM Unit).run s = .ok (u, s')) : s' = f s := by
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Pure.pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- A run of `spillStep` is a run of `spillInstruction` between two `clearIf`s. -/
theorem spillStep_run {spilled : IndexSet} {maxAge : Nat} {b : Bool} {x : XInstruction}
    {s s' : SpillState} {u : Unit} (h : (spillStep spilled maxAge b x).run s = .ok (u, s')) :
    ∃ s1, (spillInstruction spilled maxAge x).run (clearIf b s) = .ok ((), s1) ∧
      s' = clearIf b s1 := by
  cases b with
  | false => exact ⟨s', h, rfl⟩
  | true =>
      simp only [spillStep, ite_true] at h
      obtain ⟨_, s0, h0, h⟩ := run_bind' h
      obtain ⟨_, s1, h1, h2⟩ := run_bind' h
      rw [run_modify' h0] at h1
      exact ⟨s1, h1, run_modify' h2⟩

/-- An invariant of `spillInstruction` runs that clearing the equations keeps is one of
`spillStep` runs. -/
theorem spillStep_inv {spilled : IndexSet} {maxAge : Nat} {b : Bool} {x : XInstruction}
    (P : SpillState → Prop) (hclear : ∀ s, P s → P { s with equations := [] })
    (hstep : ∀ s s', P s → (spillInstruction spilled maxAge x).run s = .ok ((), s') → P s')
    {s s' : SpillState} {u : Unit} (hs : P s)
    (h : (spillStep spilled maxAge b x).run s = .ok (u, s')) : P s' := by
  obtain ⟨s1, h1, rfl⟩ := spillStep_run h
  have hc : ∀ t, P t → P (clearIf b t) := fun t ht => by cases b <;> simp [ht, hclear]
  exact hc _ (hstep _ _ (hc _ hs) h1)

/-- `spillStep_inv` through a `forM`. -/
theorem forM_spillStep_inv {spilled : IndexSet} {maxAge : Nat} {b : Bool}
    (P : SpillState → Prop) (hclear : ∀ s, P s → P { s with equations := [] }) :
    ∀ (L : List XInstruction),
    (∀ x ∈ L, ∀ s s', P s → (spillInstruction spilled maxAge x).run s = .ok ((), s') → P s') →
    ∀ {s s' : SpillState} {u : PUnit}, P s → (L.forM (spillStep spilled maxAge b)).run s = .ok (u, s') →
      P s'
  | [], _, s, s', _, hs, h => by
      simp only [List.forM, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      exact h.2 ▸ hs
  | x :: L, hx, s, s', _, hs, h => by
      simp only [List.forM] at h
      obtain ⟨_, s1, h1, h⟩ := run_bind' h
      exact forM_spillStep_inv P hclear L (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (spillStep_inv P hclear (hx x List.mem_cons_self) hs h1) h

/-- `SOutcome` invariants of `spillInstruction` that clearing the equations keeps hold of
`spillStep`. -/
theorem soutcome_spillStep {allowed : List String} {P : SpillState → Prop}
    (hclear : ∀ s, P s → P { s with equations := [] }) {spilled : IndexSet} {maxAge : Nat}
    {b : Bool} {x : XInstruction}
    (h : SOutcome allowed P (fun _ => P) (spillInstruction spilled maxAge x)) :
    SOutcome allowed P (fun _ => P) (spillStep spilled maxAge b x) := by
  unfold spillStep
  split
  · exact SOutcome.bind (SOutcome.modify' hclear) fun _ =>
      SOutcome.bind h fun _ => SOutcome.modify' hclear
  · exact h

end CompCert4Lean.Allocator.Complete.SpillStep
