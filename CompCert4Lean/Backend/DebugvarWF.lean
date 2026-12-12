import CompCert4Lean.Backend.Linear
import CompCert4Lean.Lib.Maps

/-!
# A fuel-free iteration for Debugvar's analysis

`iterate step m a` runs `step` until it returns `.inl`, continuing only while
the measure `m` decreases lexicographically. Debugvar's analysis uses it with
the measure `μ`: the labels of the code without a state, then the total
length of their states. `Backend/DebugvarTermination.lean` proves that every
analysis round that asks for another round lowers `μ`, so the measure check
never stops the iteration early, and that the result is the one CompCert's
fuel-bounded iteration returns whenever that one finishes.
-/

namespace CompCert4Lean.Backend.DebugvarWF

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Linear

/-! ## The labels an analysis round can update -/

def instrLabels : instruction → List positive
  | .Llabel l | .Lgoto l | .Lcond _ _ l => [l]
  | .Ljumptable _ ls => ls
  | _ => []

def codeLabels : List instruction → List positive
  | [] => []
  | i :: c => instrLabels i ++ codeLabels c

/-! ## Measure: labels without a state, then total state length -/

def unsetCount {β : Type} (L : List positive) (m : PTree.t β) : Nat :=
  (L.filter fun l => (PTree.get l m).isNone).length

def stateLength {β : Type} (len : β → Nat) (L : List positive) (m : PTree.t β) : Nat :=
  (L.map fun l => match PTree.get l m with
    | none => 0
    | some s => len s).sum

def μ {β : Type} (len : β → Nat) (L : List positive) (m : PTree.t β) : Nat × Nat :=
  (unsetCount L m, stateLength len L m)

def LexLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : Nat × Nat) : Decidable (LexLt a b) := by
  unfold LexLt; infer_instance

theorem lexLt_lex {a b : Nat × Nat} (h : LexLt a b) : Prod.Lex (· < ·) (· < ·) a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  rcases h with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · simp only at h1 h2
    subst h1
    exact Prod.Lex.right _ h2

/-! ## The iteration -/

/-- Run `step` to a final `.inl`, continuing only while `m` decreases. -/
def iterate {α : Type} (step : α → Sum α α) (m : α → Nat × Nat) (a : α) : α :=
  match step a with
  | .inl b => b
  | .inr a' => if h : LexLt (m a') (m a) then iterate step m a' else a'
termination_by m a
decreasing_by exact lexLt_lex h

theorem iterate_eq {α : Type} (step : α → Sum α α) (m : α → Nat × Nat) (a : α) :
    iterate step m a = match step a with
      | .inl b => b
      | .inr a' => if LexLt (m a') (m a) then iterate step m a' else a' := by
  rw [iterate]
  split <;> simp

end CompCert4Lean.Backend.DebugvarWF
