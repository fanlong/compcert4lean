import CompCert4Lean.Allocator.Complete.OperandChains
import CompCert4Lean.Allocator.Complete.SpillReuseTrace
import CompCert4Lean.Allocator.Complete.SplitStable

set_option autoImplicit false

/-!
# Operands at block start (`StartChains`, `ShapeWebs.StartArgs`)

`StartChains`: in a covered or call-like non-entry block of the final round, the move chain of an operand of the
block's core instruction (`OperandChains.chain`), when the instructions before the core never
write its end, holds the operand's RTL register in the annotation's holds at the start of the
block. `ShapeWebs.StartArgs` is the special case of a chain of length zero (`startArgs_of`).
-/

namespace CompCert4Lean.Allocator.Complete.StartArgs

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation
open CompCert4Lean.Config (CompilerConfig)

/-- **Operand chains at block start (statement).** -/
def StartChains (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
      (ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x ≠ .mv →
    ∀ p ∈ OperandChains.operandPairs ins x,
      (∀ y ∈ pre, OperandChains.chain pre p.2 ∉ SlotSeparation.instrDefs y) →
      regKey p.1 ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})
        (OperandChains.chain pre p.2)

/-- A chain through instructions that never write its start is that start. -/
theorem chain_of_nodef : ∀ (pre : List XInstruction) (v : Nat),
    (∀ y ∈ pre, v ∉ SlotSeparation.instrDefs y) → OperandChains.chain pre v = v
  | [], _, _ => rfl
  | y :: pre, v, h => by
      have ih := chain_of_nodef pre v fun z hz => h z (List.mem_cons_of_mem _ hz)
      have hy := h y List.mem_cons_self
      unfold OperandChains.chain at ih ⊢
      rw [List.foldr_cons, ih]
      cases y <;> simp only [ShapeKeys.flowSrc] <;>
        simp_all [SlotSeparation.instrDefs]
      rename_i ds _ _
      split
      · rename_i j hj
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
        have he : ds[j] = v := by simpa using hp
        exact absurd (he ▸ List.getElem_mem hlt) (by simp_all)
      · rfl

theorem operandPairs_covered {ins : RTL.instruction} (h : ShapeKeys.Covered ins)
    (x : XInstruction) : OperandChains.operandPairs ins x = ShapeWebs.argPairs ins x := by
  cases ins <;> simp only [ShapeKeys.Covered] at h <;> rfl

/-- **`StartArgs` from `StartChains`.** -/
theorem startArgs_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (h : StartChains cfg context f) : ShapeWebs.StartArgs cfg context f := by
  intro t origin ht ho i b hb hi ins hins hcov pre x post hsplit p hp hnd
  have hc := chain_of_nodef pre p.2 hnd
  have hx : ShapeMatching.xtok x ≠ .mv := fun hm => by
    cases x <;> simp [ShapeMatching.xtok] at hm <;> cases ins <;> simp [ShapeWebs.argPairs] at hp
  have := h t origin ht ho i b hb hi ins hins (.inl hcov) pre x post hsplit hx p
    (by rw [operandPairs_covered hcov]; exact hp) (by rw [hc]; exact hnd)
  rwa [hc] at this

end CompCert4Lean.Allocator.Complete.StartArgs
