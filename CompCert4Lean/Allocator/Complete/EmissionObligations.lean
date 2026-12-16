import CompCert4Lean.Allocator.Complete.BudgetObligations
import CompCert4Lean.Allocator.Complete.ShapeMatching
import CompCert4Lean.Allocator.Complete.ParMoves

/-!
# Emission-track fields of `BudgetObligation` (completeness plan §5.6–§5.8)

The fields of `BudgetObligations.BudgetObligation` the emission track proves.

* `pairs`: every node of the RTL function is paired with an emitted block of the same
  successors, and the entry moves exist (`ShapeMatching.allocate_pairs`).
* `split_long`: vacuous, since `pair_instr_block` never builds a split-long shape on x86-64
  (`Archi.splitlong = false`).
-/

namespace CompCert4Lean.Allocator.Complete.EmissionObligations

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Config (CompilerConfig)

/-- `BudgetObligation.pairs`. -/
theorem pairs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    ∀ tf s, allocate cfg context f = .ok (tf, s) → BudgetObligations.PairsWith f tf :=
  fun _ _ h => ShapeMatching.allocate_pairs cfg context f h


theorem pair_Iop_block_not_splitLong (op args res s b sh)
    (h : pair_Iop_block op args res s b = some sh) : BudgetObligations.isSplitLong sh = false := by
  unfold pair_Iop_block at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp at h)

theorem pair_instr_block_not_splitLong (i : RTL.instruction) (b : LTL.bblock) (sh : block_shape)
    (h : pair_instr_block i b = some sh) : BudgetObligations.isSplitLong sh = false := by
  unfold pair_instr_block at h
  simp only [CompCert4Lean.X86_64.Archi.splitlong, CompCert4Lean.X86_64.Archi.ptr64,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; rfl)
    | (simp at h)
    | exact pair_Iop_block_not_splitLong _ _ _ _ _ _ h

theorem pair_codes_not_splitLong (f : RTL.function) (tf : LTL.function) (n : RTL.node)
    (sh : block_shape) (h : PTree.get n (pair_codes f tf) = some sh) :
    BudgetObligations.isSplitLong sh = false := by
  unfold pair_codes at h
  erw [PTree.gcombine_proof _ rfl] at h
  split at h
  · exact pair_instr_block_not_splitLong _ _ _ h
  · cases h

/-- `split_long`: the split-long shapes are never paired on x86-64 (`Archi.splitlong` is
false), so the field holds vacuously. -/
theorem split_long (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) :
    ∀ (A : BudgetObligations.Annotated cfg context f) n sh, A.code n = some sh →
      BudgetObligations.isSplitLong sh = true →
      AllocationComplete.Within (transfer_aux cfg f env sh) (A.after n) (A.before n) := by
  intro A n sh h hs
  rw [pair_codes_not_splitLong f _ n sh h] at hs
  cases hs

end CompCert4Lean.Allocator.Complete.EmissionObligations
