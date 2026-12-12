import CompCert4Lean.Allocator.BudgetObligations
import CompCert4Lean.Allocator.ShapeMatching
import CompCert4Lean.Allocator.ParMoves

/-!
# Emission-track fields of `BudgetObligation` (completeness plan §5.6–§5.8)

The fields of `BudgetObligations.BudgetObligation` the emission track proves.

* `pairs`: every node of the RTL function is paired with an emitted block of the same
  successors, and the entry moves exist (`ShapeMatching.allocate_pairs`).
-/

namespace CompCert4Lean.Allocator.EmissionObligations

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Config (CompilerConfig)

/-- `BudgetObligation.pairs`. -/
theorem pairs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    ∀ tf s, allocate cfg context f = .ok (tf, s) → BudgetObligations.PairsWith f tf :=
  fun _ _ h => ShapeMatching.allocate_pairs cfg context f h

end CompCert4Lean.Allocator.EmissionObligations
