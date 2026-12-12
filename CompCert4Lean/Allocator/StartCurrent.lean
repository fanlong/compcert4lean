import CompCert4Lean.Allocator.FilteredReuse

set_option autoImplicit false

/-!
# Current range roots at block starts (statements)

`Current t origin j v`: `v` is the range root of its RTL register at the start of block `j`, and
live there in the first XTL's liveness. `EdgeCurrent`: along an edge `p → j` of the final round,
a value current at the start of `j` is current at the start of `p` or defined in `p`; no other
variable `p` sets shares its register; and `p`'s block-end filter keeps its register.
-/

namespace CompCert4Lean.Allocator.StartCurrent

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Allocator BudgetAnnotation
open CompCert4Lean.Config (CompilerConfig)

/-- `v` is the root of its register's range at the start of block `j`, and live there in the
first XTL. -/
def Current (t : Trace) (origin : Array (List Nat)) (j v : Nat) : Prop :=
  (∃ k i, origin[v]? = some [k] ∧ (t.ranges.entries[j]?.getD {}).before[k]? = some i ∧
      rangeRoot t.ranges.parents i = v) ∧
    (t.initialLiveness.before[j]?.getD {}).contains v = true

/-- **Currency across an edge (statement).** -/
def EdgeCurrent (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (p : Nat) (bp : XBlock), t.function.blocks[p]? = some bp → ∀ j ∈ bp.successors,
    ∀ v, Current t origin j v →
      (Current t origin p v ∨ ∃ y ∈ bp.instructions, v ∈ xtlDefs y) ∧
      (∀ y ∈ bp.instructions, ∀ d ∈ FilteredReuse.hitVars y, d ≠ v →
        ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD []) ∧
      (∀ (G : Holds) (z : Nat), (origin[z]?.getD []).isEmpty = true →
        ∀ k ∈ origin[v]?.getD [], k ∈ G.getD z [] → k ∈ (holdsClose t origin bp G).getD z [])

end CompCert4Lean.Allocator.StartCurrent
