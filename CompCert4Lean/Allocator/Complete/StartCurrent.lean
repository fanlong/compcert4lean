import CompCert4Lean.Allocator.Complete.FilteredReuse

set_option autoImplicit false

/-!
# Current range roots at block starts (statements)

`Current t origin j v`: `v` is the range root of its RTL register at the start of block `j`, and
live there in the first XTL's liveness. `EdgeCurrent`: how currency crosses an edge of the
dead-code-eliminated first XTL.
`EntryShape`: the entry block only moves non-roots.
-/

namespace CompCert4Lean.Allocator.Complete.StartCurrent

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Allocator.Complete BudgetAnnotation
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Config (CompilerConfig)

/-- `v` is the root of its register's range at the start of block `j`, and live there in the
first XTL. -/
def Current (t : Trace) (origin : Array (List Nat)) (j v : Nat) : Prop :=
  (∃ k i, origin[v]? = some [k] ∧ (t.ranges.entries[j]?.getD {}).before[k]? = some i ∧
      rangeRoot t.ranges.parents i = v) ∧
    (t.initialLiveness.before[j]?.getD {}).contains v = true

/-- **Currency across an edge (statement).** Along an edge `p → j` of the dead-code-eliminated
first XTL (the input of every spill round): a value current at the start of `j` is current at the
start of `p` or defined in `p` (unless `p` is the entry block); no other variable `p` defines
shares its register; and if `p`'s RTL instruction defines its register (other than by a
self-move, `closedDefs`), `p` defines it. -/
def EdgeCurrent (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (p : Nat) (b0 : XBlock), (eliminateDeadCode t.initial t.initialLiveness).1.blocks[p]? = some b0 →
    ∀ j ∈ b0.successors, ∀ v, Current t origin j v →
      (p ≠ t.initial.entry → Current t origin p v ∨ ∃ y ∈ b0.instructions, v ∈ xtlDefs y) ∧
      (∀ y ∈ b0.instructions, ∀ d ∈ xtlDefs y, d ≠ v →
        ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD []) ∧
      (∀ ins, PTree.get b0.source t.source.fn_code = some ins →
        ∀ k ∈ origin[v]?.getD [], k ∈ closedDefs ins →
          ∃ y ∈ b0.instructions, v ∈ xtlDefs y)

/-- **The entry block (statement).** The dead-code-eliminated entry block only moves non-roots
(the parameters' locations) and branches. -/
def EntryShape (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ b0, (eliminateDeadCode t.initial t.initialLiveness).1.blocks[t.initial.entry]? = some b0 →
    ∀ y ∈ b0.instructions,
      (∃ a d, y = .move a d ∧ origin[a]?.getD [] = []) ∨
      (∃ srcs ds it ft, y = .parmove srcs ds it ft ∧ ∀ a ∈ srcs, origin[a]?.getD [] = []) ∨
      ∃ n, y = .branch n

end CompCert4Lean.Allocator.Complete.StartCurrent
