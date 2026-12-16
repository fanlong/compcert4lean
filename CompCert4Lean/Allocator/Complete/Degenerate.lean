import CompCert4Lean.Allocator.Complete.ColorabilityProof

/-!
# The degeneracy premise of the colouring proof

`Degenerate context function g0` says the unspillable nodes of the uncoalesced interference
graph `g0` can be ranked so that each one has fewer than `K` of its class's register
"competitors" among its neighbours, where `K` is the size of the class's register pool. A
competitor is a neighbour fixed to a machine register of the class, or an unspillable, unfixed
neighbour of the class ranked no lower. This is the statement that the subgraph of unspillable
and register-fixed nodes has an empty `K`-core (`Demand.core` measures it).

The counting mirrors `countsNeighbor`: register-fixed neighbours count by `machineClass` unless
the register is reserved (a reserved register takes no pool capacity); stack-fixed neighbours
never count. A node of class `2`
(stack-only) has an empty pool, so the premise forbids unspillable stack-only nodes.

The colouring proof (`ColorCoverProof`/`SpillPickProof`) shows that under `Degenerate` the
worklist phase never picks an unspillable node to spill. The static side (`alloc-degenerate`)
derives `Degenerate` for the graph of every allocation round.
-/

namespace CompCert4Lean.Allocator.Complete.Degenerate

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability
open Backend.Locations X86.Machregs

/-- Does neighbour `w` of `u` compete for a class-`c` register in the degeneracy premise? -/
def competes (context : AllocationContext) (function : XFunction) (g0 : Interference)
    (rank : Nat → Nat) (c u w : Nat) : Bool :=
  match (variableInfo function w).fixed with
  | some (.R register) => machineClass register == c && !context.reserved.any (regEqual register)
  | some (.S ..) => false
  | none => (g0.costs[w]?.getD {}).unspillable && nodeClass function g0 w == c &&
      decide (rank u ≤ rank w)

/-- The competitors of `u`, as a list of distinct neighbours. -/
def competitors (context : AllocationContext) (function : XFunction) (g0 : Interference)
    (rank : Nat → Nat) (u : Nat) : List Nat :=
  (g0.adjacency[u]?.getD {}).toList.filter
    (competes context function g0 rank (nodeClass function g0 u) u)

/-- Every present, unspillable, unfixed node has fewer competitors than its class has
registers. -/
def Degenerate (context : AllocationContext) (function : XFunction) (g0 : Interference) : Prop :=
  ∃ rank : Nat → Nat, ∀ u, g0.present.contains u = true →
    (g0.costs[u]?.getD {}).unspillable = true → precolored function u = false →
    (competitors context function g0 rank u).length < (selectPool context (nodeClass function g0 u)).length

end CompCert4Lean.Allocator.Complete.Degenerate
