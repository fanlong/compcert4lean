import CompCert4Lean.Allocator.Complete.SpillLoop
import CompCert4Lean.Allocator.Complete.ErrorsOnly
import CompCert4Lean.Backend.RTLtypingComplete

set_option autoImplicit false

/-!
# The per-round obligations of the spill loop

The functions the spill loop works on (`IsOriginal`, `RoundReaches`) and the per-round
facts `RegallocComplete.rounds_ok` consumes: `ColorabilityObligation` (proved from the
`Degenerate` premise in `RegallocComplete.colorability_of_degenerate`) and
`EmissionObligation` (proved, `EmitReady.emissionObligation`).
-/

namespace CompCert4Lean.Allocator.Complete.RegallocComplete

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.SpillLoop CompCert4Lean.Allocator.Complete.Provenance
open CompCert4Lean.Allocator.Complete.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Backend.RTLtyping (regenv wt_function wt_program)
open CompCert4Lean.Config (CompilerConfig)
/-! ## The functions the spill loop works on -/

/-- `original` is the XTL function `allocate` hands to the spill loop: `buildXTL` of the source
under `env`, after dead-code elimination (`dead` instructions removed). -/
def IsOriginal (cfg : CompilerConfig) (f : RTL.function) (env : regenv) (original : XFunction)
    (dead : Nat) : Prop :=
  ∃ initial liveness, buildXTL cfg f env = .ok initial ∧ analyzeLiveness initial = .ok liveness ∧
    eliminateDeadCode initial liveness = (original, dead)

/-- No spilled variable is fixed to a machine register. -/
def SpillFix (original : XFunction) (spilled : IndexSet) : Prop :=
  ∀ x, spilled.contains x = true → ∀ m, (variableInfo original x).fixed ≠ some (.R m)

/-- Round `round` of the spill loop, with spill set `spilled`, works on `function`. -/
def RoundReaches (original : XFunction) (round : Nat) (spilled : IndexSet) (function : XFunction)
    (reused : Nat) : Prop :=
  (RoundInv original round spilled ∧ SpillFix original spilled) ∧
    (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat))

/-! ## Obligations not yet proved -/

/-- Colorability (plan §2.1): coloring raises none of its failures in any round. -/
structure ColorabilityObligation (cfg : CompilerConfig) (context : AllocationContext)
    (original : XFunction) : Prop where
  /-- `findColoring` raises none of `colorMessages` (its only failures,
  `findColoring_outcome`). "Unspillable temporary has no available machine register" is
  excluded by `Colorability.assignColors_no_unspillable_error` once the worklist phase is shown
  to establish `Colorability.selectBound` (§2.1, using `reservedAdmissible` and `builtinFits` for
  pool sizes and inline-asm demand). "Missing color for an interference node" and "empty
  machine register class" need node indices in range and
  `registerPool_length_of_reservedWellFormed` (§2.2). -/
  color : ∀ round spilled function reused l,
    RoundReaches original round spilled function reused → analyzeLiveness function = .ok l →
    ∀ m ∈ colorMessages, findColoring cfg context function l ≠ .error m

/-- LTL emission (plan §5.7, §5.9): the emitter's semantic checks pass in the final round. -/
structure EmissionObligation (cfg : CompilerConfig) (context : AllocationContext)
    (original : XFunction) : Prop where
  /-- When no spill is requested, `emitLTL` raises none of `ltlMessages` (its only failures on
  well-formed XTL, `emitLTL_outcome`): no unresolved stack-to-stack move (`neededSpills` is
  empty), operands needing a register have one, and parallel-move temporaries have the right
  class and do not alias operands (from `Provenance.round_registers` and the coloring's
  interference constraints, §5.7). -/
  emit : ∀ round spilled function reused l coloring needed,
    RoundReaches original round spilled function reused → analyzeLiveness function = .ok l →
    findColoring cfg context function l = .ok coloring →
    neededSpills function coloring = .ok needed → needed.isEmpty = true →
    ∀ m ∈ ltlMessages, emitLTL function coloring ≠ .error m

end CompCert4Lean.Allocator.Complete.RegallocComplete
