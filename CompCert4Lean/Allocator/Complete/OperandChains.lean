import CompCert4Lean.Allocator.Complete.ShapeWebs
import CompCert4Lean.Allocator.Complete.CallPremises

set_option autoImplicit false

/-!
# Operands written before the core of a block (`WrittenOperands`)

The moves before the core instruction of a block (constraint moves, parallel argument moves,
reloads) feed its operands. Following the move chain of an operand back to the start of the
block (`ShapeKeys.flowSrc`, from the last instruction back) ends at a range root whose origin is
the operand's RTL register, or at a variable the moves never write (whose start holds are
`ShapeWebs.StartArgs`' business).
-/

namespace CompCert4Lean.Allocator.Complete.OperandChains

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Config (CompilerConfig)

/-- The RTL register and XTL variable of a call target held in a register. -/
def targetPairs : Sum reg ident → Sum Nat ident → List (reg × Nat)
  | .inl r, .inl v => [(r, v)]
  | _, _ => []

/-- The RTL operands of `ins` paired with the XTL operands of its core instruction `x`:
`ShapeWebs.argPairs`, plus call and tail-call arguments and register targets, and the leaves
of builtin arguments (except debug annotations, whose arguments dead-code elimination may
drop). -/
def operandPairs : RTL.instruction → XInstruction → List (reg × Nat)
  | .Icall _ ros args _ _, .call _ tgt xargs _ => args.zip xargs ++ targetPairs ros tgt
  | .Itailcall _ ros args, .tailcall _ tgt xargs => args.zip xargs ++ targetPairs ros tgt
  | .Ibuiltin (.EF_debug ..) _ _ _, _ => []
  | .Ibuiltin _ args _ _, .builtin _ xargs _ =>
      (params_of_builtin_args args).zip (params_of_builtin_args xargs)
  | ins, x => ShapeWebs.argPairs ins x

/-- The variable whose value at the start of the block `v` holds after `pre`. -/
def chain (pre : List XInstruction) (v : Nat) : Nat := pre.foldr ShapeKeys.flowSrc v

/-- **Operand chains (statement).** In a covered or call-like non-entry block of the final round,
the move chain of every operand of the core instruction, followed back through the instructions
before it, ends at a variable whose origin is the operand's RTL register, or at one those
instructions never write. -/
def WrittenOperands (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
      (ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x ≠ .mv →
    ∀ p ∈ operandPairs ins x,
      regKey p.1 ∈ (origin[chain pre p.2]?.getD []) ∨
        ∀ y ∈ pre, chain pre p.2 ∉ SlotSeparation.instrDefs y

/-- The range root `makeBlock` reads RTL register `r` from at the start of block `i`. -/
def useRoot (t : Trace) (i : Nat) (r : reg) : Nat :=
  rangeRoot t.ranges.parents (((t.ranges.entries[i]?.getD {}).before[regKey r]?).getD 0)

/-- **Operand chains before spilling (statement).** The DCE/spill boundary of
`WrittenOperands`: in a covered or call-like non-entry block of the dead-code-eliminated
function (the input of every spill round), every non-move instruction with operand pairs has only
moves before it, and the move chain of each of its operands ends at the operand's range root, whose
origin is the operand's RTL register. -/
def ElimOperands (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = some b →
      i ≠ t.initial.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins →
      (ShapeKeys.Covered ins ∨ CallPremises.CallLike ins) →
    ∀ pre x post, b.instructions = pre ++ x :: post → ShapeMatching.xtok x ≠ .mv →
      operandPairs ins x ≠ [] →
      (∀ y ∈ pre, ShapeMatching.xtok y = .mv) ∧
        ∀ p ∈ operandPairs ins x, chain pre p.2 = useRoot t i p.1 ∧
          regKey p.1 ∈ (origin[useRoot t i p.1]?.getD [])

end CompCert4Lean.Allocator.Complete.OperandChains
