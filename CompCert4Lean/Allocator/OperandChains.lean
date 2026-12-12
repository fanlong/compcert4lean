import CompCert4Lean.Allocator.ShapeWebs
import CompCert4Lean.Allocator.CallPremises

set_option autoImplicit false

/-!
# Operands written before the core of a block (`WrittenOperands`)

The moves before the core instruction of a block (constraint moves, parallel argument moves,
reloads) feed its operands. Following the move chain of an operand back to the start of the
block (`ShapeKeys.flowSrc`, from the last instruction back) ends at a range root whose origin is
the operand's RTL register, or at a variable the moves never write (whose start holds are
`ShapeWebs.StartArgs`' business).
-/

namespace CompCert4Lean.Allocator.OperandChains

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.BudgetAnnotation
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

end CompCert4Lean.Allocator.OperandChains
