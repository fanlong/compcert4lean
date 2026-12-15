import CompCert4Lean.Allocator.Complete.ShapeKeys
import CompCert4Lean.Allocator.Complete.SlotSeparation

set_option autoImplicit false

/-!
# Web disjointness at block ends (completeness plan §5.6–§5.7, item (b))

Statement only. In the final round, at the end of a covered block whose RTL instruction defines
`res` (an operation or a load), a variable live there whose annotation holds include the key of
`res` is written by the block's XTL `op`/`load` or by an instruction after it. When the definition
was eliminated as dead (no `op`/`load` left), no live variable holds `res` at the end, which is what
the validator's `reg_unconstrained` check on a dead operation needs.

The key trace `ShapeKeys` asks for is value flow on every variable (roots included): start from
the annotation's holds, copy keys along moves, reloads, spills and parallel moves, and at the
block's `op`/`load` remove `res` from every variable and give the destination `[res]`. Under it
`DefKeys` holds by construction; `KeyTrace.finish` and `KeyTrace.dead` use `DefWebs`. At calls and
builtins the trace also empties the clobbered machine registers and outgoing slots other than the
result, and at the block end it applies the annotation's own filter (`holdsClose`: lost RTL
definitions leave every non-root), which only matters in dead-definition blocks.

`DefWebs` is about the annotation's end holds, which include that filter
(`AnnotationEdges.holdsAtBlocks_close`). For roots it is the range lemma. A temporary holding `res`
at the end got it from a spill of a root of `res`, which the block's `op` or a reload defines at
or after `x`. When the definition is lost, the filter removes `res`. (Earlier forms were false: a
form about the holds just before the definition, because a both-spilled move's temporary can hold a
stale key of the redefined register until a later spill; and this form over the unfiltered holds,
because nothing removed the key of a definition dead-code elimination had removed.)
-/

namespace CompCert4Lean.Allocator.Complete.ShapeWebs

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Config (CompilerConfig)

/-- The RTL register an RTL instruction defines by an operation or a load. -/
def defResult : RTL.instruction → Option reg
  | .Iop _ _ res _ | .Iload _ _ _ res _ => some res
  | _ => none

/-- The XTL variable an `op` or `load` defines. -/
def defVar : XInstruction → Option Nat
  | .op _ _ d | .load _ _ _ d => some d
  | _ => none

/-- **Web disjointness (statement).** -/
def DefWebs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins res, PTree.get b.source f.fn_code = some ins → ShapeKeys.Covered ins →
      defResult ins = some res →
    ∀ z ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
      PArith.BinPos.Pos.of_nat k = res →
      ∃ pre x post, b.instructions = pre ++ x :: post ∧ defVar x ≠ none ∧
        ∃ y ∈ x :: post, z ∈ SlotSeparation.instrDefs y

/-- The RTL arguments of `ins` paired with the XTL operands of `x` that `ShapeKeys.ArgKeys`
relates, position by position. -/
def argPairs : RTL.instruction → XInstruction → List (reg × Nat)
  | .Iop _ args _ _, .op _ xargs _ | .Iload _ _ args _ _, .load _ _ xargs _
  | .Icond _ args _ _, .cond _ xargs _ _ => args.zip xargs
  | .Istore _ _ args src _, .store _ _ xargs xs => (src :: args).zip (xs :: xargs)
  | .Ijumptable arg _, .jumptable xa _ => [(arg, xa)]
  | .Ireturn (some arg), .ret xs => [arg].zip xs
  | _, _ => []

/-- **Operands at block start (statement, item (c2)).** In a covered non-entry block of the final
round, an XTL operand the block does not write before its use holds its RTL register's key in the
annotation's holds at the start of the block. For a range root this is its origin; for a reload
temporary reused from a predecessor's reload equation it says the annotation's filter (at the
definition of another range of the same register) never removed the key it is reused for. -/
def StartArgs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins → ShapeKeys.Covered ins →
    ∀ pre x post, b.instructions = pre ++ x :: post →
    ∀ p ∈ argPairs ins x, (∀ y ∈ pre, p.2 ∉ SlotSeparation.instrDefs y) →
      regKey p.1 ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) p.2

end CompCert4Lean.Allocator.Complete.ShapeWebs
