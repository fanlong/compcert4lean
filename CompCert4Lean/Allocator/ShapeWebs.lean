import CompCert4Lean.Allocator.ShapeKeys

set_option autoImplicit false

/-!
# Web disjointness at definitions (completeness plan §5.6–§5.7, item (b))

Statement only. In the final round, where a covered block defines RTL register `res` (an XTL
`op` or `load` into `d`), no other variable live just after the definition holds the key of
`res` in the forward holds just before it. Where the definition was eliminated as dead
(`ShapeKeys.deadResult`), nothing live at the end of the block holds it. The holds are the
annotation's (`holdsAtBlocks` start of the block, then `holdsStep` along it); a range root holds
exactly its origin key, so for roots this says that two live ranges of `res` are never live
together across a definition of `res`; for reload and spill temporaries, that no temporary of
another range of `res` is live there.

`ShapeKeys`' `DefKeys` (no other live variable holds `res` after the definition) and
`KeyTrace.dead` are proved from it.
-/

namespace CompCert4Lean.Allocator.ShapeWebs

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator BudgetAnnotation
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
    ∀ ins res, PTree.get b.source f.fn_code = some ins → defResult ins = some res →
      (∀ pre x post d, b.instructions = pre ++ x :: post → defVar x = some d →
        ∀ z ∈ post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {}), z ≠ d →
        ∀ k ∈ holdsOf origin
            (pre.foldl (holdsStep origin) ((holdsAtBlocks t origin).1[i]?.getD {})) z,
          PArith.BinPos.Pos.of_nat k ≠ res) ∧
      (ShapeKeys.deadResult ins b.instructions = some res →
        ∀ z ∈ t.liveness.after[i]?.getD {},
        ∀ k ∈ holdsOf origin
            (b.instructions.foldl (holdsStep origin) ((holdsAtBlocks t origin).1[i]?.getD {})) z,
          PArith.BinPos.Pos.of_nat k ≠ res)


end CompCert4Lean.Allocator.ShapeWebs
