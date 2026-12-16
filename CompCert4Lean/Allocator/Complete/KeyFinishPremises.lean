import CompCert4Lean.Allocator.Complete.KeyTraceProof

set_option autoImplicit false

/-!
# Allocator statements behind the `finish` field of the key trace

`KeyTraceProof.keys` follows the annotation's holds through a block, except at the block's core
instruction (operation, load, call or builtin with a register result). There the RTL result's key
leaves every other variable at once, and a call or builtin clears the variables it clobbers. The
annotation instead filters the result's key when a range root of the result is defined, or in
`holdsClose`. These statements say that the two agree at the end of the block:

* `RootDefs`: a range root a block defines originates from the block's RTL result.
* `DefChains`: a variable live after the block that the annotation says holds the RTL result's key
  got its value along moves from the core's destination.
* `ClobberDead`: a variable a call or builtin clobbers is dead after it, unless it is the result.
* `Terminal`: nothing is live after a return or tail call.

All four are checked on the corpus by `tests/allocator/keys/KeysProbe.lean`.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof
open CompCert4Lean.Config (CompilerConfig)

/-- The variable a core instruction gives the RTL result's key. -/
def coreDest : XInstruction → Option Nat
  | .op _ _ d | .load _ _ _ d | .call _ _ _ [d] | .builtin _ _ (.BR d) => some d
  | _ => none

/-- A builtin result the allocator's key trace handles: a register or nothing. A split-long
result has no RTL definition (`instr_defs`) and its halves have no key. -/
def SimpleRes : builtin_res reg → Prop
  | .BR _ | .BR_none => True
  | .BR_splitlong .. => False

/-- **Source premise.** Every builtin of `f` has a register result or none. The validator
(`remove_equations_builtin_res`, as upstream) rejects every RTL `BR_splitlong` result, so no
allocation of a function with one passes `check_function`; selection never emits one. -/
def SimpleBuiltins (f : RTL.function) : Prop :=
  ∀ pc ef args res s, PTree.get pc f.fn_code = some (.Ibuiltin ef args res s) → SimpleRes res

theorem SimpleBuiltins.at {f : RTL.function} (h : SimpleBuiltins f) {pc : RTL.node}
    {ins : RTL.instruction} (hget : PTree.get pc f.fn_code = some ins) :
    ∀ ef args res s, ins = .Ibuiltin ef args res s → SimpleRes res := by
  rintro ef args res s rfl
  exact h pc ef args res s hget

/-- The blocks the statements are about: non-entry blocks of the final round whose RTL
instruction is covered or call-like, with a simple result if it is a builtin. -/
def AtBlock (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (P : Trace → Array (List Nat) → Nat → XBlock → RTL.instruction → Prop) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ ins, PTree.get b.source f.fn_code = some ins → (Covered ins ∨ CallPremises.CallLike ins) →
      (∀ ef args res s, ins = .Ibuiltin ef args res s → SimpleRes res) →
      P t origin i b ins

/-- **Allocator statement.** Every range root a block defines originates from its RTL result. -/
def RootDefs (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun _ origin _ b ins =>
    ∀ x ∈ b.instructions, ∀ z ∈ xtlDefs x, ∀ k ∈ origin[z]?.getD [],
      some k = (resKey ins).map regKey

/-- **Allocator statement.** A variable live after the block that holds the RTL result's key in
the annotation's end holds received it along moves from the core's destination: the block is
`pre ++ x :: post` with `x` the core and `post` only moves and the branch. -/
def DefChains (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t origin i b ins =>
    ∀ z ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
      some k = (resKey ins).map regKey →
      ∃ pre x post, b.instructions = pre ++ x :: post ∧ coreDest x = some (post.foldr flowSrc z) ∧
        ∀ y ∈ post, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n

/-- **Allocator statement.** A variable a call or builtin clobbers is dead after it, unless it is
the result. -/
def ClobberDead (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ i b _ =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
    ∀ z ∈ liveAt t i b.instructions (pre.length + 1),
      (∀ sg tgt args rs, x = .call sg tgt args rs → z ∉ rs → callClobbered cfg t z = false) ∧
      (∀ ef args res, x = .builtin ef args res → (∀ v, res = .BR v → z ≠ v) →
        builtinClobbered ef z = false)

/-- **Allocator statement.** Nothing is live after a return or tail call. -/
def Terminal (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtBlock cfg context f fun t _ i b _ =>
    ∀ pre x post, b.instructions = pre ++ x :: post →
      ((∃ xs', x = .ret xs') ∨ ∃ sg tgt args, x = .tailcall sg tgt args) →
      ∀ z, z ∉ liveAt t i b.instructions (pre.length + 1)

end CompCert4Lean.Allocator.Complete.KeyFinish
