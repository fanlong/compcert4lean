import CompCert4Lean.Backend.RTL
import CompCert4Lean.X86.SelectOp

/-!
# RTL free of operations and chunks x86-64 Asmgen has no code for

`NoUnsupportedOps` says an RTL function has no `Omakelong`/`Ohighlong`, no
conditional move (`Osel`) on a float type or under a condition whose x86 test
is a disjunction (`Cond_or`: exactly the conditions `SelectOp.select_swap`
flags), and no `Many32`/`Many64` load or store. It gives the allocator's
`RTLSupported` hypothesis (`Allocator/AsmgenSupport.lean`).

The predicate is stated per instruction, so passes that copy or drop
instructions preserve it pointwise. The lemmas proving that Selection, RTLgen
and the RTL optimizations establish and preserve it live beside the passes'
typing-preservation proofs.
-/

namespace CompCert4Lean.Backend.RTLSupportedOps

open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.X86.Op

/-- An operation x86-64 Asmgen has code for. A conditional move is on `Tint` or
`Tlong`, the types Selection's `select_supported` admits. -/
def opOK : operation → Bool
  | .Omakelong | .Ohighlong => false
  | .Osel c ty =>
      !CompCert4Lean.X86.SelectOp.select_swap c &&
      match ty with
      | .Tint | .Tlong => true
      | _ => false
  | _ => true

/-- `t` is not `Xany32`, which C never produces. -/
def xtypeNA : xtype → Bool
  | .Xany32 => false
  | _ => true

/-- No argument or result of `sg` is `Xany32`. -/
def sigNA (sg : signature) : Bool := sg.sig_args.all xtypeNA && xtypeNA sg.sig_res

/-- Negating a condition `SelectOp.select_swap` flags gives one it does not
flag. -/
theorem select_swap_negate (c : condition)
    (h : CompCert4Lean.X86.SelectOp.select_swap c = true) :
    CompCert4Lean.X86.SelectOp.select_swap (negate_condition c) = false := by
  cases c <;> (try rename_i cmp) <;> (try cases cmp) <;>
    first | rfl | (simp [CompCert4Lean.X86.SelectOp.select_swap] at h)

/-- A chunk x86-64 Asmgen can load and store (after Stacking's
simplification). -/
def chunkOK : memory_chunk → Bool
  | .Many32 | .Many64 => false
  | _ => true

def instrOK : instruction → Bool
  | .Iop op _ _ _ => opOK op
  | .Iload chunk _ _ _ _ => chunkOK chunk
  | .Istore chunk _ _ _ _ => chunkOK chunk
  | _ => true

/-- Every instruction of the function is supported. -/
def NoUnsupportedOps (f : function) : Prop :=
  ∀ pc i, PTree.get pc f.fn_code = some i → instrOK i = true

def NoUnsupportedOpsFundef : fundef → Prop
  | .Internal f => NoUnsupportedOps f
  | .External _ => True

/-- Every internal function of the program is supported. -/
def NoUnsupportedOpsProgram (p : program) : Prop :=
  ∀ i fd, (i, Gfun fd) ∈ p.prog_defs → NoUnsupportedOpsFundef fd

end CompCert4Lean.Backend.RTLSupportedOps
