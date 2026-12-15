import CompCert4Lean.Allocator.Complete.D1Parmove
import CompCert4Lean.Allocator.Complete.D1Op
import CompCert4Lean.Allocator.Complete.D1Lsc
import CompCert4Lean.Allocator.Complete.D1Call
import CompCert4Lean.Allocator.Complete.D1Simple
import CompCert4Lean.Allocator.Complete.D1Moves
import CompCert4Lean.Allocator.Complete.D1Builtin

set_option autoImplicit false

/-!
# D1 for every kind but moves and builtins

`d1_all_of` assembles `D1For fun _ => True` from the proved kinds and the two still open.
-/

namespace CompCert4Lean.Allocator.Complete.D1All

open CompCert4Lean.Allocator.Complete D1Kinds

theorem d1_all_of (hmove : D1For IsMove) (hbuiltin : D1For IsBuiltin) : D1For fun _ => True :=
  d1_of_kinds hmove D1Parmove.d1_parmove D1Op.d1_op D1Lsc.d1_load D1Lsc.d1_store D1Call.d1_call
    D1Call.d1_tailcall hbuiltin D1Lsc.d1_cond D1Simple.d1_other

end CompCert4Lean.Allocator.Complete.D1All

namespace CompCert4Lean.Allocator.Complete.D1Kinds

/-- D1 for every instruction kind: the `hall` premise of the completeness theorems. -/
theorem d1_all : D1For fun _ => True :=
  D1All.d1_all_of D1Moves.d1_move D1Builtin.d1_builtin

end CompCert4Lean.Allocator.Complete.D1Kinds
