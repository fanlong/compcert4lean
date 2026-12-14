import CompCert4Lean.Common.Values
import CompCert4Lean.Cfrontend.Ctypes
import CFrontend.Ast.Types

/-!
# Floating constants from the C frontend

The C frontend gives every floating constant and every floating datum as a
`FloatBits`: an IEEE 754 bit pattern tagged with its format (binary32 for
`float`, binary64 for `double` and for `long double`, whose target,
`x86_64-linux-ldbl64`, makes it binary64).
CompCert's `float32` and `float` are the same bit patterns, so they are
taken as they are. This is the only place that reads the frontend's
representation.
-/

namespace CompCert4Lean.Import

open CFrontend.Ast (FloatBits)

/-- The CompCert size of a bit pattern's format. -/
def floatSizeOf : FloatBits → Cfrontend.Ctypes.floatsize
  | .binary32 _ => .F32
  | .binary64 _ => .F64

/-- A floating constant as a CompCert value. -/
def floatVal : FloatBits → Common.Values.val
  | .binary32 b => .Vsingle ⟨b⟩
  | .binary64 b => .Vfloat ⟨b⟩

/-- A floating datum as a CompCert initialisation datum. -/
def floatInitData : FloatBits → Common.AST.init_data
  | .binary32 b => .Init_float32 ⟨b⟩
  | .binary64 b => .Init_float64 ⟨b⟩

end CompCert4Lean.Import
