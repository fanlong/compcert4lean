import CompCert4Lean.Common.Values
import CompCert4Lean.Cfrontend.Ctypes
import LeanCFrontend.Ast.Types
import LeanCFrontend.Target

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

open LeanCFrontend.Ast (FloatBits)

/-- The format of a floating type's values on the frontend's target,
`x86_64-linux-ldbl64`: binary64 for `long double` too. -/
def floatFormatOf (fk : LeanCFrontend.FloatKind) : LeanCFrontend.FloatFormat :=
  LeanCFrontend.Target.x86_64_linux_ldbl64.floatFormat fk

/-- The CompCert size of a bit pattern's format. The x87 and binary128
formats are those of `long double` on other targets, never on
`x86_64-linux-ldbl64`: none. -/
def floatSizeOf : FloatBits → Option Cfrontend.Ctypes.floatsize
  | .binary32 _ => some .F32
  | .binary64 _ => some .F64
  | .x87Extended _ | .binary128 _ => none

/-- Why CompCert cannot represent a bit pattern: an x87 extended or a
binary128 `long double` value (lean-c-frontend #134 computes x87 values on
`x86_64-linux`). CompCert has only binary32 and binary64, and its `long
double` under `-flongdouble` is `double`, as on `x86_64-linux-ldbl64`. -/
def unrepresentable? : FloatBits → Option String
  | .x87Extended _ => some "an x87 extended-precision 'long double' value, which CompCert cannot represent \
      (its 'long double' is 'double', with -flongdouble)"
  | .binary128 _ => some "a binary128 'long double' value, which CompCert cannot represent \
      (its 'long double' is 'double', with -flongdouble)"
  | _ => none

/-- A floating constant as a CompCert value (as `floatSizeOf`). -/
def floatVal : FloatBits → Option Common.Values.val
  | .binary32 b => some (.Vsingle ⟨b⟩)
  | .binary64 b => some (.Vfloat ⟨b⟩)
  | .x87Extended _ | .binary128 _ => none

/-- A floating datum as a CompCert initialisation datum (as `floatSizeOf`). -/
def floatInitData : FloatBits → Option Common.AST.init_data
  | .binary32 b => some (.Init_float32 ⟨b⟩)
  | .binary64 b => some (.Init_float64 ⟨b⟩)
  | .x87Extended _ | .binary128 _ => none

end CompCert4Lean.Import
