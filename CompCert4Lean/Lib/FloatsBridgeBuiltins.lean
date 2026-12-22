/-
SPDX-License-Identifier: MIT

`__builtin_fmin` / `__builtin_fmax` (`X86/Builtins1.lean`) are lean-hardware-float's
`minsd` / `maxsd`.  Not imported by the compiler library; `tests/floats/Main.lean`
imports it.
-/
import CompCert4Lean.Lib.Floats
import CompCert4Lean.X86.Builtins1
import X86Float

namespace CompCert4Lean.Lib.Floats.Bridge
open CompCert4Lean.Lib.Floats
open CompCert4Lean.X86.Builtins1 CompCert4Lean.Common.Values

/-- `__builtin_fmin` is `minsd` (the second operand on equal or unordered operands). -/
theorem F64.builtin_fmin (x y : float) :
    (platform_builtin_sem .BI_fmin).bs_sem [val.Vfloat x, val.Vfloat y] =
      some (val.Vfloat ⟨(X86Float.F64.min (.ofBits x.bits) (.ofBits y.bits)).toBits⟩) := by
  show some (val.Vfloat (match comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits) with
    | some .Lt => x
    | some .Eq | some .Gt | none => y)) = _
  show _ = some (val.Vfloat ⟨if IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits == .lt then x.bits else y.bits⟩)
  cases IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits <;> rfl

/-- `__builtin_fmax` is `maxsd` (the second operand on equal or unordered operands). -/
theorem F64.builtin_fmax (x y : float) :
    (platform_builtin_sem .BI_fmax).bs_sem [val.Vfloat x, val.Vfloat y] =
      some (val.Vfloat ⟨(X86Float.F64.max (.ofBits x.bits) (.ofBits y.bits)).toBits⟩) := by
  show some (val.Vfloat (match comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits) with
    | some .Gt => x
    | some .Eq | some .Lt | none => y)) = _
  show _ = some (val.Vfloat ⟨if IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits == .gt then x.bits else y.bits⟩)
  cases IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits <;> rfl

end CompCert4Lean.Lib.Floats.Bridge
