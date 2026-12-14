import CompCert4Lean.Lib.Floats

/-!
# Floating-point bit patterns from the C frontend

The C frontend gives every floating constant and every floating data item as
the bit pattern of its format. Today the pattern is a `Nat`
(lean-c-frontend issue #41 will make it a `BitVec`). These two functions are
the only place that reads the frontend's representation; switching to
`BitVec` changes only their argument types.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq

/-- A binary64 constant from its bit pattern. -/
def floatOfBits (bits : Nat) : Lib.Floats.float :=
  Lib.Floats.Float.of_bits (Lib.Integers.Int64.repr (zOfInt (Int.ofNat (bits % 2 ^ 64))))

/-- A binary32 constant from its bit pattern. -/
def singleOfBits (bits : Nat) : Lib.Floats.float32 :=
  Lib.Floats.Float32.of_bits (Lib.Integers.Int.repr (zOfInt (Int.ofNat (bits % 2 ^ 32))))

end CompCert4Lean.Import
