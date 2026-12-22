import Lean.Elab.Tactic
import CompCert4Lean.Lib.Integers
import CompCert4Lean.X86_64.Archi
import X86Float

/-!
# CompCert floating-point facade

The carriers `float` and `float32` are raw binary64 / binary32 words.  Every
executable operation is lean-hardware-float's x86-64 SSE operation on the
raw bits (`X86Float.F64` / `X86Float.F32`, round to nearest even, flags
discarded); the library runs them through its proved fast implementations.

The x86-64 NaN rules that CompCert's `Archi` selects (the first NaN operand,
quieted; the default NaN `0xFFF8000000000000` / `0xFFC00000`; single to
double conversion quiets and shifts the payload) are the library's
`x86Policy`, so no NaN layer is needed here.

The theorems keep the statements of CompCert's `lib/Floats.v`: each is a
`…Statement` proposition here, proved in `Lib/FloatsTheory.lean` (MIT) from
lean-hardware-float's theory.
-/

namespace CompCert4Lean.Lib.Floats.HW
open IEEEFloat X86Float

variable {f : Format}

/-- The reciprocal encoding of a normal power of two whose reciprocal is normal. -/
def recipPow2? (a : Bits f) : Option (Bits f) :=
  if a.frac = 0 ∧ 1 ≤ a.bexp ∧ a.bexp < 2 * f.bias then
    some (Bits.ofFields a.sign (2 * f.bias - a.bexp) 0)
  else none

end CompCert4Lean.Lib.Floats.HW

namespace CompCert4Lean.Lib.Floats

@[ext] structure float where
  bits : BitVec 64
deriving DecidableEq

@[ext] structure float32 where
  bits : BitVec 32
deriving DecidableEq


open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib

private abbrev RCmp := CompCert4Lean.Foundation.Numbers.Rocq.Coq.comparison
private abbrev Z := CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z
private abbrev Sumbool := CompCert4Lean.Foundation.Logic.Support.Sumbool

def isNaN64 (x : float) : Bool :=
  x.bits.toNat / (2 ^ 52) % (2 ^ 11) == (2 ^ 11 - 1) && x.bits.toNat % (2 ^ 52) != 0

def isNaN32 (x : float32) : Bool :=
  x.bits.toNat / (2 ^ 23) % (2 ^ 8) == (2 ^ 8 - 1) && x.bits.toNat % (2 ^ 23) != 0

def cmp_of_comparison (c : Integers.comparison) (x : Option RCmp) : Bool :=
  match c with
  | .Ceq => match x with | some .Eq => true | _ => false
  | .Cne => match x with | some .Eq => false | _ => true
  | .Clt => match x with | some .Lt => true | _ => false
  | .Cle => match x with | some .Lt | some .Eq => true | _ => false
  | .Cgt => match x with | some .Gt => true | _ => false
  | .Cge => match x with | some .Gt | some .Eq => true | _ => false

def ordered_of_comparison (x : Option RCmp) : Bool :=
  x.isSome

def cmp_of_comparison_swapStatement : Prop :=
  ∀ (c : Integers.comparison) (x : Option RCmp),
    cmp_of_comparison (Integers.swap_comparison c) x =
      cmp_of_comparison c (x.map CompCert4Lean.Foundation.Numbers.Rocq.Coq.CompOpp)

def cmp_of_comparison_ne_eqStatement : Prop :=
  ∀ x : Option RCmp,
    cmp_of_comparison .Cne x = !(cmp_of_comparison .Ceq x)

/-- lean-hardware-float's four-way comparison result as CompCert's optional
`comparison` (`none` when the operands are unordered). -/
def comparison_of_cmp : IEEEFloat.Spec.Cmp → Option RCmp
  | .lt => some .Lt
  | .eq => some .Eq
  | .gt => some .Gt
  | .unordered => none

namespace Float

def zero : float := ⟨0#64⟩

def eq_dec (f1 f2 : float) : Sumbool (f1 = f2) (f1 ≠ f2) := by
  by_cases h : f1 = f2
  · exact .left h
  · exact .right h

def neg (x : float) : float := ⟨(IEEEFloat.F64.ofBits x.bits).neg.toBits⟩
def abs (x : float) : float := ⟨(IEEEFloat.F64.ofBits x.bits).abs.toBits⟩
def sqrt (x : float) : float := ⟨(X86Float.F64.sqrt (.ofBits x.bits)).toBits⟩
def add (x y : float) : float := ⟨(X86Float.F64.add (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def sub (x y : float) : float := ⟨(X86Float.F64.sub (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def mul (x y : float) : float := ⟨(X86Float.F64.mul (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def div (x y : float) : float := ⟨(X86Float.F64.div (.ofBits x.bits) (.ofBits y.bits)).toBits⟩

def compare (f1 f2 : float) : Option RCmp :=
  comparison_of_cmp (X86Float.F64.cmp (.ofBits f1.bits) (.ofBits f2.bits))

def cmp (c : Integers.comparison) (f1 f2 : float) : Bool :=
  cmp_of_comparison c (compare f1 f2)

def ordered (f1 f2 : float) : Bool :=
  ordered_of_comparison (compare f1 f2)

/-- `cvtss2sd`. -/
def of_single (f : float32) : float := ⟨(X86Float.F32.toF64 (.ofBits f.bits)).toBits⟩

/-- `cvtsd2ss`. -/
def to_single (f : float) : float32 := ⟨(X86Float.F64.toF32 (.ofBits f.bits)).toBits⟩

def to_int (f : float) : Option Integers.Int.int :=
  (X86Float.F64.toInt32? (.ofBits f.bits)).map fun i => Integers.Int.repr (zOfInt i.toInt)

def to_intu (f : float) : Option Integers.Int.int :=
  (X86Float.F64.toUInt32? (.ofBits f.bits)).map fun i => Integers.Int.repr (zOfInt i.toNat)

def to_long (f : float) : Option Integers.Int64.int :=
  (X86Float.F64.toInt64? (.ofBits f.bits)).map fun i => Integers.Int64.repr (zOfInt i.toInt)

def to_longu (f : float) : Option Integers.Int64.int :=
  (X86Float.F64.toUInt64? (.ofBits f.bits)).map fun i => Integers.Int64.repr (zOfInt i.toNat)

def of_int (n : Integers.Int.int) : float :=
  ⟨(X86Float.F64.ofInt32 (Int32.ofBitVec (BitVec.ofFin (Integers.Int.toFin n)))).toBits⟩

def of_intu (n : Integers.Int.int) : float :=
  ⟨(X86Float.F64.ofUInt32 (UInt32.ofBitVec (BitVec.ofFin (Integers.Int.toFin n)))).toBits⟩

def of_long (n : Integers.Int64.int) : float :=
  ⟨(X86Float.F64.ofInt64 (Int64.ofBitVec (BitVec.ofFin (Integers.Int64.toFin n)))).toBits⟩

def of_longu (n : Integers.Int64.int) : float :=
  ⟨(X86Float.F64.ofUInt64 (UInt64.ofBitVec (BitVec.ofFin (Integers.Int64.toFin n)))).toBits⟩

def to_bits (f : float) : Integers.Int64.int :=
  Integers.Int64.ofFin f.bits.toFin

def of_bits (b : Integers.Int64.int) : float :=
  ⟨BitVec.ofFin (Integers.Int64.toFin b)⟩

/-- `some (1/f)` when `f` is a normal power of two whose reciprocal is normal
(then `x / f = x * (1/f)` exactly). -/
def exact_inverse (f : float) : Option float :=
  (HW.recipPow2? (f := X86Float.F64.fmt) f.bits).map float.mk

def mul_commutStatement : Prop :=
  ∀ x y : float, isNaN64 x = false ∨ isNaN64 y = false → mul x y = mul y x

def mul2_addStatement : Prop :=
  ∀ f : float,
    add f f = mul f (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))

def div_mul_inverseStatement : Prop :=
  ∀ x y z : float, exact_inverse y = some z → div x y = mul x z

def cmp_swapStatement : Prop :=
  ∀ (c : Integers.comparison) (x y : float),
    cmp (Integers.swap_comparison c) x y = cmp c y x

def cmp_ne_eqStatement : Prop :=
  ∀ f1 f2 : float, cmp .Cne f1 f2 = !(cmp .Ceq f1 f2)

def of_to_bitsStatement : Prop :=
  ∀ f : float, of_bits (to_bits f) = f

def ox8000_0000 : Integers.Int.int :=
  Integers.Int.repr Integers.Int.half_modulus

def of_intu_of_int_1Statement : Prop :=
  ∀ x : Integers.Int.int,
    Integers.Int.ltu x ox8000_0000 = true → of_intu x = of_int x

def to_intu_to_int_1Statement : Prop :=
  ∀ (x : float) (n : Integers.Int.int),
    cmp .Clt x (of_intu ox8000_0000) = true →
    to_intu x = some n → to_int x = some n

def to_intu_to_longStatement : Prop :=
  ∀ (f : float) (n : Integers.Int.int),
    to_intu f = some n →
    to_long f = some (Integers.Int64.repr (Integers.Int.unsigned n))

def of_intu_of_longStatement : Prop :=
  ∀ n : Integers.Int.int,
    of_intu n = of_long (Integers.Int64.repr (Integers.Int.unsigned n))

end Float

namespace Float32

def zero : float32 := ⟨0#32⟩

def eq_dec (f1 f2 : float32) : Sumbool (f1 = f2) (f1 ≠ f2) := by
  by_cases h : f1 = f2
  · exact .left h
  · exact .right h

def neg (x : float32) : float32 := ⟨(IEEEFloat.F32.ofBits x.bits).neg.toBits⟩
def abs (x : float32) : float32 := ⟨(IEEEFloat.F32.ofBits x.bits).abs.toBits⟩
def sqrt (x : float32) : float32 := ⟨(X86Float.F32.sqrt (.ofBits x.bits)).toBits⟩
def add (x y : float32) : float32 := ⟨(X86Float.F32.add (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def sub (x y : float32) : float32 := ⟨(X86Float.F32.sub (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def mul (x y : float32) : float32 := ⟨(X86Float.F32.mul (.ofBits x.bits) (.ofBits y.bits)).toBits⟩
def div (x y : float32) : float32 := ⟨(X86Float.F32.div (.ofBits x.bits) (.ofBits y.bits)).toBits⟩

def compare (f1 f2 : float32) : Option RCmp :=
  comparison_of_cmp (X86Float.F32.cmp (.ofBits f1.bits) (.ofBits f2.bits))

def cmp (c : Integers.comparison) (f1 f2 : float32) : Bool :=
  cmp_of_comparison c (compare f1 f2)

def ordered (f1 f2 : float32) : Bool :=
  ordered_of_comparison (compare f1 f2)

def of_double : float → float32 :=
  Float.to_single

def to_double : float32 → float :=
  Float.of_single

def to_int (f : float32) : Option Integers.Int.int :=
  (X86Float.F32.toInt32? (.ofBits f.bits)).map fun i => Integers.Int.repr (zOfInt i.toInt)

def to_intu (f : float32) : Option Integers.Int.int :=
  (X86Float.F32.toUInt32? (.ofBits f.bits)).map fun i => Integers.Int.repr (zOfInt i.toNat)

def to_long (f : float32) : Option Integers.Int64.int :=
  (X86Float.F32.toInt64? (.ofBits f.bits)).map fun i => Integers.Int64.repr (zOfInt i.toInt)

def to_longu (f : float32) : Option Integers.Int64.int :=
  (X86Float.F32.toUInt64? (.ofBits f.bits)).map fun i => Integers.Int64.repr (zOfInt i.toNat)

def of_int (n : Integers.Int.int) : float32 :=
  ⟨(X86Float.F32.ofInt32 (Int32.ofBitVec (BitVec.ofFin (Integers.Int.toFin n)))).toBits⟩

def of_intu (n : Integers.Int.int) : float32 :=
  ⟨(X86Float.F32.ofUInt32 (UInt32.ofBitVec (BitVec.ofFin (Integers.Int.toFin n)))).toBits⟩

def of_long (n : Integers.Int64.int) : float32 :=
  ⟨(X86Float.F32.ofInt64 (Int64.ofBitVec (BitVec.ofFin (Integers.Int64.toFin n)))).toBits⟩

def of_longu (n : Integers.Int64.int) : float32 :=
  ⟨(X86Float.F32.ofUInt64 (UInt64.ofBitVec (BitVec.ofFin (Integers.Int64.toFin n)))).toBits⟩

def to_bits (f : float32) : Integers.Int.int :=
  Integers.Int.ofFin f.bits.toFin

def of_bits (b : Integers.Int.int) : float32 :=
  ⟨BitVec.ofFin (Integers.Int.toFin b)⟩

def exact_inverse (f : float32) : Option float32 :=
  (HW.recipPow2? (f := X86Float.F32.fmt) f.bits).map float32.mk

def mul_commutStatement : Prop :=
  ∀ x y : float32, isNaN32 x = false ∨ isNaN32 y = false → mul x y = mul y x

def mul2_addStatement : Prop :=
  ∀ f : float32,
    add f f = mul f (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))

def div_mul_inverseStatement : Prop :=
  ∀ x y z : float32, exact_inverse y = some z → div x y = mul x z

def cmp_swapStatement : Prop :=
  ∀ (c : Integers.comparison) (x y : float32),
    cmp (Integers.swap_comparison c) x y = cmp c y x

def cmp_ne_eqStatement : Prop :=
  ∀ f1 f2 : float32, cmp .Cne f1 f2 = !(cmp .Ceq f1 f2)

def of_to_bitsStatement : Prop :=
  ∀ f : float32, of_bits (to_bits f) = f

def of_intu_doubleStatement : Prop :=
  ∀ n : Integers.Int.int, of_intu n = of_double (Float.of_intu n)

def to_intu_doubleStatement : Prop :=
  ∀ (f : float32) (n : Integers.Int.int),
    to_intu f = some n → Float.to_intu (to_double f) = some n

def to_long_doubleStatement : Prop :=
  ∀ (f : float32) (n : Integers.Int64.int),
    to_long f = some n → Float.to_long (to_double f) = some n

def to_longu_doubleStatement : Prop :=
  ∀ (f : float32) (n : Integers.Int64.int),
    to_longu f = some n → Float.to_longu (to_double f) = some n

end Float32

end CompCert4Lean.Lib.Floats
