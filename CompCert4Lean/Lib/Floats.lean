import CompCert4Lean.Lib.FloatsLegacy
import CompCert4Lean.Lib.FloatsBridgeConv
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

The theorems keep the statements of CompCert's `lib/Floats.v`.  Until they
are proved from lean-hardware-float's theory, they are transferred from the
translated model in `Lib/FloatsLegacy.lean` through the bridge theorems of
`Lib/FloatsBridge*.lean`.
-/

namespace CompCert4Lean.Lib.Floats

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754
open CompCert4Lean.Lib

private abbrev RCmp := CompCert4Lean.Foundation.Numbers.Rocq.Coq.comparison
private abbrev Z := CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z
private abbrev Sumbool := CompCert4Lean.Foundation.Logic.Support.Sumbool

private abbrev z24 : Z := ZArith.BinInt.Z.of_nat 24
private abbrev z53 : Z := ZArith.BinInt.Z.of_nat 53
private abbrev z128 : Z := ZArith.BinInt.Z.of_nat 128
private abbrev z1024 : Z := ZArith.BinInt.Z.of_nat 1024

private instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 z24 := by
  change (0 : _root_.Int) < 24
  decide

private instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 z53 := by
  change (0 : _root_.Int) < 53
  decide

private instance : CompCert4Lean.Flocq.IEEE754.BinarySingleNaN.Prec_lt_emax z24 z128 :=
  ⟨by change (24 : _root_.Int) < 128; decide⟩

private instance : CompCert4Lean.Flocq.IEEE754.BinarySingleNaN.Prec_lt_emax z53 z1024 :=
  ⟨by change (53 : _root_.Int) < 1024; decide⟩

private def isNaN64 (x : float) : Bool :=
  x.bits.toNat / (2 ^ 52) % (2 ^ 11) == (2 ^ 11 - 1) && x.bits.toNat % (2 ^ 52) != 0

private def isNaN32 (x : float32) : Bool :=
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
def comparison_of_cmp : X86Float.Spec.Cmp → Option RCmp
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

def neg (x : float) : float := ⟨X86Float.F64.neg x.bits⟩
def abs (x : float) : float := ⟨X86Float.F64.abs x.bits⟩
def sqrt (x : float) : float := ⟨X86Float.F64.sqrt x.bits⟩
def add (x y : float) : float := ⟨X86Float.F64.add x.bits y.bits⟩
def sub (x y : float) : float := ⟨X86Float.F64.sub x.bits y.bits⟩
def mul (x y : float) : float := ⟨X86Float.F64.mul x.bits y.bits⟩
def div (x y : float) : float := ⟨X86Float.F64.div x.bits y.bits⟩

def compare (f1 f2 : float) : Option RCmp :=
  comparison_of_cmp (X86Float.F64.cmp f1.bits f2.bits)

def cmp (c : Integers.comparison) (f1 f2 : float) : Bool :=
  cmp_of_comparison c (compare f1 f2)

def ordered (f1 f2 : float) : Bool :=
  ordered_of_comparison (compare f1 f2)

/-- `cvtss2sd`. -/
def of_single (f : float32) : float := ⟨X86Float.F32.toF64 f.bits⟩

/-- `cvtsd2ss`. -/
def to_single (f : float) : float32 := ⟨X86Float.F64.toF32 f.bits⟩

def to_int (f : float) : Option Integers.Int.int :=
  (X86Float.F64.toInt32? f.bits).map fun i => Integers.Int.repr (zOfInt i.toInt)

def to_intu (f : float) : Option Integers.Int.int :=
  (X86Float.F64.toUInt32? f.bits).map fun i => Integers.Int.repr (zOfInt i.toNat)

def to_long (f : float) : Option Integers.Int64.int :=
  (X86Float.F64.toInt64? f.bits).map fun i => Integers.Int64.repr (zOfInt i.toInt)

def to_longu (f : float) : Option Integers.Int64.int :=
  (X86Float.F64.toUInt64? f.bits).map fun i => Integers.Int64.repr (zOfInt i.toNat)

def of_int (n : Integers.Int.int)
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : float :=
  ⟨X86Float.F64.ofInt32 (BitVec.ofFin (Integers.Int.toFin n))⟩

def of_intu (n : Integers.Int.int)
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : float :=
  ⟨X86Float.F64.ofUInt32 (BitVec.ofFin (Integers.Int.toFin n))⟩

def of_long (n : Integers.Int64.int)
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : float :=
  ⟨X86Float.F64.ofInt64 (BitVec.ofFin (Integers.Int64.toFin n))⟩

def of_longu (n : Integers.Int64.int)
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : float :=
  ⟨X86Float.F64.ofUInt64 (BitVec.ofFin (Integers.Int64.toFin n))⟩

def to_bits (f : float) : Integers.Int64.int :=
  Integers.Int64.ofFin f.bits.toFin

def of_bits (b : Integers.Int64.int) : float :=
  ⟨BitVec.ofFin (Integers.Int64.toFin b)⟩

def exact_inverse (f : float)
    [certificate : IEEE754_extra.Bexact_inverse_certificate z53 z1024] : Option float :=
  Legacy.Float.exact_inverse f

def mul_commutStatement : Prop :=
  ∀ x y : float, isNaN64 x = false ∨ isNaN64 y = false → mul x y = mul y x

def mul2_addStatement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ f : float,
    add f f = mul f (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))

def div_mul_inverseStatement
    [certificate : IEEE754_extra.Bexact_inverse_certificate z53 z1024] : Prop :=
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

def of_intu_of_int_1Statement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ x : Integers.Int.int,
    Integers.Int.ltu x ox8000_0000 = true → of_intu x = of_int x

def of_intu_of_int_2Statement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ x : Integers.Int.int, Integers.Int.ltu x ox8000_0000 = false →
    of_intu x =
      add (of_int (Integers.Int.sub x ox8000_0000)) (of_intu ox8000_0000)

def to_intu_to_int_1Statement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ (x : float) (n : Integers.Int.int),
    cmp .Clt x (of_intu ox8000_0000) = true →
    to_intu x = some n → to_int x = some n

def to_intu_to_int_2Statement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ (x : float) (n : Integers.Int.int),
    cmp .Clt x (of_intu ox8000_0000) = false →
    to_intu x = some n →
    to_int (sub x (of_intu ox8000_0000)) = some (Integers.Int.sub n ox8000_0000)

def to_intu_to_longStatement : Prop :=
  ∀ (f : float) (n : Integers.Int.int),
    to_intu f = some n →
    to_long f = some (Integers.Int64.repr (Integers.Int.unsigned n))

def of_intu_of_longStatement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ n : Integers.Int.int,
    of_intu n = of_long (Integers.Int64.repr (Integers.Int.unsigned n))

end Float

namespace Float32

def zero : float32 := ⟨0#32⟩

def eq_dec (f1 f2 : float32) : Sumbool (f1 = f2) (f1 ≠ f2) := by
  by_cases h : f1 = f2
  · exact .left h
  · exact .right h

def neg (x : float32) : float32 := ⟨X86Float.F32.neg x.bits⟩
def abs (x : float32) : float32 := ⟨X86Float.F32.abs x.bits⟩
def sqrt (x : float32) : float32 := ⟨X86Float.F32.sqrt x.bits⟩
def add (x y : float32) : float32 := ⟨X86Float.F32.add x.bits y.bits⟩
def sub (x y : float32) : float32 := ⟨X86Float.F32.sub x.bits y.bits⟩
def mul (x y : float32) : float32 := ⟨X86Float.F32.mul x.bits y.bits⟩
def div (x y : float32) : float32 := ⟨X86Float.F32.div x.bits y.bits⟩

def compare (f1 f2 : float32) : Option RCmp :=
  comparison_of_cmp (X86Float.F32.cmp f1.bits f2.bits)

def cmp (c : Integers.comparison) (f1 f2 : float32) : Bool :=
  cmp_of_comparison c (compare f1 f2)

def ordered (f1 f2 : float32) : Bool :=
  ordered_of_comparison (compare f1 f2)

def of_double : float → float32 :=
  Float.to_single

def to_double : float32 → float :=
  Float.of_single

def to_int (f : float32) : Option Integers.Int.int :=
  (X86Float.F32.toInt32? f.bits).map fun i => Integers.Int.repr (zOfInt i.toInt)

def to_intu (f : float32) : Option Integers.Int.int :=
  (X86Float.F32.toUInt32? f.bits).map fun i => Integers.Int.repr (zOfInt i.toNat)

def to_long (f : float32) : Option Integers.Int64.int :=
  (X86Float.F32.toInt64? f.bits).map fun i => Integers.Int64.repr (zOfInt i.toInt)

def to_longu (f : float32) : Option Integers.Int64.int :=
  (X86Float.F32.toUInt64? f.bits).map fun i => Integers.Int64.repr (zOfInt i.toNat)

def of_int (n : Integers.Int.int)
    [certificate : Binary.BinaryNormalizeCertificate z24 z128] : float32 :=
  ⟨X86Float.F32.ofInt32 (BitVec.ofFin (Integers.Int.toFin n))⟩

def of_intu (n : Integers.Int.int)
    [certificate : Binary.BinaryNormalizeCertificate z24 z128] : float32 :=
  ⟨X86Float.F32.ofUInt32 (BitVec.ofFin (Integers.Int.toFin n))⟩

def of_long (n : Integers.Int64.int)
    [certificate : Binary.BinaryNormalizeCertificate z24 z128] : float32 :=
  ⟨X86Float.F32.ofInt64 (BitVec.ofFin (Integers.Int64.toFin n))⟩

def of_longu (n : Integers.Int64.int)
    [certificate : Binary.BinaryNormalizeCertificate z24 z128] : float32 :=
  ⟨X86Float.F32.ofUInt64 (BitVec.ofFin (Integers.Int64.toFin n))⟩

def to_bits (f : float32) : Integers.Int.int :=
  Integers.Int.ofFin f.bits.toFin

def of_bits (b : Integers.Int.int) : float32 :=
  ⟨BitVec.ofFin (Integers.Int.toFin b)⟩

def exact_inverse (f : float32)
    [certificate : IEEE754_extra.Bexact_inverse_certificate z24 z128] : Option float32 :=
  Legacy.Float32.exact_inverse f

def mul_commutStatement : Prop :=
  ∀ x y : float32, isNaN32 x = false ∨ isNaN32 y = false → mul x y = mul y x

def mul2_addStatement
    [certificate : Binary.BinaryNormalizeCertificate z24 z128] : Prop :=
  ∀ f : float32,
    add f f = mul f (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))

def div_mul_inverseStatement
    [certificate : IEEE754_extra.Bexact_inverse_certificate z24 z128] : Prop :=
  ∀ x y z : float32, exact_inverse y = some z → div x y = mul x z

def cmp_swapStatement : Prop :=
  ∀ (c : Integers.comparison) (x y : float32),
    cmp (Integers.swap_comparison c) x y = cmp c y x

def cmp_ne_eqStatement : Prop :=
  ∀ f1 f2 : float32, cmp .Cne f1 f2 = !(cmp .Ceq f1 f2)

def of_to_bitsStatement : Prop :=
  ∀ f : float32, of_bits (to_bits f) = f

def of_intu_doubleStatement
    [binary32_certificate : Binary.BinaryNormalizeCertificate z24 z128]
    [binary64_certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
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

theorem cmp_of_comparison_swap : cmp_of_comparison_swapStatement := by
  intro c x
  cases c <;> cases x with
  | none => rfl
  | some v => cases v <;> simp [Integers.swap_comparison, cmp_of_comparison,
      CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Datatypes.CompOpp]

theorem cmp_of_comparison_ne_eq : cmp_of_comparison_ne_eqStatement := by
  intro x
  cases x with
  | none => rfl
  | some v => cases v <;> simp [cmp_of_comparison]

end CompCert4Lean.Lib.Floats

/-! ## Transfer from the translated model

Each operation equals its `Legacy` counterpart (by the bridge theorems), and
each theorem follows from the `Legacy` theorem of the same name. -/

namespace CompCert4Lean.Lib.Floats

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754
open CompCert4Lean.Lib

theorem Int_ofFin_toFin (n : Integers.Int.int) :
    Integers.Int.ofFin (Integers.Int.toFin n) = n := by
  have hx : 0 ≤ intOfZ n.intval := by
    have h := n.intrange.1
    change (-1 : _root_.Int) < intOfZ n.intval at h
    omega
  have hid : ZArith.BinInt.Z.of_nat (ZArith.BinInt.Z.to_nat n.intval) = n.intval :=
    ZArith.Znat.Z2Nat.id n.intval hx
  change Integers.WordCore.repr _ (ZArith.BinInt.Z.of_nat (ZArith.BinInt.Z.to_nat n.intval)) = n
  rw [hid]
  exact Integers.Int.repr_unsigned_proof n

theorem Int64_ofFin_toFin (n : Integers.Int64.int) :
    Integers.Int64.ofFin (Integers.Int64.toFin n) = n := by
  have hx : 0 ≤ intOfZ n.intval := by
    have h := n.intrange.1
    change (-1 : _root_.Int) < intOfZ n.intval at h
    omega
  have hid : ZArith.BinInt.Z.of_nat (ZArith.BinInt.Z.to_nat n.intval) = n.intval :=
    ZArith.Znat.Z2Nat.id n.intval hx
  change Integers.WordCore.repr _ (ZArith.BinInt.Z.of_nat (ZArith.BinInt.Z.to_nat n.intval)) = n
  rw [hid]
  exact Integers.Int64.repr_unsigned_proof n

theorem comparison_of_cmp_eq (c : X86Float.Spec.Cmp) :
    comparison_of_cmp c = Legacy.Bridge.toR c := by
  cases c <;> rfl

/-- `Int32.ofInt` is the identity on the values of `toInt?` in the `int` range. -/
private theorem map_int32 {f : X86Float.Format} (a : X86Float.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt).map (fun i => g i.toInt) =
      (IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact congrArg g (Int32.toInt_ofInt_of_le (by omega) (by omega))

private theorem map_int64 {f : X86Float.Format} (a : X86Float.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt).map (fun i => g i.toInt) =
      (IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact congrArg g (Int64.toInt_ofInt_of_le (by omega) (by omega))

private theorem map_uint32 {f : X86Float.Format} (a : X86Float.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)).map
        (fun i => g (i.toNat : _root_.Int)) =
      (IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    congr 1
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    omega

private theorem map_uint64 {f : X86Float.Format} (a : X86Float.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)).map
        (fun i => g (i.toNat : _root_.Int)) =
      (IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    congr 1
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
    omega

namespace Float

open Legacy.Bridge

theorem neg_eq_legacy (x : float) : neg x = Legacy.Float.neg x := float.ext (F64.neg_bits x).symm
theorem abs_eq_legacy (x : float) : abs x = Legacy.Float.abs x := float.ext (F64.abs_bits x).symm
theorem sqrt_eq_legacy (x : float) : sqrt x = Legacy.Float.sqrt x := float.ext (F64.sqrt_bits x).symm
theorem add_eq_legacy (x y : float) : add x y = Legacy.Float.add x y :=
  float.ext (F64.add_bits x y).symm
theorem sub_eq_legacy (x y : float) : sub x y = Legacy.Float.sub x y :=
  float.ext (F64.sub_bits x y).symm
theorem mul_eq_legacy (x y : float) : mul x y = Legacy.Float.mul x y :=
  float.ext (F64.mul_bits x y).symm
theorem div_eq_legacy (x y : float) : div x y = Legacy.Float.div x y :=
  float.ext (F64.div_bits x y).symm

theorem compare_eq_legacy (x y : float) : compare x y = Legacy.Float.compare x y := by
  rw [F64.compare_eq]; exact comparison_of_cmp_eq _

theorem cmp_eq_legacy (c : Integers.comparison) (x y : float) :
    cmp c x y = Legacy.Float.cmp c x y := by
  unfold cmp Legacy.Float.cmp; rw [compare_eq_legacy]; rfl

theorem ordered_eq_legacy (x y : float) : ordered x y = Legacy.Float.ordered x y := by
  unfold ordered Legacy.Float.ordered; rw [compare_eq_legacy]; rfl

theorem of_single_eq_legacy (f : float32) : of_single f = Legacy.Float.of_single f :=
  float.ext (F64.of_single_bits f).symm

theorem to_single_eq_legacy (f : float) : to_single f = Legacy.Float.to_single f :=
  float32.ext (F64.to_single_bits f).symm

theorem to_int_eq_legacy (f : float) : to_int f = Legacy.Float.to_int f := by
  rw [F64.to_int_eq]; unfold to_int X86Float.F64.toInt32?
  exact map_int32 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_intu_eq_legacy (f : float) : to_intu f = Legacy.Float.to_intu f := by
  rw [F64.to_intu_eq]; unfold to_intu X86Float.F64.toUInt32?
  exact map_uint32 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_long_eq_legacy (f : float) : to_long f = Legacy.Float.to_long f := by
  rw [F64.to_long_eq]; unfold to_long X86Float.F64.toInt64?
  exact map_int64 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem to_longu_eq_legacy (f : float) : to_longu f = Legacy.Float.to_longu f := by
  rw [F64.to_longu_eq]; unfold to_longu X86Float.F64.toUInt64?
  exact map_uint64 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

section
variable [certificate : Binary.BinaryNormalizeCertificate z53 z1024]

theorem of_int_eq_legacy (n : Integers.Int.int) : of_int n = Legacy.Float.of_int n := by
  apply float.ext
  have h := F64.of_int_bits (BitVec.ofFin (Integers.Int.toFin n))
  rw [BitVec.toFin_ofFin, Int_ofFin_toFin] at h
  exact h.symm

theorem of_intu_eq_legacy (n : Integers.Int.int) : of_intu n = Legacy.Float.of_intu n := by
  apply float.ext
  have h := F64.of_intu_bits (BitVec.ofFin (Integers.Int.toFin n))
  rw [BitVec.toFin_ofFin, Int_ofFin_toFin] at h
  exact h.symm

theorem of_long_eq_legacy (n : Integers.Int64.int) : of_long n = Legacy.Float.of_long n := by
  apply float.ext
  have h := F64.of_long_bits (BitVec.ofFin (Integers.Int64.toFin n))
  rw [BitVec.toFin_ofFin, Int64_ofFin_toFin] at h
  exact h.symm

theorem of_longu_eq_legacy (n : Integers.Int64.int) : of_longu n = Legacy.Float.of_longu n := by
  apply float.ext
  have h := F64.of_longu_bits (BitVec.ofFin (Integers.Int64.toFin n))
  rw [BitVec.toFin_ofFin, Int64_ofFin_toFin] at h
  exact h.symm

end

theorem mul_commut : mul_commutStatement := by
  intro x y h
  rw [mul_eq_legacy, mul_eq_legacy]
  exact Legacy.Float.mul_commut x y h

theorem mul2_add [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    mul2_addStatement := by
  intro f
  rw [add_eq_legacy, mul_eq_legacy, of_int_eq_legacy]
  exact Legacy.Float.mul2_add f

theorem div_mul_inverse [certificate : IEEE754_extra.Bexact_inverse_certificate z53 z1024] :
    div_mul_inverseStatement := by
  intro x y z h
  rw [div_eq_legacy, mul_eq_legacy]
  exact Legacy.Float.div_mul_inverse x y z h

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  rw [cmp_eq_legacy, cmp_eq_legacy]
  exact Legacy.Float.cmp_swap c x y

theorem cmp_ne_eq : cmp_ne_eqStatement := by
  intro x y
  rw [cmp_eq_legacy, cmp_eq_legacy]
  exact Legacy.Float.cmp_ne_eq x y

theorem of_to_bits : of_to_bitsStatement :=
  Legacy.Float.of_to_bits

theorem ox8000_0000_eq_legacy : ox8000_0000 = Legacy.Float.ox8000_0000 := rfl

theorem of_intu_of_int_1 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_of_int_1Statement := by
  intro x h
  rw [of_intu_eq_legacy, of_int_eq_legacy]
  exact Legacy.Float.of_intu_of_int_1 x h

theorem of_intu_of_int_2 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_of_int_2Statement := by
  intro x h
  rw [of_intu_eq_legacy, add_eq_legacy, of_int_eq_legacy, of_intu_eq_legacy]
  exact Legacy.Float.of_intu_of_int_2 x h

theorem to_intu_to_int_1 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    to_intu_to_int_1Statement := by
  intro x n h1 h2
  rw [cmp_eq_legacy, of_intu_eq_legacy] at h1
  rw [to_intu_eq_legacy] at h2
  rw [to_int_eq_legacy]
  exact Legacy.Float.to_intu_to_int_1 x n h1 h2

theorem to_intu_to_int_2 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    to_intu_to_int_2Statement := by
  intro x n h1 h2
  rw [cmp_eq_legacy, of_intu_eq_legacy] at h1
  rw [to_intu_eq_legacy] at h2
  rw [to_int_eq_legacy, sub_eq_legacy, of_intu_eq_legacy]
  exact Legacy.Float.to_intu_to_int_2 x n h1 h2

theorem to_intu_to_long : to_intu_to_longStatement := by
  intro f n h
  rw [to_intu_eq_legacy] at h
  rw [to_long_eq_legacy]
  exact Legacy.Float.to_intu_to_long f n h

theorem of_intu_of_long [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_of_longStatement := by
  intro n
  rw [of_intu_eq_legacy, of_long_eq_legacy]
  exact Legacy.Float.of_intu_of_long n

end Float

namespace Float32

open Legacy.Bridge

theorem neg_eq_legacy (x : float32) : neg x = Legacy.Float32.neg x := float32.ext (F32.neg_bits x).symm
theorem abs_eq_legacy (x : float32) : abs x = Legacy.Float32.abs x := float32.ext (F32.abs_bits x).symm
theorem sqrt_eq_legacy (x : float32) : sqrt x = Legacy.Float32.sqrt x :=
  float32.ext (F32.sqrt_bits x).symm
theorem add_eq_legacy (x y : float32) : add x y = Legacy.Float32.add x y :=
  float32.ext (F32.add_bits x y).symm
theorem sub_eq_legacy (x y : float32) : sub x y = Legacy.Float32.sub x y :=
  float32.ext (F32.sub_bits x y).symm
theorem mul_eq_legacy (x y : float32) : mul x y = Legacy.Float32.mul x y :=
  float32.ext (F32.mul_bits x y).symm
theorem div_eq_legacy (x y : float32) : div x y = Legacy.Float32.div x y :=
  float32.ext (F32.div_bits x y).symm

theorem compare_eq_legacy (x y : float32) : compare x y = Legacy.Float32.compare x y := by
  rw [F32.compare_eq]; exact comparison_of_cmp_eq _

theorem cmp_eq_legacy (c : Integers.comparison) (x y : float32) :
    cmp c x y = Legacy.Float32.cmp c x y := by
  unfold cmp Legacy.Float32.cmp; rw [compare_eq_legacy]; rfl

theorem ordered_eq_legacy (x y : float32) : ordered x y = Legacy.Float32.ordered x y := by
  unfold ordered Legacy.Float32.ordered; rw [compare_eq_legacy]; rfl

theorem of_double_eq_legacy (f : float) : of_double f = Legacy.Float32.of_double f :=
  Float.to_single_eq_legacy f

theorem to_double_eq_legacy (f : float32) : to_double f = Legacy.Float32.to_double f :=
  Float.of_single_eq_legacy f

theorem to_int_eq_legacy (f : float32) : to_int f = Legacy.Float32.to_int f := by
  rw [F32.to_int_eq]; unfold to_int X86Float.F32.toInt32?
  exact map_int32 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_intu_eq_legacy (f : float32) : to_intu f = Legacy.Float32.to_intu f := by
  rw [F32.to_intu_eq]; unfold to_intu X86Float.F32.toUInt32?
  exact map_uint32 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_long_eq_legacy (f : float32) : to_long f = Legacy.Float32.to_long f := by
  rw [F32.to_long_eq]; unfold to_long X86Float.F32.toInt64?
  exact map_int64 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem to_longu_eq_legacy (f : float32) : to_longu f = Legacy.Float32.to_longu f := by
  rw [F32.to_longu_eq]; unfold to_longu X86Float.F32.toUInt64?
  exact map_uint64 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

section
variable [certificate : Binary.BinaryNormalizeCertificate z24 z128]

theorem of_int_eq_legacy (n : Integers.Int.int) : of_int n = Legacy.Float32.of_int n := by
  apply float32.ext
  have h := F32.of_int_bits (BitVec.ofFin (Integers.Int.toFin n))
  rw [BitVec.toFin_ofFin, Int_ofFin_toFin] at h
  exact h.symm

theorem of_intu_eq_legacy (n : Integers.Int.int) : of_intu n = Legacy.Float32.of_intu n := by
  apply float32.ext
  have h := F32.of_intu_bits (BitVec.ofFin (Integers.Int.toFin n))
  rw [BitVec.toFin_ofFin, Int_ofFin_toFin] at h
  exact h.symm

theorem of_long_eq_legacy (n : Integers.Int64.int) : of_long n = Legacy.Float32.of_long n := by
  apply float32.ext
  have h := F32.of_long_bits (BitVec.ofFin (Integers.Int64.toFin n))
  rw [BitVec.toFin_ofFin, Int64_ofFin_toFin] at h
  exact h.symm

theorem of_longu_eq_legacy (n : Integers.Int64.int) : of_longu n = Legacy.Float32.of_longu n := by
  apply float32.ext
  have h := F32.of_longu_bits (BitVec.ofFin (Integers.Int64.toFin n))
  rw [BitVec.toFin_ofFin, Int64_ofFin_toFin] at h
  exact h.symm

end

theorem mul_commut : mul_commutStatement := by
  intro x y h
  rw [mul_eq_legacy, mul_eq_legacy]
  exact Legacy.Float32.mul_commut x y h

theorem mul2_add [certificate : Binary.BinaryNormalizeCertificate z24 z128] :
    mul2_addStatement := by
  intro f
  rw [add_eq_legacy, mul_eq_legacy, of_int_eq_legacy]
  exact Legacy.Float32.mul2_add f

theorem div_mul_inverse [certificate : IEEE754_extra.Bexact_inverse_certificate z24 z128] :
    div_mul_inverseStatement := by
  intro x y z h
  rw [div_eq_legacy, mul_eq_legacy]
  exact Legacy.Float32.div_mul_inverse x y z h

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  rw [cmp_eq_legacy, cmp_eq_legacy]
  exact Legacy.Float32.cmp_swap c x y

theorem cmp_ne_eq : cmp_ne_eqStatement := by
  intro x y
  rw [cmp_eq_legacy, cmp_eq_legacy]
  exact Legacy.Float32.cmp_ne_eq x y

theorem of_to_bits : of_to_bitsStatement :=
  Legacy.Float32.of_to_bits

theorem of_intu_double
    [binary32_certificate : Binary.BinaryNormalizeCertificate z24 z128]
    [binary64_certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_doubleStatement := by
  intro n
  rw [of_intu_eq_legacy, of_double_eq_legacy, Float.of_intu_eq_legacy]
  exact Legacy.Float32.of_intu_double n

theorem to_intu_double : to_intu_doubleStatement := by
  intro f n h
  rw [to_intu_eq_legacy] at h
  rw [to_double_eq_legacy, Float.to_intu_eq_legacy]
  exact Legacy.Float32.to_intu_double f n h

theorem to_long_double : to_long_doubleStatement := by
  intro f n h
  rw [to_long_eq_legacy] at h
  rw [to_double_eq_legacy, Float.to_long_eq_legacy]
  exact Legacy.Float32.to_long_double f n h

theorem to_longu_double : to_longu_doubleStatement := by
  intro f n h
  rw [to_longu_eq_legacy] at h
  rw [to_double_eq_legacy, Float.to_longu_eq_legacy]
  exact Legacy.Float32.to_longu_double f n h

end Float32

end CompCert4Lean.Lib.Floats
