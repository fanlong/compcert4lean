import CompCert4Lean.Flocq.IEEE754.Binary
import CompCert4Lean.Lib.IEEE754_extra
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

The theorems keep the statements of CompCert's `lib/Floats.v` and are proved
from lean-hardware-float's theory (its class tables, scaling, conversion and
truncation lemmas).
-/


/-! ## Facts about lean-hardware-float

Items marked "Local copy of kim-em/lean-hardware-float#44" are general IEEE /
x86 facts requested upstream; each sits between its marker and
`### end of local copy`, to be deleted once upstream has it. -/
namespace CompCert4Lean.Lib.Floats.HW
open X86Float

variable {f : Format} {rm : RoundingMode}

/-! ### Local copy of kim-em/lean-hardware-float#44, item 2 -/

/-- x86 `mul` commutes unless both operands are NaNs. -/
theorem mul_comm_of_not_both {a b : Bits f} (h : a.isNaN = false ∨ b.isNaN = false) :
    (Spec.mul f rm a b).1 = (Spec.mul f rm b a).1 := by
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · rw [Spec.mul_comm_of_not_isNaN ha hb]
  · rw [Spec.mul_nan_right ha hb, Spec.mul_nan_left a hb]
  · rw [Spec.mul_nan_left b ha, Spec.mul_nan_right hb ha]
  · simp_all

/-! ### end of local copy -/

/-! ### Local copy of kim-em/lean-hardware-float#44, item 1 -/

/-- Division by `p` is multiplication by its exact reciprocal `q`. -/
theorem div_eq_mul_of_recip {p q : Bits f} (hp : p.isFinite = true) (hq : q.isFinite = true)
    (hp0 : p.isZero = false) (hq0 : q.isZero = false) (hs : p.sign = q.sign)
    (hpq : (decode p).rat * (decode q).rat = 1) (a : Bits f) :
    (Spec.div f rm a p).1 = (Spec.mul f rm a q).1 := by
  have pn := Bits.isNaN_eq_false_of_isFinite hp
  have qn := Bits.isNaN_eq_false_of_isFinite hq
  have pi := Bits.isInf_eq_false_of_isFinite hp
  have qi := Bits.isInf_eq_false_of_isFinite hq
  rw [Spec.div_table, Spec.mul_table]
  simp only [pn, qn, pi, qi, hp0, hq0, hs, Bool.false_eq_true, ite_false, Bool.and_false]
  cases a.isNaN <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  cases a.isInf <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  have : (decode a).rat / (decode p).rat = (decode a).rat * (decode q).rat := by
    have hp' : (decode p).rat ≠ 0 := by
      intro h; rw [h, Rat.zero_mul] at hpq; exact absurd hpq (by decide)
    rw [Rat.div_def, ← Rat.mul_one (decode p).rat⁻¹, ← hpq]
    congr 1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hp', Rat.one_mul]
  rw [this]
/-! ### end of local copy -/

open RatPow

/-- The reciprocal encoding of a normal power of two whose reciprocal is normal. -/
def recipPow2? (a : Bits f) : Option (Bits f) :=
  if a.frac = 0 ∧ 1 ≤ a.bexp ∧ a.bexp < 2 * f.bias then
    some (Bits.ofFields a.sign (2 * f.bias - a.bexp) 0)
  else none

theorem two_bias_succ (hf : f.WF) : 2 * f.bias + 1 = 2 ^ f.e - 1 := by
  unfold Format.bias
  have : 2 ^ f.e = 2 * 2 ^ (f.e - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hf.1; omega
  have : 1 ≤ 2 ^ (f.e - 1) := Nat.one_le_two_pow
  omega

theorem decode_pow2 (hf : f.WF) {s : Bool} {be : Nat} (h1 : 1 ≤ be) (h2 : be < 2 * f.bias) :
    decode (Bits.ofFields s be 0 : Bits f) = .finite s be 0 ∧
      (Value.finite s be 0 : Value f).rat = Value.signRat s * 2 ^ ((be : Int) - f.bias) := by
  have hb := two_bias_succ hf
  have hbe : be < 2 ^ f.e := by omega
  have hm : 0 < 2 ^ f.fracBits := Nat.two_pow_pos _
  refine ⟨?_, ?_⟩
  · unfold decode
    rw [Bits.bexp_ofFields hbe hm, Bits.frac_ofFields hbe hm, Bits.sign_ofFields hbe hm]
    have : be ≠ f.maxBExp := by unfold Format.maxBExp; omega
    simp [this]
  · unfold Value.rat
    rw [Value.toRat?_finite, Option.getD_some, Value.qexp_finite_pos _ _ (by omega)]
    have hb0 : be ≠ 0 := by omega
    simp only [Value.sig, hb0, ↓reduceIte, Nat.add_zero]
    rw [Rat.mul_assoc, ← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add]
    congr 2; omega

theorem recipPow2?_spec (hf : f.WF) {a z : Bits f} (h : recipPow2? a = some z) :
    a.isFinite = true ∧ z.isFinite = true ∧ a.isZero = false ∧ z.isZero = false ∧
      a.sign = z.sign ∧ (decode a).rat * (decode z).rat = 1 := by
  unfold recipPow2? at h
  split at h
  · rename_i hc
    obtain ⟨h0, h1, h2⟩ := hc
    cases h
    have ha := Bits.ofFields_fields a
    rw [h0] at ha
    obtain ⟨da, ra⟩ := decode_pow2 hf (s := a.sign) h1 h2
    obtain ⟨dz, rz⟩ := decode_pow2 hf (s := a.sign) (be := 2 * f.bias - a.bexp) (by omega) (by omega)
    rw [ha] at da
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Bits.isFinite; rw [da]; rfl
    · unfold Bits.isFinite; rw [dz]; rfl
    · unfold Bits.isZero; rw [da]; simp [Value.isZero, Value.cls]; omega
    · unfold Bits.isZero; rw [dz]; simp [Value.isZero, Value.cls]; omega
    · have hbe : 2 * f.bias - a.bexp < 2 ^ f.e := by
        have := two_bias_succ hf
        omega
      rw [Bits.sign_ofFields hbe (Nat.two_pow_pos _)]
    · rw [da, dz, ra, rz]
      have e : (((2 * f.bias - a.bexp : Nat) : Int) - f.bias) = -((a.bexp : Int) - f.bias) := by omega
      rw [e, Rat.mul_assoc, Rat.mul_comm (2 ^ _), Rat.mul_assoc, ← RatPow.two_zpow_add,
        show -((a.bexp : Int) - f.bias) + ((a.bexp : Int) - f.bias) = 0 by omega,
        ← Rat.mul_assoc, Value.signRat_mul_self]
      simp
  · cases h
variable {g : Format}

/-! ### Local copy of kim-em/lean-hardware-float#44, item 3 -/

/-- Widening conversion does not change truncation. -/
theorem toInt?_convert (hf : f.WF) (hg : g.WF) (hp : f.p ≤ g.p) (he : f.e ≤ g.e)
    (rm : RoundingMode) (lo hi : Int) (x : Bits f) :
    Spec.toInt? g lo hi (Spec.convert f g rm x).1 = Spec.toInt? f lo hi x := by
  rcases Bits.trichotomy x with ⟨hn, -, -⟩ | ⟨-, hi', -⟩ | ⟨-, -, hfin⟩
  · rw [Spec.convert_nan _ _ _ hn, Spec.toInt?_of_isNaN _ _ (NaN.convert_isNaN f g hg x),
      Spec.toInt?_of_isNaN _ _ hn]
  · rw [Spec.convert_table]
    simp only [Bits.isNaN_eq_false_of_isInf hi', hi', Bool.false_eq_true, ↓reduceIte]
    rw [Spec.toInt?_of_isInf _ _ (Spec.inf_isInf _), Spec.toInt?_of_isInf _ _ hi']
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := X86Float.convert_finite hf hg hp he rm x hfin
    rw [h1]
    have hd : decode (encode v) = v := decode_encode h2
    have hrat : (decode (encode v)).rat = (decode x).rat := by
      rw [hd]; unfold Value.rat; rw [h5]
    have htr : Spec.truncate g (decode (encode v)) = Spec.truncate f (decode x) := by
      rw [hd]; exact (Consumer.truncate_congr (by rw [h4]) (by rw [← hrat, hd])).symm
    have hfin' : (encode v).isFinite = true := by unfold Bits.isFinite; rw [hd]; exact h3
    cases h : Spec.toInt? f lo hi x with
    | some t =>
      obtain ⟨-, ht, hl, hh⟩ := (Spec.toInt?_eq_some_iff _ _ _ _).mp h
      exact (Spec.toInt?_eq_some_iff _ _ _ _).mpr ⟨hfin', by rw [htr, ht], hl, hh⟩
    | none =>
      rcases (Spec.toInt?_eq_none_iff _ _ _).mp h with h' | h' | ⟨-, h'⟩
      · rw [Bits.isNaN_eq_false_of_isFinite hfin] at h'; cases h'
      · rw [Bits.isInf_eq_false_of_isFinite hfin] at h'; cases h'
      · exact (Spec.toInt?_eq_none_iff _ _ _).mpr (.inr (.inr ⟨hfin', by rw [htr]; exact h'⟩))

/-! ### end of local copy -/

/-! ### Local copy of kim-em/lean-hardware-float#44, item 4 -/

/-- Rounding an exactly converted integer again rounds the integer once. -/
theorem convert_of_exact_int (rm : RoundingMode) {a : Bits f} {k : Nat}
    (hq : (decode a).toRat? = some (k : Rat)) (hs0 : k = 0 → a.sign = false) :
    (Spec.convert f g rm a).1 = (Spec.ofInt g rm (k : Int)).1 := by
  have hfin : a.isFinite = true := by
    unfold Bits.isFinite; cases h : decode a <;> simp_all [Value.toRat?, Value.isFinite]
  have hrat : (decode a).rat = (k : Rat) := by unfold Value.rat; rw [hq]; rfl
  have hsign : a.sign = false := by
    by_cases h0 : k = 0
    · exact hs0 h0
    · rw [← Ref.decode_sign]
      have hk : (k : Rat) ≠ 0 := by intro h; apply h0; exact_mod_cast h
      revert hq
      cases decode a with
      | finite s be m =>
        intro hq
        have := Value.sign_eq_of_toRat? hq hk
        rw [← this]; simp only [Value.sign, decide_eq_false_iff_not]
        exact Rat.not_lt.mpr (by exact_mod_cast Nat.zero_le k)
      | inf => intro hq; simp [Value.toRat?] at hq
      | nan => intro hq; simp [Value.toRat?] at hq
  rw [Spec.convert_finite _ _ _ hfin, hrat, hsign]
  rfl

/-! ### end of local copy -/

/-- For `uint32`: `float` of a `uint32` is `float` of its exact `double`. -/
theorem f32_ofUInt32_via_f64 (n : BitVec 32) :
    F32.ofUInt32 n = F64.toF32 (F64.ofUInt32 n) := by
  obtain ⟨-, hq⟩ := Consumer.u32ToF64With_exact .nearestEven n
  rw [Consumer.u32ToF64With_eq] at hq
  refine (convert_of_exact_int (f := F64.fmt) (g := F32.fmt) .nearestEven hq ?_).symm
  intro h0
  have : n = 0#32 := BitVec.eq_of_toNat_eq h0
  subst this; decide +kernel
/-- Doubling is multiplication by an encoding of two. -/
theorem add_self_eq_mul_two {p : Bits f} (hp : (decode p).toRat? = some ((2 : Rat) ^ (1 : Int)))
    (a : Bits f) : (Spec.add f rm a a).1 = (Spec.mul f rm a p).1 := by
  rw [Spec.add_self]
  cases ha : a.isNaN
  · rw [Spec.mul_pow2 _ hp ha]
  · rw [Spec.mul_pow2_nan hp ha]

end CompCert4Lean.Lib.Floats.HW

namespace CompCert4Lean.Lib.Floats

@[ext] structure float where
  bits : BitVec 64
deriving DecidableEq

@[ext] structure float32 where
  bits : BitVec 32
deriving DecidableEq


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

/-- `some (1/f)` when `f` is a normal power of two whose reciprocal is normal
(then `x / f = x * (1/f)` exactly). -/
def exact_inverse (f : float)
    [certificate : IEEE754_extra.Bexact_inverse_certificate z53 z1024] : Option float :=
  (HW.recipPow2? (f := X86Float.F64.fmt) f.bits).map float.mk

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

def to_intu_to_int_1Statement
    [certificate : Binary.BinaryNormalizeCertificate z53 z1024] : Prop :=
  ∀ (x : float) (n : Integers.Int.int),
    cmp .Clt x (of_intu ox8000_0000) = true →
    to_intu x = some n → to_int x = some n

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
  (HW.recipPow2? (f := X86Float.F32.fmt) f.bits).map float32.mk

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


/-! ## The theorems, from lean-hardware-float's theory -/

namespace CompCert4Lean.Lib.Floats

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754
open CompCert4Lean.Lib

/-! ### `Integers` round trips -/

section
open Lean Elab Tactic Meta

private def integersPrivateName (suffix : String) : Name :=
  let p := Name.str (Name.str (Name.str (Name.str Name.anonymous "_private") "CompCert4Lean") "Lib") "Integers"
  suffix.splitOn "." |>.foldl Name.str (Name.num p 0)

private theorem wordValReprOfNat (bits n : Nat) :
    (Integers.WordCore.repr bits (ZArith.BinInt.Z.of_nat n)).val = n % (2 ^ bits) := by
  run_tac
    let lctx ← getLCtx
    let bitsE := mkFVar ((lctx.findFromUserName? `bits).get!).fvarId
    let nE := mkFVar ((lctx.findFromUserName? `n).get!).fvarId
    let z := mkApp (mkConst ``CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat) nE
    let e1 := mkApp2 (mkConst (integersPrivateName
      "CompCert4Lean.Lib.Integers.WordCore.val_repr_residue")) bitsE z
    let e2 := mkApp2 (mkConst (integersPrivateName
      "CompCert4Lean.Lib.Integers.WordCore.residue_zOfNat")) bitsE nE
    let t1 ← inferType e1
    let t2 ← inferType e2
    let (α, lhs, mid) := match_expr t1 with
      | _root_.Eq α lhs mid => (α, lhs, mid)
      | _ => panic! "unexpected first equality"
    let (_, _, rhs) := match_expr t2 with
      | _root_.Eq _ middle rhs => (α, middle, rhs)
      | _ => panic! "unexpected second equality"
    closeMainGoal Name.anonymous (mkAppN (mkConst ``Eq.trans [.succ .zero]) #[α, lhs, mid, rhs, e1, e2])

end

/-- `unsigned` is the natural-number value. -/
private theorem word_intval {bits : Nat} (n : Integers.WordCore.Word bits) :
    n.intval = ZArith.BinInt.Z.of_nat n.val := by
  have hx : 0 ≤ intOfZ n.intval := by
    have h := n.intrange.1
    change (-1 : _root_.Int) < intOfZ n.intval at h
    omega
  exact (ZArith.Znat.Z2Nat.id n.intval hx).symm

private theorem word_val_lt {bits : Nat} (n : Integers.WordCore.Word bits) : n.val < 2 ^ bits :=
  (Integers.WordCore.Word.toFin n).isLt

theorem Int_ofFin_toFin (n : Integers.Int.int) :
    Integers.Int.ofFin (Integers.Int.toFin n) = n := by
  change Integers.WordCore.repr _ (ZArith.BinInt.Z.of_nat n.val) = n
  rw [← word_intval]
  exact Integers.Int.repr_unsigned_proof n

theorem Int64_ofFin_toFin (n : Integers.Int64.int) :
    Integers.Int64.ofFin (Integers.Int64.toFin n) = n := by
  change Integers.WordCore.repr _ (ZArith.BinInt.Z.of_nat n.val) = n
  rw [← word_intval]
  exact Integers.Int64.repr_unsigned_proof n

/-! ### Float to integer, specification form -/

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

private theorem isNaN64_eq (x : float) : isNaN64 x = X86Float.F64.isNaN x.bits := by
  unfold isNaN64 X86Float.F64.isNaN IEEEFloat.Bits.isNaN IEEEFloat.decode
  show _ = (if x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
    (if x.bits.toNat % 2 ^ 52 = 0 then IEEEFloat.Value.inf _ else IEEEFloat.Value.nan _ _)
      else IEEEFloat.Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 52 = 0 <;> simp [h1, h2, IEEEFloat.Value.isNaN]

private theorem isNaN32_eq (x : float32) : isNaN32 x = X86Float.F32.isNaN x.bits := by
  unfold isNaN32 X86Float.F32.isNaN IEEEFloat.Bits.isNaN IEEEFloat.decode
  show _ = (if x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 then
    (if x.bits.toNat % 2 ^ 23 = 0 then IEEEFloat.Value.inf _ else IEEEFloat.Value.nan _ _)
      else IEEEFloat.Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 23 = 0 <;> simp [h1, h2, IEEEFloat.Value.isNaN]

theorem comparison_of_cmp_swap (c : X86Float.Spec.Cmp) :
    comparison_of_cmp c.swap = (comparison_of_cmp c).map CompOpp := by
  cases c <;> rfl

namespace Float

theorem to_int_spec (f : float) :
    to_int f = (IEEEFloat.Spec.toInt? X86Float.F64.fmt (-(2 ^ 31)) (2 ^ 31 - 1) f.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold to_int X86Float.F64.toInt32?
  exact map_int32 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_intu_spec (f : float) :
    to_intu f = (IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 32 - 1) f.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold to_intu X86Float.F64.toUInt32?
  exact map_uint32 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_long_spec (f : float) :
    to_long f = (IEEEFloat.Spec.toInt? X86Float.F64.fmt (-(2 ^ 63)) (2 ^ 63 - 1) f.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold to_long X86Float.F64.toInt64?
  exact map_int64 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem to_longu_spec (f : float) :
    to_longu f = (IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 64 - 1) f.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold to_longu X86Float.F64.toUInt64?
  exact map_uint64 (f := X86Float.F64.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem mul_commut : mul_commutStatement := by
  intro x y h
  rw [isNaN64_eq, isNaN64_eq] at h
  exact congrArg float.mk (HW.mul_comm_of_not_both h)

theorem mul2_add [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    mul2_addStatement := by
  intro f
  have h2 : (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits = 0x4000000000000000#64 := by
    show X86Float.F64.ofInt32 (BitVec.ofFin (Integers.Int.toFin
      (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))) = _
    decide +kernel
  have hp : (IEEEFloat.decode (f := X86Float.F64.fmt) 0x4000000000000000#64).toRat? =
      some ((2 : Rat) ^ (1 : _root_.Int)) := by decide +kernel
  apply float.ext
  show X86Float.F64.add f.bits f.bits = X86Float.F64.mul f.bits _
  rw [h2]
  exact HW.add_self_eq_mul_two (f := X86Float.F64.fmt) hp f.bits

theorem div_mul_inverse [certificate : IEEE754_extra.Bexact_inverse_certificate z53 z1024] :
    div_mul_inverseStatement := by
  intro x y z h
  unfold exact_inverse at h
  cases hr : HW.recipPow2? (f := X86Float.F64.fmt) y.bits with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h; cases h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := HW.recipPow2?_spec (by decide) hr
    exact congrArg float.mk (HW.div_eq_mul_of_recip h1 h2 h3 h4 h5 h6 x.bits)

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  unfold cmp compare
  rw [cmp_of_comparison_swap]
  congr 1
  have hs : X86Float.F64.cmp y.bits x.bits = (X86Float.F64.cmp x.bits y.bits).swap :=
    IEEEFloat.Spec.cmp_swap (f := X86Float.F64.fmt) x.bits y.bits
  show _ = comparison_of_cmp (X86Float.F64.cmp y.bits x.bits)
  rw [hs, comparison_of_cmp_swap]

theorem cmp_ne_eq : cmp_ne_eqStatement := by
  intro f1 f2
  unfold cmp
  exact cmp_of_comparison_ne_eq (compare f1 f2)

theorem of_to_bits : of_to_bitsStatement := by
  intro f
  apply float.ext
  apply BitVec.eq_of_toNat_eq
  change (Integers.WordCore.repr 64 (ZArith.BinInt.Z.of_nat f.bits.toNat)).val = f.bits.toNat
  rw [wordValReprOfNat]
  exact Nat.mod_eq_of_lt f.bits.isLt

private theorem zrange32 (t : _root_.Int) (h0 : 0 ≤ t) (h1 : t ≤ 2 ^ 32 - 1) :
    ZArith.BinInt.Z.le Z0 (zOfInt t) ∧ ZArith.BinInt.Z.le (zOfInt t) Integers.Int.max_unsigned := by
  have hm : intOfZ Integers.Int.max_unsigned = 2 ^ 32 - 1 := by decide
  constructor
  · change (0 : _root_.Int) ≤ intOfZ (zOfInt t); rw [intOfZ_zOfInt]; exact h0
  · change intOfZ (zOfInt t) ≤ intOfZ Integers.Int.max_unsigned; rw [intOfZ_zOfInt, hm]; exact h1

private theorem intOfZ_unsigned (n : Integers.Int.int) :
    intOfZ (Integers.Int.unsigned n) = (n.val : _root_.Int) := by
  change intOfZ n.intval = _
  rw [word_intval]
  simp only [ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  rfl

private theorem bv_toInt_of_lt {w : Nat} (b : BitVec w) (h : 2 * b.toNat < 2 ^ w) :
    b.toInt = (b.toNat : _root_.Int) := by
  simp [BitVec.toInt_eq_toNat_cond, h]

theorem to_intu_to_long : to_intu_to_longStatement := by
  intro f n h
  rw [to_intu_spec] at h
  rw [to_long_spec]
  cases ht : IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 32 - 1) f.bits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    obtain ⟨hfin, htr, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ _ _).1 ht
    rw [(X86Float.Spec.toInt?_eq_some_iff _ _ _ _).2 ⟨hfin, htr, by omega, by omega⟩]
    simp only [Option.map_some]
    rw [Integers.Int.unsigned_repr_proof_api _ (zrange32 t hlo hhi)]

theorem of_intu_of_long [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_of_longStatement := by
  intro n
  apply float.ext
  show X86Float.F64.ofUInt32 (BitVec.ofFin (Integers.Int.toFin n)) =
    X86Float.F64.ofInt64 (BitVec.ofFin (Integers.Int64.toFin
      (Integers.Int64.repr (Integers.Int.unsigned n))))
  unfold X86Float.F64.ofUInt32 X86Float.F64.ofInt64 X86Float.F64.ofUInt32With
    X86Float.F64.ofInt64With
  have hlt : n.val < 2 ^ 32 := word_val_lt n
  have hv : (BitVec.ofFin (Integers.Int64.toFin
      (Integers.Int64.repr (Integers.Int.unsigned n)))).toNat = n.val := by
    change (Integers.WordCore.repr 64 n.intval).val = _
    rw [word_intval, wordValReprOfNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hbt := bv_toInt_of_lt (BitVec.ofFin (Integers.Int64.toFin
    (Integers.Int64.repr (Integers.Int.unsigned n)))) (by rw [hv]; show 2 * n.val < 2 ^ 64; omega)
  rw [hv] at hbt
  exact congrArg (fun z => (X86Float.Spec.ofInt X86Float.F64.fmt .nearestEven z).1) hbt.symm

theorem of_intu_of_int_1 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_of_int_1Statement := by
  intro x hx
  have hc : Integers.Int.unsigned ox8000_0000 = Integers.Int.half_modulus := by decide
  have hh : intOfZ Integers.Int.half_modulus = 2 ^ 31 := by decide
  have hlt := (Integers.Int.ltu_inv_proof x ox8000_0000 hx).2
  rw [hc] at hlt
  change intOfZ (Integers.Int.unsigned x) < intOfZ Integers.Int.half_modulus at hlt
  rw [intOfZ_unsigned, hh] at hlt
  apply float.ext
  show X86Float.F64.ofUInt32 (BitVec.ofFin (Integers.Int.toFin x)) =
    X86Float.F64.ofInt32 (BitVec.ofFin (Integers.Int.toFin x))
  unfold X86Float.F64.ofUInt32 X86Float.F64.ofInt32 X86Float.F64.ofUInt32With
    X86Float.F64.ofInt32With
  have hbt := bv_toInt_of_lt (BitVec.ofFin (Integers.Int.toFin x)) (by change 2 * x.val < 2 ^ 32; omega)
  exact congrArg (fun z => (X86Float.Spec.ofInt X86Float.F64.fmt .nearestEven z).1) hbt.symm

theorem to_intu_to_int_1 [certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    to_intu_to_int_1Statement := by
  intro x n hc h
  rw [to_intu_spec] at h
  rw [to_int_spec]
  have hcb : (of_intu ox8000_0000).bits = 0x41E0000000000000#64 := by
    show X86Float.F64.ofUInt32 (BitVec.ofFin (Integers.Int.toFin ox8000_0000)) = _
    decide +kernel
  have hcf : IEEEFloat.Bits.isFinite (f := X86Float.F64.fmt) 0x41E0000000000000#64 = true := by
    decide +kernel
  have hcr : (IEEEFloat.decode (f := X86Float.F64.fmt) 0x41E0000000000000#64).rat =
      (2 ^ 31 : _root_.Int) := by decide +kernel
  have hlt : X86Float.F64.cmp x.bits 0x41E0000000000000#64 = .lt := by
    unfold cmp compare at hc
    rw [hcb] at hc
    revert hc
    cases X86Float.F64.cmp x.bits 0x41E0000000000000#64 <;> decide
  cases ht : IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 32 - 1) x.bits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    obtain ⟨hfin, htr, hlo, hhi⟩ := (X86Float.Spec.toInt?_eq_some_iff _ _ _ _).1 ht
    have hr := (IEEEFloat.Spec.cmp_lt_iff_of_finite (f := X86Float.F64.fmt) hfin hcf).1 hlt
    rw [hcr] at hr
    have ht31 : t ≤ 2 ^ 31 - 1 := by
      rcases (IEEEFloat.Spec.truncate_eq_iff _ _).1 htr with ⟨-, -, h1, -⟩ | ⟨-, h2, -, -⟩
      · have : (t : Rat) < ((2 ^ 31 : _root_.Int) : Rat) := by grind
        have := Rat.intCast_lt_intCast.1 this
        omega
      · omega
    rw [(X86Float.Spec.toInt?_eq_some_iff _ _ _ _).2 ⟨hfin, htr, by omega, ht31⟩]
    rfl

end Float

namespace Float32

theorem to_int_spec (f : float32) :
    to_int f = (IEEEFloat.Spec.toInt? X86Float.F32.fmt (-(2 ^ 31)) (2 ^ 31 - 1) f.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold to_int X86Float.F32.toInt32?
  exact map_int32 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_intu_spec (f : float32) :
    to_intu f = (IEEEFloat.Spec.toInt? X86Float.F32.fmt 0 (2 ^ 32 - 1) f.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold to_intu X86Float.F32.toUInt32?
  exact map_uint32 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int.repr (zOfInt t))

theorem to_long_spec (f : float32) :
    to_long f = (IEEEFloat.Spec.toInt? X86Float.F32.fmt (-(2 ^ 63)) (2 ^ 63 - 1) f.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold to_long X86Float.F32.toInt64?
  exact map_int64 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem to_longu_spec (f : float32) :
    to_longu f = (IEEEFloat.Spec.toInt? X86Float.F32.fmt 0 (2 ^ 64 - 1) f.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold to_longu X86Float.F32.toUInt64?
  exact map_uint64 (f := X86Float.F32.fmt) f.bits (fun t => Integers.Int64.repr (zOfInt t))

theorem mul_commut : mul_commutStatement := by
  intro x y h
  rw [isNaN32_eq, isNaN32_eq] at h
  exact congrArg float32.mk (HW.mul_comm_of_not_both h)

theorem mul2_add [certificate : Binary.BinaryNormalizeCertificate z24 z128] :
    mul2_addStatement := by
  intro f
  have h2 : (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits = 0x40000000#32 := by
    show X86Float.F32.ofInt32 (BitVec.ofFin (Integers.Int.toFin
      (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))) = _
    decide +kernel
  have hp : (IEEEFloat.decode (f := X86Float.F32.fmt) 0x40000000#32).toRat? =
      some ((2 : Rat) ^ (1 : _root_.Int)) := by decide +kernel
  apply float32.ext
  show X86Float.F32.add f.bits f.bits = X86Float.F32.mul f.bits _
  rw [h2]
  exact HW.add_self_eq_mul_two (f := X86Float.F32.fmt) hp f.bits

theorem div_mul_inverse [certificate : IEEE754_extra.Bexact_inverse_certificate z24 z128] :
    div_mul_inverseStatement := by
  intro x y z h
  unfold exact_inverse at h
  cases hr : HW.recipPow2? (f := X86Float.F32.fmt) y.bits with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h; cases h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := HW.recipPow2?_spec (by decide) hr
    exact congrArg float32.mk (HW.div_eq_mul_of_recip h1 h2 h3 h4 h5 h6 x.bits)

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  unfold cmp compare
  rw [cmp_of_comparison_swap]
  congr 1
  have hs : X86Float.F32.cmp y.bits x.bits = (X86Float.F32.cmp x.bits y.bits).swap :=
    IEEEFloat.Spec.cmp_swap (f := X86Float.F32.fmt) x.bits y.bits
  show _ = comparison_of_cmp (X86Float.F32.cmp y.bits x.bits)
  rw [hs, comparison_of_cmp_swap]

theorem cmp_ne_eq : cmp_ne_eqStatement := by
  intro f1 f2
  unfold cmp
  exact cmp_of_comparison_ne_eq (compare f1 f2)

theorem of_to_bits : of_to_bitsStatement := by
  intro f
  apply float32.ext
  apply BitVec.eq_of_toNat_eq
  change (Integers.WordCore.repr 32 (ZArith.BinInt.Z.of_nat f.bits.toNat)).val = f.bits.toNat
  rw [wordValReprOfNat]
  exact Nat.mod_eq_of_lt f.bits.isLt

theorem of_intu_double
    [_binary32_certificate : Binary.BinaryNormalizeCertificate z24 z128]
    [binary64_certificate : Binary.BinaryNormalizeCertificate z53 z1024] :
    of_intu_doubleStatement := by
  intro n
  exact congrArg float32.mk (HW.f32_ofUInt32_via_f64 _)

private theorem toInt?_toF64 (lo hi : _root_.Int) (f : float32) :
    IEEEFloat.Spec.toInt? X86Float.F64.fmt lo hi (to_double f).bits =
      IEEEFloat.Spec.toInt? X86Float.F32.fmt lo hi f.bits :=
  HW.toInt?_convert (f := X86Float.F32.fmt) (g := X86Float.F64.fmt) (by decide) (by decide)
    (by decide) (by decide) .nearestEven lo hi f.bits

theorem to_intu_double : to_intu_doubleStatement := by
  intro f n h
  rw [Float.to_intu_spec, toInt?_toF64, ← to_intu_spec]
  exact h

theorem to_long_double : to_long_doubleStatement := by
  intro f n h
  rw [Float.to_long_spec, toInt?_toF64, ← to_long_spec]
  exact h

theorem to_longu_double : to_longu_doubleStatement := by
  intro f n h
  rw [Float.to_longu_spec, toInt?_toF64, ← to_longu_spec]
  exact h

end Float32

end CompCert4Lean.Lib.Floats
