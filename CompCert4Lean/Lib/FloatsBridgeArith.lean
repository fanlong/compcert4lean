/-
SPDX-License-Identifier: MIT

Bridge theorems for the rounding arithmetic: CompCert4Lean's `Float.add sub
mul div sqrt` (and the `Float32` versions) agree with lean-hardware-float's
`X86Float.F64` / `X86Float.F32` operations on raw bits.

Both sides are compared through Lean core's software float model: CompCert's
operations round with `Float.Model.UnpackedFloat`, and lean-hardware-float's
`X86Float.LeanFloat` proves its operations equal to the same model on
non-NaN results.  The remaining cases are NaN handling: CompCert's x86
`binop_nan` (first NaN operand, quieted) against the library's x86 policy,
and the default NaN for invalid operations.

Not imported by the compiler library; see `FloatsBridge.lean`.
-/
import CompCert4Lean.Lib.Floats
import X86Float
namespace CompCert4Lean.Lib.Floats.Bridge
open CompCert4Lean.Lib.Floats
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open IEEEFloat

/-! ## Nat helpers -/

theorem or_low {n k m w q : Nat} (h : n = 2 ^ w * k + m) (hm : m < 2 ^ w) (hq : q < 2 ^ w) :
    n ||| q = 2 ^ w * k + (m ||| q) := by
  rw [h, Nat.two_pow_add_eq_or_of_lt hm, Nat.or_assoc,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.or_lt_two_pow hm hq)]

/-! ### Local copy of kim-em/lean-hardware-float#42, items 1 and 2

Rounding never gives a NaN; an invalid `add sub mul div sqrt` (no NaN operand)
gives the default NaN.  Delete once upstream. -/

theorem roundBits_not_nan {f : Format} (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (roundBits f rm q).1.isNaN = false := by
  show (decode (encode (round f rm q).1)).isNaN = false
  rw [decode_encode (round_valid hf rm q)]
  exact round_not_nan hf rm q

theorem finite_not_nan {f : Format} (hf : f.WF) (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (Spec.finite f rm q zs).1.isNaN = false := by
  unfold Spec.finite
  split
  · exact PolicyIndependence.zero_isNaN hf zs
  · exact roundBits_not_nan hf rm q

theorem inf_not_nan {f : Format} (s : Bool) : (Spec.inf f s).isNaN = false :=
  Bits.isNaN_eq_false_of_isInf (Spec.inf_isInf s)

theorem add_nan_default {f : Format} (hf : f.WF) (rm : RoundingMode) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (h : (X86Float.Spec.add f rm a b).1.isNaN = true) :
    (X86Float.Spec.add f rm a b).1 = X86Float.NaN.default f := by
  revert h
  rw [X86Float.Spec.add_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  split
  · split
    · intro h; simp [inf_not_nan] at h
    · intro _; rfl
  split
  · intro h; simp [inf_not_nan] at h
  split
  · intro h; simp [inf_not_nan] at h
  · intro h; simp [finite_not_nan hf] at h

theorem sub_nan_default {f : Format} (hf : f.WF) (rm : RoundingMode) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (h : (X86Float.Spec.sub f rm a b).1.isNaN = true) :
    (X86Float.Spec.sub f rm a b).1 = X86Float.NaN.default f := by
  revert h
  rw [X86Float.Spec.sub_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  split
  · split
    · intro h; simp [inf_not_nan] at h
    · intro _; rfl
  split
  · intro h; simp [inf_not_nan] at h
  split
  · intro h; simp [inf_not_nan] at h
  · intro h; simp [finite_not_nan hf] at h

theorem mul_nan_default {f : Format} (hf : f.WF) (rm : RoundingMode) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (h : (X86Float.Spec.mul f rm a b).1.isNaN = true) :
    (X86Float.Spec.mul f rm a b).1 = X86Float.NaN.default f := by
  revert h
  rw [X86Float.Spec.mul_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  split
  · split
    · intro _; rfl
    · intro h; simp [inf_not_nan] at h
  split
  · split
    · intro _; rfl
    · intro h; simp [inf_not_nan] at h
  · intro h; simp [finite_not_nan hf] at h

theorem div_nan_default {f : Format} (hf : f.WF) (rm : RoundingMode) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false) (h : (X86Float.Spec.div f rm a b).1.isNaN = true) :
    (X86Float.Spec.div f rm a b).1 = X86Float.NaN.default f := by
  revert h
  rw [X86Float.Spec.div_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  split
  · intro _; rfl
  split
  · intro h; simp [inf_not_nan] at h
  split
  · intro h; exact absurd h (by rw [Bool.not_eq_true]; exact PolicyIndependence.zero_isNaN hf _)
  split
  · split
    · intro _; rfl
    · intro h; simp [inf_not_nan] at h
  · intro h; simp [finite_not_nan hf] at h

theorem sqrt_nan_default {f : Format} (hf : f.WF) (rm : RoundingMode) {a : Bits f}
    (ha : a.isNaN = false) (h : (X86Float.Spec.sqrt f rm a).1.isNaN = true) :
    (X86Float.Spec.sqrt f rm a).1 = X86Float.NaN.default f := by
  revert h
  rw [X86Float.Spec.sqrt_table]
  simp only [ha, Bool.false_eq_true, ite_false]
  split
  · split
    · intro _; rfl
    · intro h; simp [inf_not_nan] at h
  split
  · intro h; simp [ha] at h
  split
  · intro _; rfl
  · intro h; simp [Spec.sqrtPos, roundBits_not_nan hf] at h

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

/-! ## Core-model NaN helpers -/

def rawIsNaN' (spec : _root_.Float.Model.Format) (x : BitVec spec.numBits) : Bool :=
  _root_.Float.Model.UnpackedFloat.unpackExponent x == (-1#_) &&
    _root_.Float.Model.UnpackedFloat.unpackMantissa x != (0#_)

def quietNaN' (spec : _root_.Float.Model.Format) (x : BitVec spec.numBits) : BitVec spec.numBits :=
  x ||| (1#_ <<< (spec.mantissaBitsWithoutImplicit - 1))

def defaultNaN' (spec : _root_.Float.Model.Format) : BitVec spec.numBits :=
  _root_.Float.Model.UnpackedFloat.packedNaN spec ||| (1#_ <<< (spec.numBits - 1))

/-! ## Public restatements of private `Lib/Floats` helpers -/

def isNaN64' (x : float) : Bool :=
  x.bits.toNat / (2 ^ 52) % (2 ^ 11) == (2 ^ 11 - 1) && x.bits.toNat % (2 ^ 52) != 0

def mkNaN64' (s : Bool) (payload : positive) : float :=
  ⟨BitVec.ofNat 64 ((if s then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 +
    PArith.BinPos.Pos.to_nat payload % (2 ^ 52))⟩

theorem isNaN64'_eq (x : float) : isNaN64' x = X86Float.F64.isNaN x.bits := by
  unfold isNaN64' X86Float.F64.isNaN Bits.isNaN decode
  show _ = (if x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
    (if x.bits.toNat % 2 ^ 52 = 0 then Value.inf _ else Value.nan _ _) else Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 52 = 0 <;> simp [h1, h2, Value.isNaN]

/-- Quieting a binary64 NaN as `Lib/Floats` does (`quiet_nan_64` of its sign and
payload) sets the quiet bit. -/
theorem quiet64 (x : float) (hx : isNaN64' x = true) :
    mkNaN64' (x.bits.toNat / 2 ^ 63 % 2 == 1)
      (quiet_nan_64_payload (PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 52))) =
      ⟨x.bits ||| BitVec.ofNat 64 (2 ^ 51)⟩ := by
  unfold isNaN64' at hx
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx
  obtain ⟨he, hm⟩ := hx
  unfold mkNaN64' quiet_nan_64_payload
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := x.bits.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, PArith.BinPos.Pos.to_nat, PArith.BinPos.Pos.of_nat]
  generalize x.bits.toNat = n at *
  have hm0 : 0 < n % 2 ^ 52 := Nat.pos_of_ne_zero hm
  have hor : n % 2 ^ 52 ||| 2 ^ 51 < 2 ^ 52 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)
  have hq : 0 < (n % 2 ^ 52 ||| 2 ^ 51) % 2 ^ 52 := by
    rw [Nat.mod_eq_of_lt hor]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.right_le_or)
  rw [posToNat_posOfNat hm0]
  change ((if (n / 2 ^ 63 % 2 == 1) = true then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 +
        posToNat (posOfNat ((n % 2 ^ 52 ||| 2 ^ 51) % 2 ^ 52)) % 2 ^ 52) % 2 ^ 64 = _
  rw [posToNat_posOfNat hq, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor,
    Nat.mod_eq_of_lt (by decide : 2 ^ 51 < 2 ^ 64)]
  rw [or_low (n := n) (k := n / 2 ^ 52) (m := n % 2 ^ 52) (w := 52) (Nat.div_add_mod n _).symm
    (Nat.mod_lt _ (by decide)) (by decide)]
  have hk : n / 2 ^ 52 < 2 ^ 12 := by omega
  have : 2 ^ 52 * (n / 2 ^ 52) = (if (n / 2 ^ 63 % 2 == 1) = true then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 := by
    have h63 : n / 2 ^ 63 = n / 2 ^ 52 / 2 ^ 11 := by rw [Nat.div_div_eq_div_mul]
    simp only [beq_iff_eq]
    split <;> omega
  have hlt2 : (if (n / 2 ^ 63 % 2 == 1) = true then 2 ^ 63 else 0) + (2 ^ 11 - 1) * 2 ^ 52 +
      (n % 2 ^ 52 ||| 2 ^ 51) < 2 ^ 64 := by split <;> omega
  rw [Nat.mod_eq_of_lt hlt2, this]

theorem binop_nan_left64 (x y : float) (hx : isNaN64' x = true) :
    Float.binop_nan x y = ⟨x.bits ||| BitVec.ofNat 64 (2 ^ 51)⟩ := by
  rw [← quiet64 x hx]
  show quiet_nan_64 (CompCert4Lean.X86_64.Archi.choose_nan_64 (if isNaN64' x then
    (x.bits.toNat / 2 ^ 63 % 2 == 1, PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 52)) ::
      Float.cons_pl y [] else Float.cons_pl y [])) = _
  rw [ite_eq_left hx]; rfl

theorem binop_nan_right64 (x y : float) (hx : isNaN64' x = false) (hy : isNaN64' y = true) :
    Float.binop_nan x y = ⟨y.bits ||| BitVec.ofNat 64 (2 ^ 51)⟩ := by
  rw [← quiet64 y hy]
  show quiet_nan_64 (CompCert4Lean.X86_64.Archi.choose_nan_64 (if isNaN64' x then
    (x.bits.toNat / 2 ^ 63 % 2 == 1, PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 52)) ::
      Float.cons_pl y [] else Float.cons_pl y [])) = _
  rw [ite_eq_right (by simp [hx])]
  show quiet_nan_64 (CompCert4Lean.X86_64.Archi.choose_nan_64 (if isNaN64' y then
    (y.bits.toNat / 2 ^ 63 % 2 == 1, PArith.BinPos.Pos.of_nat (y.bits.toNat % 2 ^ 52)) ::
      [] else [])) = _
  rw [ite_eq_left hy]; rfl

theorem quiet_eq64 (a : BitVec 64) : X86Float.NaN.quiet (f := X86Float.F64.fmt) a = a ||| BitVec.ofNat 64 (2 ^ 51) := rfl

theorem default_nan_64_bits : default_nan_64.bits = X86Float.F64.defaultNaN := by decide

theorem finish64 (x y : float) (r L : BitVec 64)
    (h1 : isNaN64' x = true → L = x.bits ||| BitVec.ofNat 64 (2 ^ 51))
    (h2 : isNaN64' x = false → isNaN64' y = true → L = y.bits ||| BitVec.ofNat 64 (2 ^ 51))
    (h3 : isNaN64' x = false → isNaN64' y = false → X86Float.F64.isNaN L = X86Float.F64.isNaN r)
    (h4 : isNaN64' x = false → isNaN64' y = false → X86Float.F64.isNaN r = false → L = r)
    (h5 : isNaN64' x = false → isNaN64' y = false → X86Float.F64.isNaN L = true →
      L = X86Float.F64.defaultNaN) :
    (if isNaN64' x || isNaN64' y then Float.binop_nan x y
      else if isNaN64' ⟨r⟩ then default_nan_64 else (⟨r⟩ : float)).bits = L := by
  cases hx : isNaN64' x
  · cases hy : isNaN64' y
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false]
      have e : isNaN64' ⟨r⟩ = X86Float.F64.isNaN r := isNaN64'_eq ⟨r⟩
      cases hr : X86Float.F64.isNaN r
      · rw [e, hr]; simp only [Bool.false_eq_true, ite_false]; exact (h4 hx hy hr).symm
      · rw [e, hr]; simp only [ite_true]
        rw [default_nan_64_bits]
        exact (h5 hx hy (by rw [h3 hx hy, hr])).symm
    · simp only [Bool.or_true, ite_true]
      rw [binop_nan_right64 x y hx hy]; exact (h2 hx hy).symm
  · simp only [Bool.true_or, ite_true]
    rw [binop_nan_left64 x y hx]; exact (h1 hx).symm

theorem wf64 : Format.binary64.WF := by decide

theorem rawIsNaN64 (b : BitVec 64) : rawIsNaN' _root_.Float.Model.Format.binary64 b = X86Float.F64.isNaN b := by
  unfold rawIsNaN' X86Float.F64.isNaN Bits.isNaN decode
  show _ = (if b.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
    (if b.toNat % 2 ^ 52 = 0 then Value.inf _ else Value.nan _ _) else Value.finite _ _ _).isNaN
  have e1 : (_root_.Float.Model.UnpackedFloat.unpackExponent (spec := _root_.Float.Model.Format.binary64) b == -1#_) =
      decide (b.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1) := by
    unfold _root_.Float.Model.UnpackedFloat.unpackExponent
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    rfl
  have e2 : (_root_.Float.Model.UnpackedFloat.unpackMantissa (spec := _root_.Float.Model.Format.binary64) b != 0#_) =
      !decide (b.toNat % 2 ^ 52 = 0) := by
    unfold _root_.Float.Model.UnpackedFloat.unpackMantissa
    rw [bne, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rfl
  rw [e1, e2]
  by_cases h1 : b.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 <;>
  by_cases h2 : b.toNat % 2 ^ 52 = 0 <;> simp [h1, h2, Value.isNaN]

namespace F64

theorem add_bits (x y : float) : (Float.add x y).bits = X86Float.F64.add x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits64_add x.bits y.bits
  refine (finish64 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN64'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.add_nan_left _ hx)
  · intro hx hy; rw [isNaN64'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.add_nan_right hx hy)
  · intro _ _; rw [X86Float.F64.isNaN, X86Float.F64.isNaN_add, hr]; rfl
  · intro _ _ h; rw [X86Float.F64.add_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN64'_eq] at hx hy
    exact add_nan_default wf64 _ hx hy h

theorem sub_bits (x y : float) : (Float.sub x y).bits = X86Float.F64.sub x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits64_sub x.bits y.bits
  refine (finish64 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN64'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.sub_nan_left _ hx)
  · intro hx hy; rw [isNaN64'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.sub_nan_right hx hy)
  · intro _ _; rw [X86Float.F64.isNaN, X86Float.F64.isNaN_sub, hr]; rfl
  · intro _ _ h; rw [X86Float.F64.sub_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN64'_eq] at hx hy
    exact sub_nan_default wf64 _ hx hy h

theorem mul_bits (x y : float) : (Float.mul x y).bits = X86Float.F64.mul x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits64_mul x.bits y.bits
  refine (finish64 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN64'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.mul_nan_left _ hx)
  · intro hx hy; rw [isNaN64'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.mul_nan_right hx hy)
  · intro _ _; rw [X86Float.F64.isNaN, X86Float.F64.isNaN_mul, hr]; rfl
  · intro _ _ h; rw [X86Float.F64.mul_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN64'_eq] at hx hy
    exact mul_nan_default wf64 _ hx hy h

theorem div_bits (x y : float) : (Float.div x y).bits = X86Float.F64.div x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits64_div x.bits y.bits
  refine (finish64 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN64'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.div_nan_left _ hx)
  · intro hx hy; rw [isNaN64'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.div_nan_right hx hy)
  · intro _ _; rw [X86Float.F64.isNaN, X86Float.F64.isNaN_div, hr]; rfl
  · intro _ _ h; rw [X86Float.F64.div_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN64'_eq] at hx hy
    exact div_nan_default wf64 _ hx hy h

theorem defaultNaN'_64 :
    (defaultNaN' _root_.Float.Model.Format.binary64 : BitVec 64) = X86Float.F64.defaultNaN := by decide

theorem sqrt_raw64 (x : float) : (Float.sqrt x).bits =
    (if rawIsNaN' _root_.Float.Model.Format.binary64 x.bits then
      quietNaN' _root_.Float.Model.Format.binary64 x.bits
    else
      let r := _root_.Float.Model.UnpackedFloat.pack _root_.Float.Model.Format.binary64
        (_root_.Float.Model.UnpackedFloat.sqrt _root_.Float.Model.Format.binary64
          (_root_.Float.Model.UnpackedFloat.unpack _root_.Float.Model.Format.binary64 x.bits))
      if rawIsNaN' _root_.Float.Model.Format.binary64 r then
        defaultNaN' _root_.Float.Model.Format.binary64 else r) := by
  have h := congrArg UInt64.toBitVec (Sqrt.float64_sqrt_correct_proof (UInt64.ofBitVec x.bits))
  exact h.symm

theorem sqrt_bits (x : float) : (Float.sqrt x).bits = X86Float.F64.sqrt x.bits := by
  rw [sqrt_raw64, rawIsNaN64]
  cases hx : X86Float.F64.isNaN x.bits
  · simp only [Bool.false_eq_true, ite_false]
    have hr := IEEEFloat.Core.ofBits64_sqrt x.bits
    have hn := X86Float.F64.isNaN_sqrt x.bits
    rw [hr] at hn
    rw [rawIsNaN64]
    cases hc : X86Float.F64.isNaN (_root_.Float.Model.UnpackedFloat.pack _root_.Float.Model.Format.binary64
        (_root_.Float.Model.UnpackedFloat.sqrt _root_.Float.Model.Format.binary64
          (_root_.Float.Model.UnpackedFloat.unpack _root_.Float.Model.Format.binary64 x.bits)))
    · simp only [Bool.false_eq_true, ite_false]
      rw [X86Float.F64.sqrt_eq_float, hr]; rfl
      rw [hr]; exact hc
    · simp only [ite_true]
      have := sqrt_nan_default wf64 .nearestEven hx (hn.trans hc :)
      exact (this.trans defaultNaN'_64.symm).symm
  · simp only [ite_true]
    exact (congrArg Prod.fst (X86Float.Spec.sqrt_nan hx)).symm

end F64

/-! ## Public restatements of private `Lib/Floats` helpers -/

def isNaN32' (x : float32) : Bool :=
  x.bits.toNat / (2 ^ 23) % (2 ^ 8) == (2 ^ 8 - 1) && x.bits.toNat % (2 ^ 23) != 0

def mkNaN32' (s : Bool) (payload : positive) : float32 :=
  ⟨BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 +
    PArith.BinPos.Pos.to_nat payload % (2 ^ 23))⟩

theorem isNaN32'_eq (x : float32) : isNaN32' x = X86Float.F32.isNaN x.bits := by
  unfold isNaN32' X86Float.F32.isNaN Bits.isNaN decode
  show _ = (if x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 then
    (if x.bits.toNat % 2 ^ 23 = 0 then Value.inf _ else Value.nan _ _) else Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 23 = 0 <;> simp [h1, h2, Value.isNaN]

/-- Quieting a binary32 NaN as `Lib/Floats` does (`quiet_nan_32` of its sign and
payload) sets the quiet bit. -/
theorem quiet32 (x : float32) (hx : isNaN32' x = true) :
    mkNaN32' (x.bits.toNat / 2 ^ 31 % 2 == 1)
      (quiet_nan_32_payload (PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 23))) =
      ⟨x.bits ||| BitVec.ofNat 32 (2 ^ 22)⟩ := by
  unfold isNaN32' at hx
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hx
  obtain ⟨he, hm⟩ := hx
  unfold mkNaN32' quiet_nan_32_payload
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := x.bits.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat, PArith.BinPos.Pos.to_nat, PArith.BinPos.Pos.of_nat]
  generalize x.bits.toNat = n at *
  have hm0 : 0 < n % 2 ^ 23 := Nat.pos_of_ne_zero hm
  have hor : n % 2 ^ 23 ||| 2 ^ 22 < 2 ^ 23 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)
  have hq : 0 < (n % 2 ^ 23 ||| 2 ^ 22) % 2 ^ 23 := by
    rw [Nat.mod_eq_of_lt hor]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.right_le_or)
  rw [posToNat_posOfNat hm0]
  change ((if (n / 2 ^ 31 % 2 == 1) = true then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 +
        posToNat (posOfNat ((n % 2 ^ 23 ||| 2 ^ 22) % 2 ^ 23)) % 2 ^ 23) % 2 ^ 32 = _
  rw [posToNat_posOfNat hq, Nat.mod_eq_of_lt hor, Nat.mod_eq_of_lt hor,
    Nat.mod_eq_of_lt (by decide : 2 ^ 22 < 2 ^ 32)]
  rw [or_low (n := n) (k := n / 2 ^ 23) (m := n % 2 ^ 23) (w := 23) (Nat.div_add_mod n _).symm
    (Nat.mod_lt _ (by decide)) (by decide)]
  have hk : n / 2 ^ 23 < 2 ^ 9 := by omega
  have : 2 ^ 23 * (n / 2 ^ 23) = (if (n / 2 ^ 31 % 2 == 1) = true then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 := by
    have h63 : n / 2 ^ 31 = n / 2 ^ 23 / 2 ^ 8 := by rw [Nat.div_div_eq_div_mul]
    simp only [beq_iff_eq]
    split <;> omega
  have hlt2 : (if (n / 2 ^ 31 % 2 == 1) = true then 2 ^ 31 else 0) + (2 ^ 8 - 1) * 2 ^ 23 +
      (n % 2 ^ 23 ||| 2 ^ 22) < 2 ^ 32 := by split <;> omega
  rw [Nat.mod_eq_of_lt hlt2, this]

theorem binop_nan_left32 (x y : float32) (hx : isNaN32' x = true) :
    Float32.binop_nan x y = ⟨x.bits ||| BitVec.ofNat 32 (2 ^ 22)⟩ := by
  rw [← quiet32 x hx]
  show quiet_nan_32 (CompCert4Lean.X86_64.Archi.choose_nan_32 (if isNaN32' x then
    (x.bits.toNat / 2 ^ 31 % 2 == 1, PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 23)) ::
      Float32.cons_pl y [] else Float32.cons_pl y [])) = _
  rw [ite_eq_left hx]; rfl

theorem binop_nan_right32 (x y : float32) (hx : isNaN32' x = false) (hy : isNaN32' y = true) :
    Float32.binop_nan x y = ⟨y.bits ||| BitVec.ofNat 32 (2 ^ 22)⟩ := by
  rw [← quiet32 y hy]
  show quiet_nan_32 (CompCert4Lean.X86_64.Archi.choose_nan_32 (if isNaN32' x then
    (x.bits.toNat / 2 ^ 31 % 2 == 1, PArith.BinPos.Pos.of_nat (x.bits.toNat % 2 ^ 23)) ::
      Float32.cons_pl y [] else Float32.cons_pl y [])) = _
  rw [ite_eq_right (by simp [hx])]
  show quiet_nan_32 (CompCert4Lean.X86_64.Archi.choose_nan_32 (if isNaN32' y then
    (y.bits.toNat / 2 ^ 31 % 2 == 1, PArith.BinPos.Pos.of_nat (y.bits.toNat % 2 ^ 23)) ::
      [] else [])) = _
  rw [ite_eq_left hy]; rfl

theorem quiet_eq32 (a : BitVec 32) : X86Float.NaN.quiet (f := X86Float.F32.fmt) a = a ||| BitVec.ofNat 32 (2 ^ 22) := rfl

theorem default_nan_32_bits : default_nan_32.bits = X86Float.F32.defaultNaN := by decide

theorem finish32 (x y : float32) (r L : BitVec 32)
    (h1 : isNaN32' x = true → L = x.bits ||| BitVec.ofNat 32 (2 ^ 22))
    (h2 : isNaN32' x = false → isNaN32' y = true → L = y.bits ||| BitVec.ofNat 32 (2 ^ 22))
    (h3 : isNaN32' x = false → isNaN32' y = false → X86Float.F32.isNaN L = X86Float.F32.isNaN r)
    (h4 : isNaN32' x = false → isNaN32' y = false → X86Float.F32.isNaN r = false → L = r)
    (h5 : isNaN32' x = false → isNaN32' y = false → X86Float.F32.isNaN L = true →
      L = X86Float.F32.defaultNaN) :
    (if isNaN32' x || isNaN32' y then Float32.binop_nan x y
      else if isNaN32' ⟨r⟩ then default_nan_32 else (⟨r⟩ : float32)).bits = L := by
  cases hx : isNaN32' x
  · cases hy : isNaN32' y
    · simp only [Bool.or_false, Bool.false_eq_true, ite_false]
      have e : isNaN32' ⟨r⟩ = X86Float.F32.isNaN r := isNaN32'_eq ⟨r⟩
      cases hr : X86Float.F32.isNaN r
      · rw [e, hr]; simp only [Bool.false_eq_true, ite_false]; exact (h4 hx hy hr).symm
      · rw [e, hr]; simp only [ite_true]
        rw [default_nan_32_bits]
        exact (h5 hx hy (by rw [h3 hx hy, hr])).symm
    · simp only [Bool.or_true, ite_true]
      rw [binop_nan_right32 x y hx hy]; exact (h2 hx hy).symm
  · simp only [Bool.true_or, ite_true]
    rw [binop_nan_left32 x y hx]; exact (h1 hx).symm

theorem wf32 : Format.binary32.WF := by decide

theorem rawIsNaN32 (b : BitVec 32) : rawIsNaN' _root_.Float.Model.Format.binary32 b = X86Float.F32.isNaN b := by
  unfold rawIsNaN' X86Float.F32.isNaN Bits.isNaN decode
  show _ = (if b.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 then
    (if b.toNat % 2 ^ 23 = 0 then Value.inf _ else Value.nan _ _) else Value.finite _ _ _).isNaN
  have e1 : (_root_.Float.Model.UnpackedFloat.unpackExponent (spec := _root_.Float.Model.Format.binary32) b == -1#_) =
      decide (b.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1) := by
    unfold _root_.Float.Model.UnpackedFloat.unpackExponent
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    rfl
  have e2 : (_root_.Float.Model.UnpackedFloat.unpackMantissa (spec := _root_.Float.Model.Format.binary32) b != 0#_) =
      !decide (b.toNat % 2 ^ 23 = 0) := by
    unfold _root_.Float.Model.UnpackedFloat.unpackMantissa
    rw [bne, Bool.not_inj_iff, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    rfl
  rw [e1, e2]
  by_cases h1 : b.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 <;>
  by_cases h2 : b.toNat % 2 ^ 23 = 0 <;> simp [h1, h2, Value.isNaN]

namespace F32

theorem add_bits (x y : float32) : (Float32.add x y).bits = X86Float.F32.add x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits32_add x.bits y.bits
  refine (finish32 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN32'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.add_nan_left _ hx)
  · intro hx hy; rw [isNaN32'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.add_nan_right hx hy)
  · intro _ _; rw [X86Float.F32.isNaN, X86Float.F32.isNaN_add, hr]; rfl
  · intro _ _ h; rw [X86Float.F32.add_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN32'_eq] at hx hy
    exact add_nan_default wf32 _ hx hy h

theorem sub_bits (x y : float32) : (Float32.sub x y).bits = X86Float.F32.sub x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits32_sub x.bits y.bits
  refine (finish32 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN32'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.sub_nan_left _ hx)
  · intro hx hy; rw [isNaN32'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.sub_nan_right hx hy)
  · intro _ _; rw [X86Float.F32.isNaN, X86Float.F32.isNaN_sub, hr]; rfl
  · intro _ _ h; rw [X86Float.F32.sub_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN32'_eq] at hx hy
    exact sub_nan_default wf32 _ hx hy h

theorem mul_bits (x y : float32) : (Float32.mul x y).bits = X86Float.F32.mul x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits32_mul x.bits y.bits
  refine (finish32 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN32'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.mul_nan_left _ hx)
  · intro hx hy; rw [isNaN32'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.mul_nan_right hx hy)
  · intro _ _; rw [X86Float.F32.isNaN, X86Float.F32.isNaN_mul, hr]; rfl
  · intro _ _ h; rw [X86Float.F32.mul_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN32'_eq] at hx hy
    exact mul_nan_default wf32 _ hx hy h

theorem div_bits (x y : float32) : (Float32.div x y).bits = X86Float.F32.div x.bits y.bits := by
  have hr := IEEEFloat.Core.ofBits32_div x.bits y.bits
  refine (finish32 x y _ _ ?_ ?_ ?_ ?_ ?_)
  · intro hx; rw [isNaN32'_eq] at hx
    exact congrArg Prod.fst (X86Float.Spec.div_nan_left _ hx)
  · intro hx hy; rw [isNaN32'_eq] at hx hy
    exact congrArg Prod.fst (X86Float.Spec.div_nan_right hx hy)
  · intro _ _; rw [X86Float.F32.isNaN, X86Float.F32.isNaN_div, hr]; rfl
  · intro _ _ h; rw [X86Float.F32.div_eq_float, hr]; rfl
    rw [hr]; exact h
  · intro hx hy h
    rw [isNaN32'_eq] at hx hy
    exact div_nan_default wf32 _ hx hy h

theorem defaultNaN'_32 :
    (defaultNaN' _root_.Float.Model.Format.binary32 : BitVec 32) = X86Float.F32.defaultNaN := by decide

theorem sqrt_raw32 (x : float32) : (Float32.sqrt x).bits =
    (if rawIsNaN' _root_.Float.Model.Format.binary32 x.bits then
      quietNaN' _root_.Float.Model.Format.binary32 x.bits
    else
      let r := _root_.Float.Model.UnpackedFloat.pack _root_.Float.Model.Format.binary32
        (_root_.Float.Model.UnpackedFloat.sqrt _root_.Float.Model.Format.binary32
          (_root_.Float.Model.UnpackedFloat.unpack _root_.Float.Model.Format.binary32 x.bits))
      if rawIsNaN' _root_.Float.Model.Format.binary32 r then
        defaultNaN' _root_.Float.Model.Format.binary32 else r) := by
  have h := congrArg UInt32.toBitVec (Sqrt.float32_sqrt_correct_proof (UInt32.ofBitVec x.bits))
  exact h.symm

theorem sqrt_bits (x : float32) : (Float32.sqrt x).bits = X86Float.F32.sqrt x.bits := by
  rw [sqrt_raw32, rawIsNaN32]
  cases hx : X86Float.F32.isNaN x.bits
  · simp only [Bool.false_eq_true, ite_false]
    have hr := IEEEFloat.Core.ofBits32_sqrt x.bits
    have hn := X86Float.F32.isNaN_sqrt x.bits
    rw [hr] at hn
    rw [rawIsNaN32]
    cases hc : X86Float.F32.isNaN (_root_.Float.Model.UnpackedFloat.pack _root_.Float.Model.Format.binary32
        (_root_.Float.Model.UnpackedFloat.sqrt _root_.Float.Model.Format.binary32
          (_root_.Float.Model.UnpackedFloat.unpack _root_.Float.Model.Format.binary32 x.bits)))
    · simp only [Bool.false_eq_true, ite_false]
      rw [X86Float.F32.sqrt_eq_float, hr]; rfl
      rw [hr]; exact hc
    · simp only [ite_true]
      have := sqrt_nan_default wf32 .nearestEven hx (hn.trans hc :)
      exact (this.trans defaultNaN'_32.symm).symm
  · simp only [ite_true]
    exact (congrArg Prod.fst (X86Float.Spec.sqrt_nan hx)).symm

end F32

end CompCert4Lean.Lib.Floats.Bridge
