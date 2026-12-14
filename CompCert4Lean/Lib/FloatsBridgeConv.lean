/-
SPDX-License-Identifier: MIT

Bridge theorems for the conversions: CompCert4Lean's `Float.of_single`,
`Float.to_single`, and the integer to float conversions `of_int`, `of_intu`,
`of_long`, `of_longu` (binary64 and binary32) agree with lean-hardware-float's
`X86Float` operations on raw bits.

The rounding cases go through `Flocq.IEEE754.CoreModel` (in `Lib/FloatsBridgeFlocq.lean`): Flocq's
`binary_normalize` (round to nearest even), encoded as bits, is Lean core's
`Float.Model` `pack (normalize ...)`, which upstream's `pack_normalize`
identifies with the library's rounding `Spec.finite`.  NaNs are compared
field by field; the four signed zero and infinity words of each format are
checked by evaluation.

Not imported by the compiler library; `tests/floats/Main.lean` imports it.
-/
import CompCert4Lean.Lib.FloatsBridge
import CompCert4Lean.Lib.FloatsBridgeArith
import CompCert4Lean.Lib.FloatsBridgeFlocq

namespace CompCert4Lean.Lib.Floats.Bridge
open CompCert4Lean.Lib.Floats
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754
open IEEEFloat (Format Value decode encode)

local notation "iz" => intOfZ

abbrev zN := ZArith.BinInt.Z.of_nat
abbrev C64 := Float.Model.Format.binary64
abbrev C32 := Float.Model.Format.binary32

local instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 (zN 53) := by change (0 : Int) < 53; decide
local instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 (zN 24) := by change (0 : Int) < 24; decide
local instance : BinarySingleNaN.Prec_lt_emax (zN 53) (zN 1024) := ⟨by change (53 : Int) < 1024; decide⟩
local instance : BinarySingleNaN.Prec_lt_emax (zN 24) (zN 128) := ⟨by change (24 : Int) < 128; decide⟩
local instance : Binary.BinaryNormalizeCertificate (zN 53) (zN 1024) := Binary.binary64_normalize_certificate_proof
local instance : Binary.BinaryNormalizeCertificate (zN 24) (zN 128) := Binary.binary32_normalize_certificate_proof

/-! ## Rounding: Flocq's normaliser on bits is the core model's -/

theorem normalize_bits64 (x e : ZZ) (zs : Bool) :
    BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024)
        (certificate := Binary.binary64_normalize_certificate_proof) .mode_NE x e zs))) =
      Float.Model.UnpackedFloat.pack C64 (Float.Model.UnpackedFloat.normalize C64 (iz x) (iz e) (CoreModel.sg zs)) :=
  @CoreModel.bits_normalize C64 z52 z11 rfl rfl (by change (0 : Int) < 53; decide)
    ⟨by change (53 : Int) < 1024; decide⟩ Binary.binary64_normalize_certificate_proof x e zs

theorem normalize_bits32 (x e : ZZ) (zs : Bool) :
    BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128)
        (certificate := Binary.binary32_normalize_certificate_proof) .mode_NE x e zs))) =
      Float.Model.UnpackedFloat.pack C32 (Float.Model.UnpackedFloat.normalize C32 (iz x) (iz e) (CoreModel.sg zs)) :=
  @CoreModel.bits_normalize C32 z23 z8 rfl rfl (by change (0 : Int) < 24; decide)
    ⟨by change (24 : Int) < 128; decide⟩ Binary.binary32_normalize_certificate_proof x e zs

theorem sgn_eq (s : Bool) : IEEEFloat.Core.sgn s = CoreModel.sg s := by cases s <;> rfl

theorem iz_cond_Zopp (s : Bool) (p : positive) :
    iz (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (.Zpos p)) = if s then -(posToNat p : Int) else posToNat p := by
  cases s
  · rfl
  · show iz (ZArith.BinInt.Z.opp (.Zpos p)) = _
    rw [iz_opp]; rfl

/-! ## Integer to float -/

theorem val_ofFin {w : Nat} (b : BitVec w) :
    (Integers.WordCore.Word.ofFin (bits := w) b.toFin).val = b.toNat := by
  unfold Integers.WordCore.Word.ofFin
  rw [Integers.WordCore.val_repr_of_nat]; exact Nat.mod_eq_of_lt b.isLt

theorem iz_int_unsigned (b : BitVec 32) :
    iz (Integers.Int.unsigned (Integers.Int.ofFin b.toFin)) = b.toNat := by
  show iz (Integers.WordCore.Word.ofFin (bits := 32) b.toFin).intval = _
  rw [Integers.WordCore.intval_eq_of_nat_val, val_ofFin, iz_ofNat]

theorem iz_long_unsigned (b : BitVec 64) :
    iz (Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin)) = b.toNat := by
  show iz (Integers.WordCore.Word.ofFin (bits := 64) b.toFin).intval = _
  rw [Integers.WordCore.intval_eq_of_nat_val, val_ofFin, iz_ofNat]

theorem iz_int_signed (b : BitVec 32) :
    iz (Integers.Int.signed (Integers.Int.ofFin b.toFin)) = b.toInt := by
  have hu := iz_int_unsigned b
  unfold Integers.Int.signed Integers.WordCore.signed
  rw [Integers.WordCore.zltSelect_eq]
  show iz (if iz (Integers.Int.unsigned (Integers.Int.ofFin b.toFin)) < iz Integers.Int.half_modulus then
    Integers.Int.unsigned (Integers.Int.ofFin b.toFin) else
    ZArith.BinInt.Z.sub (Integers.Int.unsigned (Integers.Int.ofFin b.toFin)) Integers.Int.modulus) = _
  have hh : iz Integers.Int.half_modulus = 2 ^ 31 := by decide
  have hm : iz Integers.Int.modulus = 2 ^ 32 := by decide
  rw [BitVec.toInt_eq_toNat_cond, hu, hh]
  have := b.isLt
  split <;> rename_i h
  · have h2 : 2 * b.toNat < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte, hu]
  · have h2 : ¬ 2 * b.toNat < 2 ^ 32 := by omega
    simp only [h2, ↓reduceIte, iz_sub, hu, hm]
    rfl

theorem iz_long_signed (b : BitVec 64) :
    iz (Integers.Int64.signed (Integers.Int64.ofFin b.toFin)) = b.toInt := by
  have hu := iz_long_unsigned b
  unfold Integers.Int64.signed Integers.WordCore.signed
  rw [Integers.WordCore.zltSelect_eq]
  show iz (if iz (Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin)) < iz Integers.Int64.half_modulus then
    Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin) else
    ZArith.BinInt.Z.sub (Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin)) Integers.Int64.modulus) = _
  have hh : iz Integers.Int64.half_modulus = 2 ^ 63 := by decide
  have hm : iz Integers.Int64.modulus = 2 ^ 64 := by decide
  rw [BitVec.toInt_eq_toNat_cond, hu, hh]
  have := b.isLt
  split <;> rename_i h
  · have h2 : 2 * b.toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte, hu]
  · have h2 : ¬ 2 * b.toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte, iz_sub, hu, hm]
    rfl

theorem lib_ofInt_f64 (n : Int) :
    (X86Float.Spec.ofInt X86Float.F64.fmt .nearestEven n).1 =
      Float.Model.UnpackedFloat.pack C64 (Float.Model.UnpackedFloat.normalize C64 n 0 .positive) := by
  unfold X86Float.Spec.ofInt IEEEFloat.Spec.ofInt
  rw [IEEEFloat.Core.policy_finite_fst rfl]
  have := IEEEFloat.Core.pack_normalize (f := IEEEFloat.Format.binary64) n 0 false
  rw [show ((n : Rat) * 2 ^ (0 : Int)) = (n : Rat) by simp] at this
  exact this.symm

theorem lib_ofInt_f32 (n : Int) :
    (X86Float.Spec.ofInt X86Float.F32.fmt .nearestEven n).1 =
      Float.Model.UnpackedFloat.pack C32 (Float.Model.UnpackedFloat.normalize C32 n 0 .positive) := by
  unfold X86Float.Spec.ofInt IEEEFloat.Spec.ofInt
  rw [IEEEFloat.Core.policy_finite_fst rfl]
  have := IEEEFloat.Core.pack_normalize (f := IEEEFloat.Format.binary32) n 0 false
  rw [show ((n : Rat) * 2 ^ (0 : Int)) = (n : Rat) by simp] at this
  exact this.symm

theorem F64.of_int_bits (b : BitVec 32) :
    (Float.of_int (Integers.Int.ofFin b.toFin)).bits = X86Float.F64.ofInt32 b := by
  show BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024) .mode_NE
        (Integers.Int.signed (Integers.Int.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits64, iz_int_signed]
  exact (lib_ofInt_f64 _).symm

theorem F64.of_intu_bits (b : BitVec 32) :
    (Float.of_intu (Integers.Int.ofFin b.toFin)).bits = X86Float.F64.ofUInt32 b := by
  show BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024) .mode_NE
        (Integers.Int.unsigned (Integers.Int.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits64, iz_int_unsigned]
  exact (lib_ofInt_f64 _).symm

theorem F64.of_long_bits (b : BitVec 64) :
    (Float.of_long (Integers.Int64.ofFin b.toFin)).bits = X86Float.F64.ofInt64 b := by
  show BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024) .mode_NE
        (Integers.Int64.signed (Integers.Int64.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits64, iz_long_signed]
  exact (lib_ofInt_f64 _).symm

theorem F64.of_longu_bits (b : BitVec 64) :
    (Float.of_longu (Integers.Int64.ofFin b.toFin)).bits = X86Float.F64.ofUInt64 b := by
  show BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024) .mode_NE
        (Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits64, iz_long_unsigned]
  exact (lib_ofInt_f64 _).symm

theorem F32.of_int_bits (b : BitVec 32) :
    (Float32.of_int (Integers.Int.ofFin b.toFin)).bits = X86Float.F32.ofInt32 b := by
  show BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128) .mode_NE
        (Integers.Int.signed (Integers.Int.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits32, iz_int_signed]
  exact (lib_ofInt_f32 _).symm

theorem F32.of_intu_bits (b : BitVec 32) :
    (Float32.of_intu (Integers.Int.ofFin b.toFin)).bits = X86Float.F32.ofUInt32 b := by
  show BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128) .mode_NE
        (Integers.Int.unsigned (Integers.Int.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits32, iz_int_unsigned]
  exact (lib_ofInt_f32 _).symm

theorem F32.of_long_bits (b : BitVec 64) :
    (Float32.of_long (Integers.Int64.ofFin b.toFin)).bits = X86Float.F32.ofInt64 b := by
  show BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128) .mode_NE
        (Integers.Int64.signed (Integers.Int64.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits32, iz_long_signed]
  exact (lib_ofInt_f32 _).symm

theorem F32.of_longu_bits (b : BitVec 64) :
    (Float32.of_longu (Integers.Int64.ofFin b.toFin)).bits = X86Float.F32.ofUInt64 b := by
  show BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128) .mode_NE
        (Integers.Int64.unsigned (Integers.Int64.ofFin b.toFin)) .Z0 false))) = _
  rw [normalize_bits32, iz_long_unsigned]
  exact (lib_ofInt_f32 _).symm

/-! ## `of_single` (`cvtss2sd`) and `to_single` (`cvtsd2ss`) -/

theorem of_single_eq (f : float32) :
    Float.of_single f = if isNaN32' f then
        mkNaN64' (f.bits.toNat / 2 ^ 31 % 2 == 1)
          (quiet_nan_64_payload (Float.expand_nan_payload (PArith.BinPos.Pos.of_nat (f.bits.toNat % 2 ^ 23))))
      else match view32 f.bits.toNat with
      | .B754_finite s mt e =>
        (⟨BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
          (Binary.binary_normalize (prec := zN 53) (emax := zN 1024)
            (certificate := Binary.binary64_normalize_certificate_proof) .mode_NE
            (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (.Zpos mt)) e s)))⟩ : float)
      | _ => ⟨Float.Model.UnpackedFloat.pack C64 (Float.Model.UnpackedFloat.unpack C32 f.bits)⟩ := by
  rw [← decode32_view]
  unfold Float.of_single
  by_cases h : isNaN32' f
  · rw [ite_eq_left h]
    show (if isNaN32' f then _ else _) = _
    rw [ite_eq_left h]
    unfold Float.of_single_nan
    show (if isNaN32' f then _ else _) = _
    rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    show (if isNaN32' f then _ else _) = _
    rw [ite_eq_right h]; rfl

theorem fin_of_single (s : Bool) (be m : Nat) (h0 : ¬ (be = 0 ∧ m = 0)) :
    BitVec.ofNat 64 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b64
      (Binary.binary_normalize (prec := zN 53) (emax := zN 1024)
        (certificate := Binary.binary64_normalize_certificate_proof) .mode_NE
        (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (.Zpos (posOfNat (sig32 be m))))
        (zOfInt (((max be 1 : Nat) : Int) - 150)) s))) =
      (IEEEFloat.Spec.finite Format.binary64 .nearestEven (Value.finite s be m : Value Format.binary32).rat s).1 := by
  rw [normalize_bits64, ← sgn_eq, iz_cond_Zopp, intOfZ_zOfInt, posToNat_posOfNat (sig32_pos h0)]
  have := IEEEFloat.Core.pack_normalize (f := Format.binary64)
    (if s then -(sig32 be m : Int) else sig32 be m) (((max be 1 : Nat) : Int) - 150) s
  refine this.trans ?_
  congr 2
  rw [rat_finite32]
  have hq : (((max be 1 : Nat) : Int) - 150) = ((max be 1 - 1 : Nat) : Int) + (-149) := by omega
  rw [hq, Rat.zpow_add (by decide), Rat.zpow_natCast]
  unfold iv32 nv32
  cases s <;> simp [sig32, Rat.mul_assoc, Rat.intCast_natCast, Rat.neg_mul]

theorem shr_or (m : Nat) : ((m ||| 2 ^ 51) / 2 ^ 29 ||| 2 ^ 22) % 2 ^ 23 = (m % 2 ^ 52) / 2 ^ 29 ||| 2 ^ 22 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  have e1 : i + 29 < 52 ↔ i < 23 := by omega
  have e2 : (51 = i + 29) ↔ i = 22 := by omega
  have e3 : (22 = i) ↔ i = 22 := by omega
  by_cases h1 : i < 23 <;> by_cases h2 : i = 22 <;> simp [h1, h2, e1, e2, e3]
theorem shl_or (m : Nat) (h : m < 2 ^ 23) : (m * 2 ^ 29 ||| 2 ^ 51) % 2 ^ 52 = m * 2 ^ 29 ||| 2 ^ 51 := by
  apply Nat.mod_eq_of_lt
  exact Nat.or_lt_two_pow (by rw [show 52 = 23 + 29 from rfl, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide)

theorem lib_toF64_fin (a : BitVec 32) {s : Bool} {be m : Nat}
    (h : decode (f := Format.binary32) a = .finite s be m) :
    X86Float.F32.toF64 a =
      (IEEEFloat.Spec.finite Format.binary64 .nearestEven (Value.finite s be m : Value Format.binary32).rat s).1 := by
  unfold X86Float.F32.toF64 X86Float.F32.toF64With X86Float.Spec.convert IEEEFloat.Spec.convert
  simp only [IEEEFloat.Policy.unpack1]
  rw [show X86Float.x86Policy.convertHook .nearestEven Format.binary32 Format.binary64 a = none from rfl,
    show X86Float.x86Policy.flushInput Format.binary32 = none from rfl]
  simp only [h]
  exact IEEEFloat.Core.policy_finite_fst rfl _ _ _

theorem lib_toF64_nan (a : BitVec 32) (he : a.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1) (hm : a.toNat % 2 ^ 23 ≠ 0) :
    X86Float.F32.toF64 a = BitVec.ofNat 64 ((if a.toNat / 2 ^ 31 % 2 == 1 then 2 ^ 63 else 0) +
      (2 ^ 11 - 1) * 2 ^ 52 + (a.toNat % 2 ^ 23 * 2 ^ 29 ||| 2 ^ 51)) := by
  have hd : decode (f := Format.binary32) a = .nan (a.toNat / 2 ^ 31 % 2 == 1) (a.toNat % 2 ^ 23) := by
    unfold decode
    rw [bexp32, frac32, sign32, maxBExp32, ite_eq_left he, ite_eq_right hm]
  unfold X86Float.F32.toF64 X86Float.F32.toF64With X86Float.Spec.convert IEEEFloat.Spec.convert
  simp only [IEEEFloat.Policy.unpack1]
  rw [show X86Float.x86Policy.convertHook .nearestEven Format.binary32 Format.binary64 a = none from rfl,
    show X86Float.x86Policy.flushInput Format.binary32 = none from rfl]
  simp only [hd]
  show (X86Float.NaN.convert Format.binary32 Format.binary64 a).1 = _
  unfold X86Float.NaN.convert
  simp only [frac32, sign32, encode, IEEEFloat.Bits.ofFields]
  have h1 : Format.binary64.fracBits = 52 := rfl
  have h2 : Format.binary32.fracBits = 23 := rfl
  have h3 : Format.binary64.e = 11 := rfl
  have h4 : Format.binary64.maxBExp = 2 ^ 11 - 1 := rfl
  have h5 : Value.quietBit Format.binary64 = 2 ^ 51 := rfl
  have h6 : Format.binary64.width = 64 := rfl
  simp only [h1, h2, h3, h4, h5]
  rfl

theorem F64.of_single_bits (f : float32) : (Float.of_single f).bits = X86Float.F32.toF64 f.bits := by
  have hlt := f.bits.isLt
  by_cases hN : isNaN32' f
  · rw [of_single_eq, ite_eq_left hN]
    have hN' := hN
    unfold isNaN32' at hN'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hN'
    rw [lib_toF64_nan _ hN'.1 hN'.2]
    unfold mkNaN64' quiet_nan_64_payload Float.expand_nan_payload
    have hm0 : 0 < f.bits.toNat % 2 ^ 23 := Nat.pos_of_ne_zero hN'.2
    have hmlt : f.bits.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
    show BitVec.ofNat 64 (_ + _ + posToNat (posOfNat ((posToNat (posOfNat (posToNat (posOfNat
      (f.bits.toNat % 2 ^ 23)) * 2 ^ 29)) ||| 2 ^ 51) % 2 ^ 52)) % 2 ^ 52) = _
    have hq : 0 < (f.bits.toNat % 2 ^ 23 * 2 ^ 29 ||| 2 ^ 51) % 2 ^ 52 := by
      rw [shl_or _ hmlt]; exact Nat.lt_of_lt_of_le (by decide) Nat.right_le_or
    rw [posToNat_posOfNat hm0, posToNat_posOfNat (Nat.mul_pos hm0 (by decide)), posToNat_posOfNat hq,
      shl_or _ hmlt, shl_or _ hmlt]
  · have hN' := hN
    unfold isNaN32' at hN'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hN'
    by_cases hsp : (f.bits.toNat / 2 ^ 23 % 2 ^ 8 = 0 ∧ f.bits.toNat % 2 ^ 23 = 0) ∨
        f.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1
    · -- signed zeros and infinities: four words
      obtain ⟨b⟩ := f
      have hn : b.toNat = 0 ∨ b.toNat = 2 ^ 31 ∨ b.toNat = 255 * 2 ^ 23 ∨ b.toNat = 2 ^ 31 + 255 * 2 ^ 23 := by
        simp only at hN' hsp hlt; omega
      rcases hn with hn | hn | hn | hn <;>
      · rw [show b = BitVec.ofNat 32 b.toNat from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]), hn]
        decide +kernel
    · rw [of_single_eq, ite_eq_right hN, view32_eq hlt, mkF32_fin (by omega) (by omega)]
      refine (fin_of_single _ _ _ (by omega)).trans (lib_toF64_fin _ ?_).symm
      unfold decode
      rw [bexp32, frac32, sign32, maxBExp32, ite_eq_right (by omega)]

theorem to_single_eq (f : float) :
    Float.to_single f = if isNaN64' f then
        mkNaN32' (f.bits.toNat / 2 ^ 63 % 2 == 1)
          (quiet_nan_32_payload (Float.reduce_nan_payload (PArith.BinPos.Pos.of_nat (f.bits.toNat % 2 ^ 52))))
      else match view64 f.bits.toNat with
      | .B754_finite s mt e =>
        (⟨BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
          (Binary.binary_normalize (prec := zN 24) (emax := zN 128)
            (certificate := Binary.binary32_normalize_certificate_proof) .mode_NE
            (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (.Zpos mt)) e s)))⟩ : float32)
      | _ => ⟨Float.Model.UnpackedFloat.pack C32 (Float.Model.UnpackedFloat.unpack C64 f.bits)⟩ := by
  rw [← decode64_view]
  unfold Float.to_single
  by_cases h : isNaN64' f
  · rw [ite_eq_left h]
    show (if isNaN64' f then _ else _) = _
    rw [ite_eq_left h]
    unfold Float.to_single_nan
    show (if isNaN64' f then _ else _) = _
    rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    show (if isNaN64' f then _ else _) = _
    rw [ite_eq_right h]; rfl

theorem fin_to_single (s : Bool) (be m : Nat) (h0 : ¬ (be = 0 ∧ m = 0)) :
    BitVec.ofNat 32 (ZArith.BinInt.Z.to_nat (Bits.bits_of_b32
      (Binary.binary_normalize (prec := zN 24) (emax := zN 128)
        (certificate := Binary.binary32_normalize_certificate_proof) .mode_NE
        (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (.Zpos (posOfNat (sig64 be m))))
        (zOfInt (((max be 1 : Nat) : Int) - 1075)) s))) =
      (IEEEFloat.Spec.finite Format.binary32 .nearestEven (Value.finite s be m : Value Format.binary64).rat s).1 := by
  rw [normalize_bits32, ← sgn_eq, iz_cond_Zopp, intOfZ_zOfInt, posToNat_posOfNat (sig64_pos h0)]
  have := IEEEFloat.Core.pack_normalize (f := Format.binary32)
    (if s then -(sig64 be m : Int) else sig64 be m) (((max be 1 : Nat) : Int) - 1075) s
  refine this.trans ?_
  congr 2
  rw [rat_finite64]
  have hq : (((max be 1 : Nat) : Int) - 1075) = ((max be 1 - 1 : Nat) : Int) + (-1074) := by omega
  rw [hq, Rat.zpow_add (by decide), Rat.zpow_natCast]
  unfold iv64 nv64
  cases s <;> simp [sig64, Rat.mul_assoc, Rat.intCast_natCast, Rat.neg_mul]

theorem lib_toF32_fin (a : BitVec 64) {s : Bool} {be m : Nat}
    (h : decode (f := Format.binary64) a = .finite s be m) :
    X86Float.F64.toF32 a =
      (IEEEFloat.Spec.finite Format.binary32 .nearestEven (Value.finite s be m : Value Format.binary64).rat s).1 := by
  unfold X86Float.F64.toF32 X86Float.F64.toF32With X86Float.Spec.convert IEEEFloat.Spec.convert
  simp only [IEEEFloat.Policy.unpack1]
  rw [show X86Float.x86Policy.convertHook .nearestEven Format.binary64 Format.binary32 a = none from rfl,
    show X86Float.x86Policy.flushInput Format.binary64 = none from rfl]
  simp only [h]
  exact IEEEFloat.Core.policy_finite_fst rfl _ _ _

theorem lib_toF32_nan (a : BitVec 64) (he : a.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1) (hm : a.toNat % 2 ^ 52 ≠ 0) :
    X86Float.F64.toF32 a = BitVec.ofNat 32 ((if a.toNat / 2 ^ 63 % 2 == 1 then 2 ^ 31 else 0) +
      (2 ^ 8 - 1) * 2 ^ 23 + (a.toNat % 2 ^ 52 / 2 ^ 29 ||| 2 ^ 22)) := by
  have hd : decode (f := Format.binary64) a = .nan (a.toNat / 2 ^ 63 % 2 == 1) (a.toNat % 2 ^ 52) := by
    unfold decode
    rw [bexp64, frac64, sign64, maxBExp64, ite_eq_left he, ite_eq_right hm]
  unfold X86Float.F64.toF32 X86Float.F64.toF32With X86Float.Spec.convert IEEEFloat.Spec.convert
  simp only [IEEEFloat.Policy.unpack1]
  rw [show X86Float.x86Policy.convertHook .nearestEven Format.binary64 Format.binary32 a = none from rfl,
    show X86Float.x86Policy.flushInput Format.binary64 = none from rfl]
  simp only [hd]
  show (X86Float.NaN.convert Format.binary64 Format.binary32 a).1 = _
  unfold X86Float.NaN.convert
  simp only [frac64, sign64, encode, IEEEFloat.Bits.ofFields]
  have h1 : Format.binary64.fracBits = 52 := rfl
  have h2 : Format.binary32.fracBits = 23 := rfl
  have h3 : Format.binary32.e = 8 := rfl
  have h4 : Format.binary32.maxBExp = 2 ^ 8 - 1 := rfl
  have h5 : Value.quietBit Format.binary32 = 2 ^ 22 := rfl
  simp only [h1, h2, h3, h4, h5]
  rfl

theorem F64.to_single_bits (f : float) : (Float.to_single f).bits = X86Float.F64.toF32 f.bits := by
  have hlt := f.bits.isLt
  by_cases hN : isNaN64' f
  · rw [to_single_eq, ite_eq_left hN]
    have hN' := hN
    unfold isNaN64' at hN'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hN'
    rw [lib_toF32_nan _ hN'.1 hN'.2]
    unfold mkNaN32' quiet_nan_32_payload Float.reduce_nan_payload quiet_nan_64_payload
    have hm0 : 0 < f.bits.toNat % 2 ^ 52 := Nat.pos_of_ne_zero hN'.2
    have hmlt : f.bits.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    have hor : f.bits.toNat % 2 ^ 52 ||| 2 ^ 51 < 2 ^ 52 := Nat.or_lt_two_pow hmlt (by decide)
    have hq1 : 0 < (f.bits.toNat % 2 ^ 52 ||| 2 ^ 51) % 2 ^ 52 := by
      rw [Nat.mod_eq_of_lt hor]; exact Nat.lt_of_lt_of_le (by decide) Nat.right_le_or
    have hq2 : 0 < (f.bits.toNat % 2 ^ 52 ||| 2 ^ 51) / 2 ^ 29 :=
      Nat.div_pos (Nat.le_trans (by decide) Nat.right_le_or) (by decide)
    have hq3 : 0 < ((f.bits.toNat % 2 ^ 52 ||| 2 ^ 51) / 2 ^ 29 ||| 2 ^ 22) % 2 ^ 23 := by
      rw [shr_or]; exact Nat.lt_of_lt_of_le (by decide) Nat.right_le_or
    show BitVec.ofNat 32 (_ + _ + posToNat (posOfNat ((posToNat (posOfNat (posToNat (posOfNat
      ((posToNat (posOfNat (f.bits.toNat % 2 ^ 52)) ||| 2 ^ 51) % 2 ^ 52)) / 2 ^ 29)) ||| 2 ^ 22) % 2 ^ 23)) % 2 ^ 23) = _
    rw [posToNat_posOfNat hm0, posToNat_posOfNat hq1, Nat.mod_eq_of_lt hor, posToNat_posOfNat hq2,
      posToNat_posOfNat hq3, shr_or, Nat.mod_mod]
    have hlt2 : (f.bits.toNat % 2 ^ 52 / 2 ^ 29 ||| 2 ^ 22) < 2 ^ 23 :=
      Nat.or_lt_two_pow (Nat.div_lt_of_lt_mul (by omega)) (by decide)
    rw [Nat.mod_eq_of_lt hlt2]
  · have hN' := hN
    unfold isNaN64' at hN'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hN'
    by_cases hsp : (f.bits.toNat / 2 ^ 52 % 2 ^ 11 = 0 ∧ f.bits.toNat % 2 ^ 52 = 0) ∨
        f.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1
    · -- signed zeros and infinities: four words
      obtain ⟨b⟩ := f
      have hn : b.toNat = 0 ∨ b.toNat = 2 ^ 63 ∨ b.toNat = 2047 * 2 ^ 52 ∨
          b.toNat = 2 ^ 63 + 2047 * 2 ^ 52 := by
        simp only at hN' hsp hlt; omega
      rcases hn with hn | hn | hn | hn <;>
      · rw [show b = BitVec.ofNat 64 b.toNat from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]), hn]
        decide +kernel
    · rw [to_single_eq, ite_eq_right hN, view64_eq hlt, mkF64_fin (by omega) (by omega)]
      refine (fin_to_single _ _ _ (by omega)).trans (lib_toF32_fin _ ?_).symm
      unfold decode
      rw [bexp64, frac64, sign64, maxBExp64, ite_eq_right (by omega)]

end CompCert4Lean.Lib.Floats.Bridge
