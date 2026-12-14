/-
SPDX-License-Identifier: MIT

Flocq's rounding, as translated in `CompCert4Lean/Flocq`, against Lean core's
software float model (`Float.Model.UnpackedFloat`).

Round to nearest even: `BinarySingleNaN.binary_round` packs like
`UnpackedFloat.round`, and `Binary.binary_normalize` like
`UnpackedFloat.normalize` (`normalize_eq`), for any Flocq format `(prec, emax)`
and core format of the same shape (`Matches`).  The two algorithms are the
same shift-and-round: Flocq's `shr_1` on a `shr_record` is core's
`shiftRightOne` on an `ExtendedMantissa` (`rel_shr1`), Flocq's `fexp` is
core's `targetExponent`, and Flocq's location-based `choice_mode` is core's
`roundToNearestEven`.  The only difference is overflow, which Flocq reports
as an infinity and core leaves to `pack`.

`bits_eq` shows that Flocq's `bits_of_binary_float` of a valid non-NaN float
is core's `pack`; `bits_normalize` combines the two.

Not imported by the compiler library.
-/
import CompCert4Lean.Flocq.IEEE754.Binary
import CompCert4Lean.Flocq.IEEE754.Bits

namespace CompCert4Lean.Flocq.IEEE754.CoreModel
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (ExtendedMantissa Accuracy)

abbrev ZZ := CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z
local notation "iz" => intOfZ
abbrev SR := CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_record
abbrev SF := CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.spec_float
open CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat (shr_1 shr iter_pos)

theorem posToNat_succ (p : positive) :
    posToNat (PArith.BinPos.Pos.succ p) = posToNat p + 1 := by
  induction p with
  | xH => rfl
  | xI p ih => show 2 * posToNat (PArith.BinPos.Pos.succ p) = _; rw [ih]; show _ = 2 * posToNat p + 1 + 1; omega
  | xO p => rfl

theorem digits2_pos_eq (p : positive) :
    posToNat (CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos p) =
      (posToNat p).log2 + 1 := by
  induction p with
  | xH => rfl
  | xI p ih =>
    show posToNat (PArith.BinPos.Pos.succ (CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos p)) = _
    rw [posToNat_succ, ih]
    show _ = (2 * posToNat p + 1).log2 + 1
    have hp := posToNat_positive p
    rw [show (2 * posToNat p + 1).log2 = (2 * posToNat p).log2 by
      rw [Nat.log2_eq_iff (by omega)]
      have h1 := Nat.log2_self_le (show 2 * posToNat p ≠ 0 by omega)
      have h2 := Nat.lt_log2_self (n := 2 * posToNat p)
      have : (2 * posToNat p).log2 ≠ 0 := by rw [Nat.log2_two_mul (by omega)]; omega
      constructor
      · omega
      · rw [Nat.log2_two_mul (by omega)] at h2 ⊢
        rw [Nat.pow_succ] at h2 ⊢
        have : 2 ^ (posToNat p).log2 * 2 ^ 1 ≥ 2 := by
          have := Nat.two_pow_pos (posToNat p).log2; rw [Nat.pow_one]; omega
        rw [Nat.pow_succ] at *
        omega]
    rw [Nat.log2_two_mul (by omega)]
  | xO p ih =>
    show posToNat (PArith.BinPos.Pos.succ (CompCert4Lean.Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos p)) = _
    rw [posToNat_succ, ih]
    show _ = (2 * posToNat p).log2 + 1
    rw [Nat.log2_two_mul (by have := posToNat_positive p; omega)]


theorem leb_iz' (a b : ZZ) : ZArith.BinInt.Z.leb a b = decide (iz a ≤ iz b) := by
  unfold ZArith.BinInt.Z.leb; split <;> simp_all

theorem iz_sub' (a b : ZZ) : iz (ZArith.BinInt.Z.sub a b) = iz a - iz b := intOfZ_zOfInt _

theorem zOfInt_nat_pos {k : Nat} (hk : 0 < k) : zOfInt (k : Int) = Zpos (posOfNat k) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem iz_zpos (p : positive) : iz (Zpos p) = posToNat p := rfl

theorem z_ext' {a : ZZ} (h : iz a = ((0 : Nat) : Int)) : a = .Z0 := by
  have := congrArg zOfInt h; rw [zOfInt_intOfZ] at this; exact this

/-! ## Shifting with round and sticky bits -/

/-- A Flocq shift record and a core extended mantissa that agree. -/
def Rel (r : SR) (em : ExtendedMantissa) : Prop :=
  iz r.shr_m = em.mantissa ∧ r.shr_r = em.roundBit ∧ r.shr_s = em.stickyBit

theorem rel_shr1 {r : SR} {em : ExtendedMantissa} (h : Rel r em) :
    Rel (shr_1 r) em.shiftRightOne := by
  rcases r with ⟨m, rb, sb⟩
  rcases h with ⟨hm, hr, hs⟩
  simp only at hm hr hs
  subst hr hs
  rcases m with _ | p | p
  · refine ⟨?_, ?_, rfl⟩
    · show (0 : Int) = (em.mantissa / 2 : Nat); have : em.mantissa = 0 := by
        have : (0 : Int) = em.mantissa := hm
        omega
      rw [this]; rfl
    · show false = (em.mantissa % 2 != 0); have : em.mantissa = 0 := by
        have : (0 : Int) = em.mantissa := hm
        omega
      rw [this]; rfl
  · have hm' : em.mantissa = posToNat p := by
      have : ((posToNat p : Nat) : Int) = em.mantissa := hm
      omega
    rcases p with _ | q | q
    · refine ⟨?_, ?_, rfl⟩
      · show (0 : Int) = ((em.mantissa / 2 : Nat) : Int); rw [hm']; rfl
      · show true = (em.mantissa % 2 != 0); rw [hm']; rfl
    · refine ⟨?_, ?_, rfl⟩
      · show ((posToNat q : Nat) : Int) = ((em.mantissa / 2 : Nat) : Int); rw [hm']
        show _ = (((2 * posToNat q + 1) / 2 : Nat) : Int); omega
      · show true = (em.mantissa % 2 != 0); rw [hm']
        show _ = ((2 * posToNat q + 1) % 2 != 0); rw [show (2 * posToNat q + 1) % 2 = 1 by omega]; rfl
    · refine ⟨?_, ?_, rfl⟩
      · show ((posToNat q : Nat) : Int) = ((em.mantissa / 2 : Nat) : Int); rw [hm']
        show _ = (((2 * posToNat q) / 2 : Nat) : Int); omega
      · show false = (em.mantissa % 2 != 0); rw [hm']
        show _ = ((2 * posToNat q) % 2 != 0); rw [show (2 * posToNat q) % 2 = 0 by omega]; rfl
  · have : -((posToNat p : Nat) : Int) = em.mantissa := hm
    have := posToNat_positive p
    omega

theorem repeat_comm {α : Type} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f n (f a) = f (Nat.repeat f n a) := by
  induction n with
  | zero => rfl
  | succ n ih => show f (Nat.repeat f n (f a)) = f (f (Nat.repeat f n a)); rw [ih]

theorem rel_iter {r : SR} {em : ExtendedMantissa} (h : Rel r em) (n : Nat) :
    Rel (Flocq.Core.Zaux.iter_nat shr_1 n r) (em >>> n) := by
  induction n generalizing r em with
  | zero => exact h
  | succ n ih =>
    show Rel (Flocq.Core.Zaux.iter_nat shr_1 n (shr_1 r)) (Nat.repeat ExtendedMantissa.shiftRightOne (n + 1) em)
    have := ih (rel_shr1 h)
    show Rel _ (ExtendedMantissa.shiftRightOne (Nat.repeat ExtendedMantissa.shiftRightOne n em))
    rw [← repeat_comm ExtendedMantissa.shiftRightOne n em]; exact this

/-- Flocq's `shr`, for any amount: a nonpositive amount does nothing. -/
theorem shr_eq (r : SR) (e n : ZZ) :
    shr r e n = (Flocq.Core.Zaux.iter_nat shr_1 (iz n).toNat r, zOfInt (iz e + (iz n).toNat)) := by
  rcases n with _ | p | p
  · show (r, e) = (r, zOfInt (iz e + (((0 : Int).toNat : Nat) : Int)))
    rw [show (((0 : Int).toNat : Nat) : Int) = 0 from rfl, Int.add_zero, zOfInt_intOfZ]
  · refine (BinarySingleNaN.shr_nat r e (Zpos p) (by show (0 : Int) ≤ _; exact Int.natCast_nonneg _)).trans ?_
    rfl
  · rw [show (iz (Zneg p)).toNat = 0 by show (-((posToNat p : Nat) : Int)).toNat = 0; omega]
    show (r, e) = (r, zOfInt (iz e + ((0 : Nat) : Int)))
    rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero, zOfInt_intOfZ]


theorem shift_mantissa (em : ExtendedMantissa) (n : Nat) : (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => show em.mantissa = em.mantissa / 1; omega
  | succ n ih =>
    show (ExtendedMantissa.shiftRightOne (Nat.repeat ExtendedMantissa.shiftRightOne n em)).mantissa = _
    show (Nat.repeat ExtendedMantissa.shiftRightOne n em).mantissa / 2 = _
    have : (Nat.repeat ExtendedMantissa.shiftRightOne n em).mantissa = em.mantissa / 2 ^ n := ih
    rw [this, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-! ## Exponents -/

abbrev fexp := Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.fexp

theorem iz_fexp (prec emax e : ZZ) :
    iz (fexp prec emax e) = max (iz e - iz prec) (3 - iz emax - iz prec) := by
  show iz (if iz (ZArith.BinInt.Z.sub e prec) ≤ iz (ZArith.BinInt.Z.sub (ZArith.BinInt.Z.sub (Zpos (.xI .xH)) emax) prec)
    then ZArith.BinInt.Z.sub (ZArith.BinInt.Z.sub (Zpos (.xI .xH)) emax) prec else ZArith.BinInt.Z.sub e prec) = _
  have h1 : iz (ZArith.BinInt.Z.sub e prec) = iz e - iz prec := intOfZ_zOfInt _
  have h2 : iz (ZArith.BinInt.Z.sub (ZArith.BinInt.Z.sub (Zpos (.xI .xH)) emax) prec) = 3 - iz emax - iz prec := by
    show iz (zOfInt (iz (zOfInt (3 - iz emax)) - iz prec)) = _
    rw [intOfZ_zOfInt, intOfZ_zOfInt]
  rw [h1, h2]
  split <;> rename_i h <;> rw [h1, h2] at * <;> omega

section
variable (S : Float.Model.Format) (prec emax : ZZ)

/-- The Flocq format `(prec, emax)` is the core format `S`. -/
structure Matches : Prop where
  prec_eq : iz prec = S.mantissaBits
  emax_eq : iz emax = 2 ^ (S.exponentBits - 1)

variable {S prec emax}

theorem Matches.emin_eq (h : Matches S prec emax) : S.minExponent = 3 - iz emax - iz prec := by
  rw [h.prec_eq, h.emax_eq]; unfold Float.Model.Format.minExponent; push_cast; omega

theorem fexp_eq (h : Matches S prec emax) (m : Nat) (e : Int) :
    iz (fexp prec emax (zOfInt ((m.log2 + 1 : Nat) + e))) =
      S.targetExponent (Float.Model.totalExponent m e) := by
  rw [iz_fexp, intOfZ_zOfInt]
  unfold Float.Model.Format.targetExponent Float.Model.totalExponent
  rw [h.emin_eq, h.prec_eq]; push_cast; omega

theorem zdigits_add (p : positive) (e : ZZ) :
    Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zadd
      (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.Zdigits2 (Zpos p)) e =
      zOfInt (((posToNat p).log2 + 1 : Nat) + iz e) := by
  show zOfInt (iz (Zpos (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos p)) + iz e) = _
  rw [iz_zpos, digits2_pos_eq]

/-- One shift stage (`shr_fexp` with an exact location) of a positive
mantissa is core's `shiftToTargetExponent`. -/
theorem stage (h : Matches S prec emax) (p : positive) (e : ZZ) :
    Rel (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_fexp prec emax (Zpos p) e .loc_Exact).1
        (UnpackedFloat.shiftToTargetExponent S (posToNat p) (iz e) .exact).1 ∧
      iz (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_fexp prec emax (Zpos p) e .loc_Exact).2 =
        (UnpackedFloat.shiftToTargetExponent S (posToNat p) (iz e) .exact).2 := by
  unfold Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_fexp
  rw [shr_eq, zdigits_add]
  have hn : iz (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zsub
      (fexp prec emax (zOfInt (((posToNat p).log2 + 1 : Nat) + iz e))) e) =
      S.targetExponent (Float.Model.totalExponent (posToNat p) (iz e)) - iz e := by
    show iz (zOfInt (iz (fexp prec emax _) - iz e)) = _
    rw [intOfZ_zOfInt, fexp_eq h]
  rw [hn]
  unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
  refine ⟨rel_iter ⟨iz_zpos p, rfl, rfl⟩ _, ?_⟩
  exact intOfZ_zOfInt _

theorem stage_zero (e : ZZ) :
    (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_fexp prec emax .Z0 e .loc_Exact).1.shr_m = .Z0 := by
  unfold Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shr_fexp
  rw [shr_eq]
  have := rel_iter (show Rel ⟨.Z0, false, false⟩ ⟨0, false, false⟩ from ⟨rfl, rfl, rfl⟩)
    (iz (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zsub
      (fexp prec emax (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zadd
        (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.Zdigits2 .Z0) e)) e)).toNat
  have h0 := this.1
  rw [shift_mantissa, Nat.zero_div] at h0
  exact z_ext' h0

/-- Round to nearest even on a shift record is core's `roundedMantissa`. -/
theorem choice_NE {r : SR} {em : ExtendedMantissa} (hr : Rel r em) (sx : Bool) :
    iz (BinarySingleNaN.choice_mode .mode_NE sx r.shr_m
      (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.loc_of_shr_record r)) = em.roundedMantissa := by
  rcases r with ⟨m, rb, sb⟩
  rcases em with ⟨n, rb', sb'⟩
  rcases hr with ⟨hm, hr, hs⟩
  simp only at hm hr hs
  subst hr hs
  have hev : Flocq.Core.Zaux.Zeven m = decide (n % 2 = 0) := by
    show decide (Int.natAbs (iz m) % 2 = 0) = _
    rw [hm]; rfl
  cases rb <;> cases sb <;>
    simp only [BinarySingleNaN.choice_mode, Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.loc_of_shr_record,
      Flocq.Calc.Round.cond_incr, Flocq.Calc.Round.round_N, ExtendedMantissa.roundedMantissa,
      ExtendedMantissa.accuracy, Accuracy.roundToNearestEven, hev] <;> (try exact hm)
  · by_cases h2 : n % 2 = 0
    · simp only [h2, decide_true, Bool.not_true, ite_false, Bool.false_eq_true]; rw [hm]; omega
    · simp only [h2, decide_false, Bool.not_false, ite_true]
      show iz (zOfInt (iz m + 1)) = _; rw [intOfZ_zOfInt, hm]; push_cast; omega
  · show iz (zOfInt (iz m + 1)) = _; rw [intOfZ_zOfInt, hm]; push_cast; rfl

end

/-! ## The rounding itself -/

/-- Core's sign of a Flocq sign bit. -/
def sg : Bool → UnpackedFloat.Sign
  | true => .negative
  | false => .positive

/-- A Flocq `spec_float` as a core unpacked float. -/
def toU : SF → UnpackedFloat
  | .S754_zero s => .zero (sg s)
  | .S754_infinity s => .infinity (sg s)
  | .S754_nan => .notANumber
  | .S754_finite s m e => .finite (sg s) (posToNat m) (iz e) (posToNat_positive m)

section
variable {S : Float.Model.Format} {prec emax : ZZ}

/-- A core finite float whose exponent is above Flocq's `emax - prec` packs
to an infinity. -/
theorem pack_overflow (h : Matches S prec emax) (s : UnpackedFloat.Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (he : iz emax - iz prec < e) :
    UnpackedFloat.pack S (.finite s m e hm) = UnpackedFloat.pack S (.infinity s) := by
  have hp := h.prec_eq
  have hx := h.emax_eq
  have heb := S.he
  have h2 : 2 ^ S.exponentBits = 2 * 2 ^ (S.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hb : S.exponentBias = 2 ^ (S.exponentBits - 1) - 1 := rfl
  have hmb : S.mantissaBits = 1 + S.mantissaBitsWithoutImplicit := rfl
  have hpos := Nat.two_pow_pos (S.exponentBits - 1)
  unfold UnpackedFloat.pack
  simp only []
  rw [ite_eq_left ?_]
  · rw [hb]
    have : ((2 ^ (S.exponentBits - 1) : Nat) : Int) = iz emax := by rw [hx]; push_cast; rfl
    omega

theorem stage' (h : Matches S prec emax) (p : positive) (e : ZZ) :
    ∃ r e', BinarySingleNaN.shr_fexp0 prec emax (Zpos p) e .loc_Exact = (r, e') ∧
      Rel r (UnpackedFloat.shiftToTargetExponent S (posToNat p) (iz e) .exact).1 ∧
      iz e' = (UnpackedFloat.shiftToTargetExponent S (posToNat p) (iz e) .exact).2 :=
  ⟨_, _, rfl, stage h p e⟩

/-- Flocq's `binary_round_aux` in round to nearest even, from an exact
location, packs like core's `roundWithAccuracy`. -/
theorem round_aux_eq (h : Matches S prec emax) (sx : Bool) (mz : positive) (ez : ZZ) :
    UnpackedFloat.pack S (toU (BinarySingleNaN.binary_round_aux (prec := prec) (emax := emax)
      .mode_NE sx (Zpos mz) ez .loc_Exact)) =
      UnpackedFloat.pack S (UnpackedFloat.roundWithAccuracy S (sg sx) (posToNat mz) (iz ez) .exact) := by
  obtain ⟨r1, e1, hA, h1r, h1e⟩ := stage' h mz ez
  unfold BinarySingleNaN.binary_round_aux BinarySingleNaN.shr_fexp UnpackedFloat.roundWithAccuracy
  simp only [hA]
  generalize UnpackedFloat.shiftToTargetExponent S (posToNat mz) (iz ez) .exact = C at h1r h1e ⊢
  rcases C with ⟨em1, ce1⟩
  simp only at h1r h1e ⊢
  have hc := choice_NE h1r sx
  generalize BinarySingleNaN.choice_mode .mode_NE sx r1.shr_m
    (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.loc_of_shr_record r1) = m1 at hc ⊢
  generalize em1.roundedMantissa = k at hc ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm := z_ext' hc
    subst hm
    have hz := stage_zero (prec := prec) (emax := emax) e1
    have : (UnpackedFloat.shiftToTargetExponent S 0 ce1 .exact).1.mantissa = 0 := by
      unfold UnpackedFloat.shiftToTargetExponent UnpackedFloat.shiftToExponent
      simp only; rw [shift_mantissa]; exact Nat.zero_div _
    simp only [hz, this]; rfl
  · have hm1 : m1 = Zpos (posOfNat k) := by
      rw [← zOfInt_nat_pos hk, ← hc, zOfInt_intOfZ]
    subst hm1
    obtain ⟨r2, e2, hB, h2r, h2e⟩ := stage' h (posOfNat k) e1
    rw [posToNat_posOfNat hk, h1e] at h2r h2e
    simp only [hB]
    generalize UnpackedFloat.shiftToTargetExponent S k ce1 .exact = C at h2r h2e ⊢
    rcases C with ⟨em2, ce2⟩
    simp only at h2r h2e ⊢
    obtain ⟨h2m, -, -⟩ := h2r
    rcases Nat.eq_zero_or_pos em2.mantissa with h0 | hpos
    · rw [h0] at h2m
      have := z_ext' h2m
      simp only [this, h0]; rfl
    · have hq : r2.shr_m = Zpos (posOfNat em2.mantissa) := by
        rw [← zOfInt_nat_pos hpos, ← h2m, zOfInt_intOfZ]
      simp only [hq, dite_eq_right (show ¬ em2.mantissa = 0 by omega)]
      unfold BinarySingleNaN.binary_fit_aux
      by_cases hle : iz e2 ≤ iz emax - iz prec
      · rw [ite_eq_left (by
          show ZArith.BinInt.Z.leb e2 (ZArith.BinInt.Z.sub emax prec) = true
          rw [leb_iz', iz_sub']; exact decide_eq_true hle)]
        show UnpackedFloat.pack S (.finite (sg sx) (posToNat (posOfNat em2.mantissa)) (iz e2) _) = _
        congr 1
        simp only [posToNat_posOfNat hpos, h2e]
      · rw [ite_eq_right (by
          show ¬ ZArith.BinInt.Z.leb e2 (ZArith.BinInt.Z.sub emax prec) = true
          rw [leb_iz', iz_sub']; simpa using hle)]
        rw [pack_overflow h _ _ _ _ (by omega)]
        rfl


theorem shl_align_eq (mx : positive) (ex t : ZZ) :
    ∃ mz ez, BinarySingleNaN.shl_align mx ex t = (mz, ez) ∧
      posToNat mz = posToNat mx <<< (iz ex - iz t).toNat ∧ iz ez = iz ex - (iz ex - iz t).toNat := by
  have hd : iz (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zsub t ex) = iz t - iz ex := intOfZ_zOfInt _
  unfold BinarySingleNaN.shl_align Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.shl_align
  generalize Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zsub t ex = d at hd ⊢
  rcases d with _ | p | p
  · refine ⟨mx, ex, rfl, ?_, ?_⟩
    · have : (iz ex - iz t).toNat = 0 := by have : (0 : Int) = iz t - iz ex := hd; omega
      rw [this]; rfl
    · have : (0 : Int) = iz t - iz ex := hd; omega
  · have hp := posToNat_positive p
    have : ((posToNat p : Nat) : Int) = iz t - iz ex := hd
    refine ⟨mx, ex, rfl, ?_, ?_⟩
    · rw [show (iz ex - iz t).toNat = 0 by omega]; rfl
    · omega
  · have hp := posToNat_positive p
    have h' : -((posToNat p : Nat) : Int) = iz t - iz ex := hd
    refine ⟨_, _, rfl, ?_, ?_⟩
    · show posToNat (posOfNat (posToNat mx * 2 ^ posToNat p)) = _
      rw [posToNat_posOfNat (Nat.mul_pos (posToNat_positive mx) (Nat.two_pow_pos _)),
        Nat.shiftLeft_eq, show (iz ex - iz t).toNat = posToNat p by omega]
    · omega

/-- **Flocq's `binary_round` in round to nearest even packs like core's
`UnpackedFloat.round`.** -/
theorem round_eq (h : Matches S prec emax) (sx : Bool) (mx : positive) (ex : ZZ) :
    UnpackedFloat.pack S (toU (BinarySingleNaN.binary_round (prec := prec) (emax := emax)
      .mode_NE sx mx ex)) =
      UnpackedFloat.pack S (UnpackedFloat.round S (sg sx) (posToNat mx) (iz ex)) := by
  unfold BinarySingleNaN.binary_round BinarySingleNaN.shl_align_fexp
  have ht : iz (BinarySingleNaN.fexp0 prec emax
      (BinarySingleNaN.Zadd (Zpos (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos mx)) ex)) =
      S.targetExponent (Float.Model.totalExponent (posToNat mx) (iz ex)) := by
    rw [← fexp_eq h]
    congr 2
    show zOfInt (iz (Zpos _) + iz ex) = _
    rw [iz_zpos, digits2_pos_eq]
  obtain ⟨mz, ez, hs, hmz, hez⟩ := shl_align_eq mx ex (BinarySingleNaN.fexp0 prec emax
      (BinarySingleNaN.Zadd (Zpos (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos mx)) ex))
  simp only [hs]
  rw [round_aux_eq h, hmz, hez, ht]
  rfl


end

/-- A Flocq `binary_float` (with NaN payloads) as a core unpacked float. -/
def toUB {prec emax : ZZ} : Binary.binary_float prec emax → UnpackedFloat
  | .B754_zero s => .zero (sg s)
  | .B754_infinity s => .infinity (sg s)
  | .B754_nan _ _ => .notANumber
  | .B754_finite s m e => .finite (sg s) (posToNat m) (iz e) (posToNat_positive m)

theorem toUB_BSN2B' {prec emax : ZZ} (r : SF) (h) :
    toUB (Binary.BSN2B' (prec := prec) (emax := emax) (BinarySingleNaN.SF2B (prec := prec) (emax := emax) r) h) =
      toU r := by
  rcases r with s | s | _ | ⟨s, m, e⟩
  · rfl
  · rfl
  · exact nomatch h
  · rfl

section
variable {S : Float.Model.Format} {prec emax : ZZ}

/-- **Flocq's `binary_normalize` in round to nearest even packs like core's
`UnpackedFloat.normalize`**, for any integer mantissa and exponent. -/
theorem normalize_eq (h : Matches S prec emax) [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] [Binary.BinaryNormalizeCertificate prec emax]
    (x e : ZZ) (zs : Bool) :
    UnpackedFloat.pack S (toUB (Binary.binary_normalize (prec := prec) (emax := emax) .mode_NE x e zs)) =
      UnpackedFloat.pack S (UnpackedFloat.normalize S (iz x) (iz e) (sg zs)) := by
  unfold Binary.binary_normalize BinarySingleNaN.binary_normalize UnpackedFloat.normalize
  rcases x with _ | p | p
  · rfl
  · have hp := posToNat_positive p
    rw [show compare (iz (Zpos p)) 0 = .gt from Int.compare_eq_gt.mpr (by show (0 : Int) < (posToNat p : Nat); omega)]
    simp only []
    exact (congrArg (UnpackedFloat.pack S) (toUB_BSN2B' _ _)).trans (round_eq h false p e)
  · have hp := posToNat_positive p
    rw [show compare (iz (Zneg p)) 0 = .lt from Int.compare_eq_lt.mpr (by show -((posToNat p : Nat) : Int) < 0; omega)]
    simp only []
    refine (congrArg (UnpackedFloat.pack S) (toUB_BSN2B' _ _)).trans ?_
    rw [round_eq h]
    show _ = UnpackedFloat.pack S (UnpackedFloat.round S .negative (-(-((posToNat p : Nat) : Int))).toNat _)
    rw [Int.neg_neg]; rfl

end


/-! ## Encodings -/

theorem eqb_iz' (a b : ZZ) : ZArith.Zbool.Zeq_bool a b = decide (iz a = iz b) := by
  unfold ZArith.Zbool.Zeq_bool
  rw [decide_eq_decide]; exact ⟨fun h => h ▸ rfl, fun h => intOfZ_injective h⟩

theorem iz_pow2 (n : ZZ) (hn : 0 ≤ iz n) :
    iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) n) = 2 ^ (iz n).toNat := by
  unfold ZArith.BinInt.Z.pow
  rw [ite_eq_right (by omega), intOfZ_zOfInt]; rfl

theorem iz_join (mw ew : ZZ) (hmw : 0 ≤ iz mw) (hew : 0 ≤ iz ew) (s : Bool) (m e : ZZ) :
    iz (Bits.join_bits mw ew s m e) =
      ((if s then 2 ^ (iz ew).toNat else 0) + iz e) * 2 ^ (iz mw).toNat + iz m := by
  unfold Bits.join_bits
  show iz (zOfInt (iz (ZArith.BinInt.Z.shiftl _ mw) + iz m)) = _
  rw [intOfZ_zOfInt]
  unfold ZArith.BinInt.Z.shiftl
  rw [ite_eq_left hmw, intOfZ_zOfInt]
  show iz (zOfInt (iz (if s then ZArith.BinInt.Z.pow (Zpos (.xO .xH)) ew else .Z0) + iz e)) * _ + _ = _
  rw [intOfZ_zOfInt]
  congr 2
  · cases s
    · rfl
    · show iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) ew) + _ = _
      rw [iz_pow2 _ hew]; simp

theorem pack_toNat (S : Float.Model.Format) (s : UnpackedFloat.Sign) (E : BitVec S.exponentBits)
    (M : BitVec S.mantissaBitsWithoutImplicit) :
    (UnpackedFloat.packComponents S s E M).toNat =
      ((if s = .negative then 2 ^ S.exponentBits else 0) + E.toNat) * 2 ^ S.mantissaBitsWithoutImplicit +
        M.toNat := by
  unfold UnpackedFloat.packComponents
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add]
  cases s
  · simp [UnpackedFloat.Sign.toBitVec, Nat.add_mul]
  · simp [UnpackedFloat.Sign.toBitVec]

theorem sg_neg (s : Bool) : (sg s = .negative) = (s = true) := by cases s <;> simp [sg]

/-- **Flocq's encoding of a valid non-NaN `binary_float` is core's `pack`.** -/
theorem bits_eq (S : Float.Model.Format) (mw ew : ZZ) (hmw : iz mw = S.mantissaBitsWithoutImplicit)
    (hew : iz ew = S.exponentBits)
    (x : Binary.binary_float (Bits.prec mw) (Bits.emax ew)) (hx : Binary.BinaryFloatCertificate x)
    (hn : ∀ s pl, x ≠ .B754_nan s pl) :
    iz (Bits.bits_of_binary_float mw ew x) = ((UnpackedFloat.pack S (toUB x)).toNat : Int) := by
  have hmw0 : 0 ≤ iz mw := by rw [hmw]; exact Int.natCast_nonneg _
  have hew0 : 0 ≤ iz ew := by rw [hew]; exact Int.natCast_nonneg _
  have hmwn : (iz mw).toNat = S.mantissaBitsWithoutImplicit := by omega
  have hewn : (iz ew).toNat = S.exponentBits := by omega
  have heb := S.he
  have hP : iz (Bits.prec mw) = S.mantissaBitsWithoutImplicit + 1 := by
    show iz (zOfInt (iz mw + 1)) = _; rw [intOfZ_zOfInt, hmw]
  have hE : iz (Bits.emax ew) = 2 ^ (S.exponentBits - 1) := by
    show iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) (zOfInt (iz ew - 1))) = _
    rw [iz_pow2 _ (by rw [intOfZ_zOfInt]; omega), intOfZ_zOfInt]
    rw [show (iz ew - 1).toNat = S.exponentBits - 1 by omega]
  have hEmin : iz (Bits.emin mw ew) = 3 - 2 ^ (S.exponentBits - 1) - (S.mantissaBitsWithoutImplicit + 1) := by
    show iz (zOfInt (iz (zOfInt (3 - iz (Bits.emax ew))) - iz (Bits.prec mw))) = _
    rw [intOfZ_zOfInt, intOfZ_zOfInt, hE, hP]
  have h2 : 2 ^ S.exponentBits = 2 * 2 ^ (S.exponentBits - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hbias : S.exponentBias = 2 ^ (S.exponentBits - 1) - 1 := rfl
  have hq := Nat.two_pow_pos (S.exponentBits - 1)
  rcases x with s | s | ⟨s, pl⟩ | ⟨s, m, e⟩
  · show iz (Bits.join_bits mw ew s Bits.Z0 Bits.Z0) = _
    rw [iz_join _ _ hmw0 hew0]
    show _ = ((UnpackedFloat.packComponents S (sg s) 0 0).toNat : Int)
    rw [pack_toNat, hmwn, hewn, show iz Bits.Z0 = 0 from rfl]
    cases s <;> simp [sg]
  · show iz (Bits.join_bits mw ew s Bits.Z0 (Bits.Zsub (Bits.Zpower Bits.Ztwo ew) Bits.Zone)) = _
    rw [iz_join _ _ hmw0 hew0]
    show _ = ((UnpackedFloat.packComponents S (sg s) (-1#_) 0).toNat : Int)
    rw [pack_toNat, hmwn, hewn]
    have h1 : iz (Bits.Zsub (Bits.Zpower Bits.Ztwo ew) Bits.Zone) = 2 ^ S.exponentBits - 1 := by
      show iz (zOfInt (iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) ew) - 1)) = _
      rw [intOfZ_zOfInt, iz_pow2 _ hew0, hewn]
    rw [h1]
    have : (-1#S.exponentBits).toNat = 2 ^ S.exponentBits - 1 := by
      rw [BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
    rw [this, show iz Bits.Z0 = 0 from rfl]
    have : 1 ≤ 2 ^ S.exponentBits := Nat.one_le_two_pow
    cases s <;> simp [sg, Int.ofNat_sub this]
  · exact absurd rfl (hn s pl)
  · -- validity: canonical exponent, and not above `emax - prec`
    change (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.canonical_mantissa _ _ m e &&
      ZArith.BinInt.Z.leb e (ZArith.BinInt.Z.sub (Bits.emax ew) (Bits.prec mw))) = true at hx
    rw [Bool.and_eq_true] at hx
    obtain ⟨hc, hle⟩ := hx
    unfold Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.canonical_mantissa at hc
    rw [eqb_iz', decide_eq_true_eq, iz_fexp] at hc
    rw [leb_iz', decide_eq_true_eq, iz_sub', hE, hP] at hle
    have hd : iz (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zadd
        (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zpos
          (Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.digits2_pos m)) e) =
        ((posToNat m).log2 + 1 : Nat) + iz e := by
      show iz (zOfInt (iz (Zpos _) + iz e)) = _
      rw [intOfZ_zOfInt, iz_zpos, digits2_pos_eq]
    rw [hd, hE, hP] at hc
    have hM := posToNat_positive m
    have hL1 := Nat.log2_self_le (show posToNat m ≠ 0 by omega)
    have hL2 := Nat.lt_log2_self (n := posToNat m)
    have hmm : iz (Bits.Zsub (Zpos m) (Bits.Zpower Bits.Ztwo mw)) =
        (posToNat m : Int) - 2 ^ S.mantissaBitsWithoutImplicit := by
      show iz (zOfInt (iz (Zpos m) - iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) mw))) = _
      rw [intOfZ_zOfInt, iz_zpos, iz_pow2 _ hmw0, hmwn]
    show iz (if Bits.Zle_bool Bits.Z0 (Bits.Zsub (Zpos m) (Bits.Zpower Bits.Ztwo mw)) then
        Bits.join_bits mw ew s (Bits.Zsub (Zpos m) (Bits.Zpower Bits.Ztwo mw))
          (Bits.Zadd (Bits.Zsub e (Bits.emin mw ew)) Bits.Zone)
      else Bits.join_bits mw ew s (Zpos m) Bits.Z0) =
      ((UnpackedFloat.pack S (.finite (sg s) (posToNat m) (iz e) (posToNat_positive m))).toNat : Int)
    have hz0 : iz Bits.Z0 = 0 := rfl
    rw [show Bits.Zle_bool Bits.Z0 (Bits.Zsub (Zpos m) (Bits.Zpower Bits.Ztwo mw)) =
      decide ((2 ^ S.mantissaBitsWithoutImplicit : Int) ≤ posToNat m) by
        show ZArith.BinInt.Z.leb _ _ = _
        rw [leb_iz', hmm, hz0]; simp only [decide_eq_decide]; omega]
    have hexp : iz (Bits.Zadd (Bits.Zsub e (Bits.emin mw ew)) Bits.Zone) = iz e - iz (Bits.emin mw ew) + 1 := by
      show iz (zOfInt (iz (zOfInt (iz e - iz (Bits.emin mw ew))) + 1)) = _
      rw [intOfZ_zOfInt, intOfZ_zOfInt]
    unfold UnpackedFloat.pack
    simp only []
    have hmb : S.mantissaBits = 1 + S.mantissaBitsWithoutImplicit := rfl
    have hzm := iz_zpos m
    generalize posToNat m = M at *
    generalize hLv : M.log2 = L at *
    generalize hEv : iz e = E at *
    have hLle : L ≤ S.mantissaBitsWithoutImplicit := by omega
    have hEmin' : 3 - (2 : Int) ^ (S.exponentBits - 1) - (S.mantissaBitsWithoutImplicit + 1 : Int) ≤ E := by
      omega
    have hq' : ((2 ^ (S.exponentBits - 1) : Nat) : Int) = (2 : Int) ^ (S.exponentBits - 1) := by push_cast; rfl
    have hbiased : ((E + (S.exponentBias : Int) + (S.mantissaBitsWithoutImplicit : Int)).toNat : Int) =
        E + 2 ^ (S.exponentBits - 1) - 1 + S.mantissaBitsWithoutImplicit := by
      rw [hbias]; push_cast [Nat.one_le_two_pow]; omega
    have hninf : ¬ (2 ^ S.exponentBits ≤ (E + (S.exponentBias : Int) + (S.mantissaBitsWithoutImplicit : Int)).toNat + 1) := by
      have : ((2 ^ S.exponentBits : Nat) : Int) = 2 * (2 : Int) ^ (S.exponentBits - 1) := by
        rw [h2]; push_cast; rfl
      omega
    rw [ite_eq_right hninf]
    by_cases hn1 : L + 1 = S.mantissaBits
    · have hL : L = S.mantissaBitsWithoutImplicit := by omega
      subst hL
      have hd1 : decide ((2 : Int) ^ S.mantissaBitsWithoutImplicit ≤ (M : Int)) = true := decide_eq_true (by
        have : ((2 ^ S.mantissaBitsWithoutImplicit : Nat) : Int) = (2 : Int) ^ S.mantissaBitsWithoutImplicit := by
          push_cast; rfl
        omega)
      rw [ite_eq_left hn1, hd1, ite_eq_left rfl, iz_join _ _ hmw0 hew0, hexp, hmm,
        hEmin, pack_toNat, hmwn, hewn]
      have hbl : (E + (S.exponentBias : Int) + (S.mantissaBitsWithoutImplicit : Int)).toNat < 2 ^ S.exponentBits := by
        have : ((2 ^ S.exponentBits : Nat) : Int) = 2 * (2 : Int) ^ (S.exponentBits - 1) := by
          rw [h2]; push_cast; rfl
        omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbl,
        show M % 2 ^ S.mantissaBitsWithoutImplicit = M - 2 ^ S.mantissaBitsWithoutImplicit by
          rw [Nat.mod_eq_sub_mod hL1, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hL2; omega)]]
      have hsub : ((M - 2 ^ S.mantissaBitsWithoutImplicit : Nat) : Int) =
          (M : Int) - 2 ^ S.mantissaBitsWithoutImplicit := by
        rw [Int.ofNat_sub hL1]; push_cast; rfl
      cases s <;> simp only [sg, ite_true, ite_false, ite_true, ite_false, reduceCtorEq] <;> push_cast [hsub, hbiased] <;>
        (congr 2; omega)
    · have hL : L < S.mantissaBitsWithoutImplicit := by omega
      have hE : E = 3 - (2 : Int) ^ (S.exponentBits - 1) - (S.mantissaBitsWithoutImplicit + 1) := by omega
      have hMlt : M < 2 ^ S.mantissaBitsWithoutImplicit :=
        Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) hL)
      have hd1 : decide ((2 : Int) ^ S.mantissaBitsWithoutImplicit ≤ (M : Int)) = false := decide_eq_false (by
        have : ((2 ^ S.mantissaBitsWithoutImplicit : Nat) : Int) = (2 : Int) ^ S.mantissaBitsWithoutImplicit := by
          push_cast; rfl
        omega)
      rw [ite_eq_right hn1, hd1, ite_eq_right Bool.false_ne_true, iz_join _ _ hmw0 hew0, hzm, hz0,
        pack_toNat, hmwn, hewn]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hMlt]
      cases s <;> simp [sg]


theorem matches_bits (S : Float.Model.Format) (mw ew : ZZ) (hmw : iz mw = S.mantissaBitsWithoutImplicit)
    (hew : iz ew = S.exponentBits) : Matches S (Bits.prec mw) (Bits.emax ew) := by
  have heb := S.he
  constructor
  · show iz (zOfInt (iz mw + 1)) = _
    rw [intOfZ_zOfInt, hmw]; show _ = ((1 + _ : Nat) : Int); push_cast; omega
  · show iz (ZArith.BinInt.Z.pow (Zpos (.xO .xH)) (zOfInt (iz ew - 1))) = _
    rw [iz_pow2 _ (by rw [intOfZ_zOfInt]; omega), intOfZ_zOfInt]
    rw [show (iz ew - 1).toNat = S.exponentBits - 1 by omega]

theorem BSN2B'_ne_nan {prec emax : ZZ} (y : BinarySingleNaN.binary_float prec emax) (h) (s : Bool) (pl : positive) :
    Binary.BSN2B' y h ≠ .B754_nan s pl := by
  rcases y with _ | _ | _ | _
  · intro h'; cases h'
  · intro h'; cases h'
  · exact nomatch h
  · intro h'; cases h'

/-- **The encoding of Flocq's `binary_normalize` (round to nearest even) is
core's `pack` of `UnpackedFloat.normalize`**, for a Flocq format with
`mw` fraction bits and `ew` exponent bits and the core format `S` of the same
shape. -/
theorem bits_normalize (S : Float.Model.Format) (mw ew : ZZ) (hmw : iz mw = S.mantissaBitsWithoutImplicit)
    (hew : iz ew = S.exponentBits) [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 (Bits.prec mw)]
    [BinarySingleNaN.Prec_lt_emax (Bits.prec mw) (Bits.emax ew)]
    [Binary.BinaryNormalizeCertificate (Bits.prec mw) (Bits.emax ew)] (x e : ZZ) (zs : Bool) :
    BitVec.ofNat S.numBits (ZArith.BinInt.Z.to_nat (Bits.bits_of_binary_float mw ew
      (Binary.binary_normalize (prec := Bits.prec mw) (emax := Bits.emax ew) .mode_NE x e zs))) =
      UnpackedFloat.pack S (UnpackedFloat.normalize S (iz x) (iz e) (sg zs)) := by
  have hv := Binary.binary_normalize_result_obligation_proof (prec := Bits.prec mw) (emax := Bits.emax ew)
    .mode_NE x e zs
  have hb := bits_eq S mw ew hmw hew _ hv (fun s pl => BSN2B'_ne_nan _ _ s pl)
  rw [← normalize_eq (matches_bits S mw ew hmw hew)]
  show BitVec.ofNat S.numBits (iz _).toNat = _
  rw [hb, Int.toNat_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

end CompCert4Lean.Flocq.IEEE754.CoreModel
