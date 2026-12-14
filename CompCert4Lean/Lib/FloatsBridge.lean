/-
SPDX-License-Identifier: MIT

Bridge theorems: CompCert4Lean's `Lib/Floats` operations agree with
lean-hardware-float's `X86Float.F64` / `X86Float.F32` on raw bits.  This file
covers the operations that need no rounding: `neg`, `abs`, the comparisons,
`__builtin_fmin` / `__builtin_fmax`, and float to integer truncation.  The
rounding arithmetic (`add sub mul div sqrt`) is in `FloatsBridgeArith`.

Neither file is imported by the compiler library; `tests/floats/Main.lean`
imports both, so `lake build floatDiff` checks them.

Some lemmas here and in `FloatsBridgeArith` are general facts about the
library's specification, filed upstream as kim-em/lean-hardware-float#42.
Each local copy sits between a `### Local copy of kim-em/lean-hardware-float#42`
header and an `### end of local copy` marker, so it can be deleted (and its
uses pointed at the upstream name) once upstream has it.

The comparison proofs work field by field: a binary64 word is split into
sign, biased exponent and fraction, Flocq's decoding of the word and its
`Bcompare` are evaluated in integer terms, and so is the library's `cmp`
(whose finite values are integers times `2^-1074`, resp. `2^-149`).
-/
import CompCert4Lean.Lib.Floats
import CompCert4Lean.X86.Builtins1
import X86Float

namespace CompCert4Lean.Lib.Floats.Bridge
open CompCert4Lean.Lib.Floats
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754
open IEEEFloat (Format Value decode)

abbrev ZZ := CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z
local notation "iz" => intOfZ

theorem iz_ofNat (n : Nat) : iz (ZArith.BinInt.Z.of_nat n) = n := intOfZ_zOfInt _
theorem iz_add (a b : ZZ) : iz (ZArith.BinInt.Z.add a b) = iz a + iz b := intOfZ_zOfInt _
theorem iz_sub (a b : ZZ) : iz (ZArith.BinInt.Z.sub a b) = iz a - iz b := intOfZ_zOfInt _
theorem iz_mul (a b : ZZ) : iz (ZArith.BinInt.Z.mul a b) = iz a * iz b := intOfZ_zOfInt _
theorem iz_opp (a : ZZ) : iz (ZArith.BinInt.Z.opp a) = - iz a := intOfZ_zOfInt _
theorem iz_pow (a b : ZZ) (hb : 0 ≤ iz b) : iz (ZArith.BinInt.Z.pow a b) = iz a ^ (iz b).toNat := by
  unfold ZArith.BinInt.Z.pow
  rw [ite_eq_right (by omega), intOfZ_zOfInt]; rfl
theorem iz_mod (a b : ZZ) (hb : 0 < iz b) : iz (ZArith.BinInt.Z.modulo a b) = iz a % iz b := by
  unfold ZArith.BinInt.Z.modulo
  rw [intOfZ_zOfInt]
  show (if iz b = 0 then iz a else if 0 < iz b then Int.emod (iz a) (iz b) else _) = _
  rw [ite_eq_right (by omega), ite_eq_left hb]; rfl
theorem iz_div (a b : ZZ) (hb : 0 < iz b) : iz (ZArith.BinInt.Z.div a b) = iz a / iz b := by
  unfold ZArith.BinInt.Z.div
  rw [intOfZ_zOfInt]
  show (if iz b = 0 then 0 else if 0 < iz b then Int.ediv (iz a) (iz b) else _) = _
  rw [ite_eq_right (by omega), ite_eq_left hb]; rfl
theorem iz_zpos (p : positive) : iz (Zpos p) = posToNat p := rfl
theorem leb_iz (a b : ZZ) : ZArith.BinInt.Z.leb a b = decide (iz a ≤ iz b) := by
  unfold ZArith.BinInt.Z.leb; split <;> simp_all
theorem ltb_iz (a b : ZZ) : ZArith.BinInt.Z.ltb a b = decide (iz a < iz b) := by
  unfold ZArith.BinInt.Z.ltb; split <;> simp_all
theorem z_ext {a b : ZZ} (h : iz a = iz b) : a = b := intOfZ_injective h
theorem eqb_iz (a b : ZZ) : ZArith.Zbool.Zeq_bool a b = decide (iz a = iz b) := by
  unfold ZArith.Zbool.Zeq_bool
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false (fun e => h (intOfZ_injective e))]


theorem zOfInt_nat_pos {k : Nat} (hk : 0 < k) : zOfInt (k : Int) = Zpos (posOfNat k) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem zOfInt_zero : zOfInt (0 : Int) = .Z0 := rfl

/-! ## Sign operations -/

/-- `Float.neg` flips the sign bit, as `F64.neg` (`xorpd`) does, NaNs included. -/
theorem F64.neg_bits (x : float) : (Float.neg x).bits = X86Float.F64.neg x.bits := rfl

/-- `Float.abs` clears the sign bit, as `F64.abs` (`andpd`) does, NaNs included. -/
theorem F64.abs_bits (x : float) : (Float.abs x).bits = X86Float.F64.abs x.bits := by
  show x.bits &&& _ = x.bits &&& _
  congr 1

theorem F32.neg_bits (x : float32) : (Float32.neg x).bits = X86Float.F32.neg x.bits := rfl

theorem F32.abs_bits (x : float32) : (Float32.abs x).bits = X86Float.F32.abs x.bits := by
  show x.bits &&& _ = x.bits &&& _
  congr 1

/-! ## binary64 words, by fields -/

abbrev z52 : ZZ := ZArith.BinInt.Z.of_nat 52
abbrev z11 : ZZ := ZArith.BinInt.Z.of_nat 11

theorem z52_pos : Bits.Zlt Bits.Z0 z52 := by change (0 : Int) < 52; decide
theorem z11_pos : Bits.Zlt Bits.Z0 z11 := by change (0 : Int) < 11; decide
theorem z52_fmt : Bits.Zlt (Bits.prec z52) (Bits.emax z11) := by change (53 : Int) < 1024; decide

abbrev B64 := Binary.binary_float (Bits.prec z52) (Bits.emax z11)

/-- The `Flocq` value a binary64 word decodes to, by fields. -/
def view64 (n : Nat) : B64 :=
  let s := decide (2 ^ 63 ≤ n)
  let m : Nat := n % 2 ^ 52
  let e : Nat := n / 2 ^ 52 % 2 ^ 11
  if e = 0 then
    (if m = 0 then .B754_zero s else .B754_finite s (posOfNat m) (zOfInt (-1074)))
  else if e = 2 ^ 11 - 1 then
    (if m = 0 then .B754_infinity s else .B754_nan s (posOfNat m))
  else .B754_finite s (posOfNat (m + 2 ^ 52)) (zOfInt ((e : Int) - 1075))

theorem decode64_view (n : Nat) :
    Bits.binary_float_of_bits_unchecked z52 z11 z52_pos z11_pos z52_fmt (ZArith.BinInt.Z.of_nat n) =
      view64 n := by
  unfold Bits.binary_float_of_bits_unchecked Bits.binary_float_of_bits_aux Bits.split_bits
  have hmm : iz (Bits.Zpower Bits.Ztwo z52) = 2 ^ 52 := by decide
  have hem : iz (Bits.Zpower Bits.Ztwo z11) = 2 ^ 11 := by decide
  have hs : Bits.Zle_bool (Bits.Zmul (Bits.Zpower Bits.Ztwo z52) (Bits.Zpower Bits.Ztwo z11))
      (ZArith.BinInt.Z.of_nat n) = decide (2 ^ 63 ≤ n) := by
    show ZArith.BinInt.Z.leb (ZArith.BinInt.Z.mul _ _) _ = _
    rw [leb_iz, iz_mul, hmm, hem, iz_ofNat]; simp only [decide_eq_decide]; omega
  have hm : Bits.Zmod (ZArith.BinInt.Z.of_nat n) (Bits.Zpower Bits.Ztwo z52) =
      zOfInt ((n % 2 ^ 52 : Nat) : Int) := by
    apply z_ext; show iz (ZArith.BinInt.Z.modulo _ _) = _
    rw [iz_mod _ _ (by rw [hmm]; decide), hmm, iz_ofNat, intOfZ_zOfInt]; omega
  have he : Bits.Zmod (Bits.Zdiv (ZArith.BinInt.Z.of_nat n) (Bits.Zpower Bits.Ztwo z52))
      (Bits.Zpower Bits.Ztwo z11) = zOfInt ((n / 2 ^ 52 % 2 ^ 11 : Nat) : Int) := by
    apply z_ext
    show iz (ZArith.BinInt.Z.modulo (ZArith.BinInt.Z.div _ _) _) = _
    rw [iz_mod _ _ (by rw [hem]; decide), iz_div _ _ (by rw [hmm]; decide), hmm, hem, iz_ofNat,
      intOfZ_zOfInt]; omega
  simp only [hs, hm, he]
  unfold view64
  simp only []
  have hemin : Bits.emin z52 z11 = zOfInt (-1074) := by decide
  have hm2 : iz (Bits.Zpower Bits.Ztwo z52) = 2 ^ 52 := hmm
  generalize hmv : n % 2 ^ 52 = m at *
  generalize hev : n / 2 ^ 52 % 2 ^ 11 = e at *
  have hmlt : m < 2 ^ 52 := hmv ▸ Nat.mod_lt _ (by decide)
  have helt : e < 2 ^ 11 := hev ▸ Nat.mod_lt _ (by decide)
  have he0 : Bits.Zeq_bool (zOfInt (e : Int)) Bits.Z0 = decide (e = 0) := by
    show ZArith.Zbool.Zeq_bool _ _ = _
    rw [eqb_iz, intOfZ_zOfInt]; simp only [decide_eq_decide]; exact ⟨fun h => by
      have : ((e : Nat) : Int) = 0 := h
      omega, fun h => by subst h; rfl⟩
  have he1 : Bits.Zeq_bool (zOfInt (e : Int)) (Bits.Zsub (Bits.Zpower Bits.Ztwo z11) Bits.Zone) =
      decide (e = 2 ^ 11 - 1) := by
    show ZArith.Zbool.Zeq_bool _ (ZArith.BinInt.Z.sub _ _) = _
    rw [eqb_iz, intOfZ_zOfInt, iz_sub, hem]; simp only [decide_eq_decide]
    change ((e : Nat) : Int) = 2 ^ 11 - 1 ↔ _; omega
  rw [he0, he1, hemin]
  by_cases hz : e = 0
  · subst hz
    by_cases hm0 : m = 0
    · subst hm0; simp [Binary.FF2B_unchecked]; rfl
    · rw [zOfInt_nat_pos (Nat.pos_of_ne_zero hm0)]
      simp [hm0, Binary.FF2B_unchecked]
  · by_cases hx : e = 2 ^ 11 - 1
    · subst hx
      by_cases hm0 : m = 0
      · subst hm0; simp [Binary.FF2B_unchecked]; rfl
      · rw [zOfInt_nat_pos (Nat.pos_of_ne_zero hm0)]
        simp [hm0, Binary.FF2B_unchecked]
    · have ha : Bits.Zadd (zOfInt (m : Int)) (Bits.Zpower Bits.Ztwo z52) = Zpos (posOfNat (m + 2 ^ 52)) := by
        rw [← zOfInt_nat_pos (by omega)]; apply z_ext
        show iz (ZArith.BinInt.Z.add _ _) = _
        rw [iz_add, hm2, intOfZ_zOfInt, intOfZ_zOfInt]; omega
      have hx2 : Bits.Zsub (Bits.Zadd (zOfInt (e : Int)) (zOfInt (-1074))) Bits.Zone =
          zOfInt ((e : Int) - 1075) := by
        apply z_ext
        show iz (ZArith.BinInt.Z.sub (ZArith.BinInt.Z.add _ _) _) = _
        rw [iz_sub, iz_add, intOfZ_zOfInt, intOfZ_zOfInt, intOfZ_zOfInt]
        show (e : Int) + -1074 - 1 = _; omega
      rw [ha, hx2]
      simp [hz, hx, Binary.FF2B_unchecked]

/-- Significand times `2^(max be 1 - 1)`: a finite binary64 value is this
times `2^-1074`, with its sign. -/
def nv64 (be m : Nat) : Nat := (if be = 0 then m else 2 ^ 52 + m) * 2 ^ (max be 1 - 1)

def iv64 (s : Bool) (be m : Nat) : Int := if s then -(nv64 be m : Int) else (nv64 be m : Int)

theorem rat_finite64 (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value Format.binary64).rat = (iv64 s be m : Rat) * (2 : Rat) ^ (-1074 : Int) := by
  have hq : ((max be 1 : Nat) : Int) - (Format.binary64.bias : Int) - (Format.binary64.fracBits : Int)
      = ((max be 1 - 1 : Nat) : Int) + (-1074) := by
    have : Format.binary64.bias = 1023 := rfl
    have : Format.binary64.fracBits = 52 := rfl
    omega
  show Value.signRat s * ((if be = 0 then m else 2 ^ 52 + m : Nat) : Rat) * (2 : Rat) ^ (((max be 1 : Nat) : Int) - _ - _) = _
  rw [hq, Rat.zpow_add (by decide), Rat.zpow_natCast]
  unfold iv64 nv64
  cases s <;> simp [Value.signRat, Rat.mul_assoc, Rat.intCast_natCast, Rat.neg_mul]

/-! ## Comparison -/

/-- The value of a binary64 word, as far as comparisons see it. -/
inductive AV where
  | nan
  | inf (s : Bool)
  | fin (i : Int)

def av64 (n : Nat) : AV :=
  if n / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
    (if n % 2 ^ 52 = 0 then .inf (n / 2 ^ 63 % 2 == 1) else .nan)
  else .fin (iv64 (n / 2 ^ 63 % 2 == 1) (n / 2 ^ 52 % 2 ^ 11) (n % 2 ^ 52))

def cmpInt (i j : Int) : IEEEFloat.Spec.Cmp :=
  if i < j then .lt else if j < i then .gt else .eq

def cmpAV : AV → AV → IEEEFloat.Spec.Cmp
  | .nan, _ => .unordered
  | _, .nan => .unordered
  | .inf s, .inf t => if s = t then .eq else if s then .lt else .gt
  | .inf s, .fin _ => if s then .lt else .gt
  | .fin _, .inf t => if t then .gt else .lt
  | .fin i, .fin j => cmpInt i j

theorem rat_mul_pos_lt {a b c : Rat} (hc : 0 < c) : a * c < b * c ↔ a < b := Rat.mul_lt_mul_right hc

theorem bexp64 (a : BitVec 64) : IEEEFloat.Bits.bexp (f := X86Float.F64.fmt) a = a.toNat / 2 ^ 52 % 2 ^ 11 := rfl
theorem frac64 (a : BitVec 64) : IEEEFloat.Bits.frac (f := X86Float.F64.fmt) a = a.toNat % 2 ^ 52 := rfl
theorem sign64 (a : BitVec 64) : IEEEFloat.Bits.sign (f := X86Float.F64.fmt) a = (a.toNat / 2 ^ 63 % 2 == 1) := rfl
theorem maxBExp64 : X86Float.F64.fmt.maxBExp = 2 ^ 11 - 1 := rfl

/-! ### Local copy of kim-em/lean-hardware-float#42, item 3 (binary64)

`cmp` on finite encodings is the integer order of the signed magnitude.
Delete once upstream. -/

/-- The body of `IEEEFloat.Spec.cmp`, on decoded values. -/
def cmpVal {f : Format} (x y : Value f) : IEEEFloat.Spec.Cmp :=
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int × Rat :=
    match v with
    | .inf s => (if s then -1 else 1, 0)
    | v => (0, v.rat)
  let (kx, rx) := key x
  let (ky, ry) := key y
  if kx < ky then .lt else if ky < kx then .gt
  else if rx < ry then .lt else if ry < rx then .gt else .eq

def mkV64 (s : Bool) (be m : Nat) : Value Format.binary64 :=
  if be = 2 ^ 11 - 1 then (if m = 0 then .inf s else .nan s m) else .finite s be m

def avF64 (s : Bool) (be m : Nat) : AV :=
  if be = 2 ^ 11 - 1 then (if m = 0 then .inf s else .nan) else .fin (iv64 s be m)

theorem cmp_mkV64 (sa : Bool) (be1 m1 : Nat) (sb : Bool) (be2 m2 : Nat) :
    cmpVal (mkV64 sa be1 m1) (mkV64 sb be2 m2) = cmpAV (avF64 sa be1 m1) (avF64 sb be2 m2) := by
  have hc : (0 : Rat) < (2 : Rat) ^ (-1074 : Int) := Rat.zpow_pos (by decide)
  unfold cmpVal mkV64 avF64
  by_cases h1 : be1 = 2 ^ 11 - 1 <;>
  by_cases h2 : m1 = 0 <;>
  by_cases h3 : be2 = 2 ^ 11 - 1 <;>
  by_cases h4 : m2 = 0 <;>
  cases sa <;> cases sb <;>
  simp [h1, h2, h3, h4, Value.isNaN, cmpAV, rat_finite64, rat_mul_pos_lt hc, Rat.intCast_lt_intCast,
    cmpInt]

theorem lib_cmp64 (a b : BitVec 64) :
    X86Float.F64.cmp a b = cmpAV (av64 a.toNat) (av64 b.toNat) :=
  cmp_mkV64 _ _ _ _ _ _

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

/-- `Flocq`'s view of a binary64 word, by fields (`view64` of the word). -/
def mkF64 (s : Bool) (be m : Nat) : B64 :=
  if be = 0 then
    (if m = 0 then .B754_zero s else .B754_finite s (posOfNat m) (zOfInt (-1074)))
  else if be = 2 ^ 11 - 1 then
    (if m = 0 then .B754_infinity s else .B754_nan s (posOfNat m))
  else .B754_finite s (posOfNat (m + 2 ^ 52)) (zOfInt ((be : Int) - 1075))

abbrev RC := CompCert4Lean.Foundation.Numbers.Rocq.Coq.comparison

def toR : IEEEFloat.Spec.Cmp → Option RC
  | .lt => some .Lt
  | .eq => some .Eq
  | .gt => some .Gt
  | .unordered => none

def lexc (i j : Int) (a b : Nat) : RC :=
  if i < j then .Lt else if i = j then (if a < b then .Lt else if a = b then .Eq else .Gt) else .Gt

def oppR : RC → RC
  | .Lt => .Gt
  | .Eq => .Eq
  | .Gt => .Lt

theorem zcompare_eq (x y : ZZ) :
    ZArith.BinInt.Z.compare x y = if iz x < iz y then .Lt else if iz x = iz y then .Eq else .Gt := rfl

theorem pcompare_eq (p q : positive) :
    PArith.BinPos.Pos.compare_cont .Eq p q =
      if posToNat p < posToNat q then .Lt else if posToNat p = posToNat q then .Eq else .Gt := rfl

theorem sfc_fin (s1 : Bool) (p1 : positive) (e1 : ZZ) (s2 : Bool) (p2 : positive) (e2 : ZZ) :
    Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare (.S754_finite s1 p1 e1) (.S754_finite s2 p2 e2) =
      some (if s1 then (if s2 then oppR (lexc (iz e1) (iz e2) (posToNat p1) (posToNat p2)) else .Lt)
        else (if s2 then .Gt else lexc (iz e1) (iz e2) (posToNat p1) (posToNat p2))) := by
  unfold Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
  simp only [Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.zcompare,
    Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.posCompare, zcompare_eq, pcompare_eq]
  unfold lexc
  by_cases h1 : iz e1 < iz e2 <;> by_cases h2 : iz e1 = iz e2 <;>
  by_cases h3 : posToNat p1 < posToNat p2 <;> by_cases h4 : posToNat p1 = posToNat p2 <;>
  cases s1 <;> cases s2 <;> simp [h1, h2, h3, h4, oppR] <;> first | rfl | omega

def sig64 (be m : Nat) : Nat := if be = 0 then m else 2 ^ 52 + m

def cmpN (a b : Nat) : RC := if a < b then .Lt else if a = b then .Eq else .Gt

theorem nv64_eq (be m : Nat) : nv64 be m = sig64 be m * 2 ^ (max be 1 - 1) := rfl

theorem nv64_lt {be1 m1 be2 m2 : Nat} (hm1 : m1 < 2 ^ 52) (h : max be1 1 < max be2 1) :
    nv64 be1 m1 < nv64 be2 m2 := by
  rw [nv64_eq, nv64_eq]
  have hs1 : sig64 be1 m1 < 2 ^ 53 := by unfold sig64; split <;> omega
  have hs2 : 2 ^ 52 ≤ sig64 be2 m2 := by unfold sig64; split <;> omega
  calc sig64 be1 m1 * 2 ^ (max be1 1 - 1) < 2 ^ 53 * 2 ^ (max be1 1 - 1) :=
        Nat.mul_lt_mul_of_pos_right hs1 (Nat.two_pow_pos _)
    _ ≤ 2 ^ 52 * 2 ^ (max be2 1 - 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ sig64 be2 m2 * 2 ^ (max be2 1 - 1) := Nat.mul_le_mul_right _ hs2

theorem cmpN_nv64 {be1 m1 be2 m2 : Nat} (hm1 : m1 < 2 ^ 52) (hm2 : m2 < 2 ^ 52) :
    cmpN (nv64 be1 m1) (nv64 be2 m2) =
      lexc ((max be1 1 : Nat) : Int) ((max be2 1 : Nat) : Int) (sig64 be1 m1) (sig64 be2 m2) := by
  unfold cmpN lexc
  rcases Nat.lt_trichotomy (max be1 1) (max be2 1) with h | h | h
  · have := nv64_lt (m2 := m2) hm1 h
    rw [ite_eq_left this, ite_eq_left (show ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega)]
  · have hq : max be1 1 - 1 = max be2 1 - 1 := by omega
    rw [nv64_eq, nv64_eq, hq,
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega),
      ite_eq_left (show ((max be1 1 : Nat) : Int) = ((max be2 1 : Nat) : Int) by omega)]
    have hp := Nat.two_pow_pos (max be2 1 - 1)
    by_cases h1 : sig64 be1 m1 < sig64 be2 m2
    · rw [ite_eq_left h1, ite_eq_left (Nat.mul_lt_mul_of_pos_right h1 hp)]
    · by_cases h2 : sig64 be1 m1 = sig64 be2 m2
      · rw [h2]; simp
      · have h3 : sig64 be2 m2 < sig64 be1 m1 := by omega
        have h4 := Nat.mul_lt_mul_of_pos_right h3 hp
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Nat.not_lt.2 (Nat.le_of_lt h4)), ite_eq_right (Nat.ne_of_gt h4)]
  · have := nv64_lt (m2 := m1) hm2 h
    rw [ite_eq_right (Nat.not_lt.2 (Nat.le_of_lt this)), ite_eq_right (Nat.ne_of_gt this),
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega),
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) = ((max be2 1 : Nat) : Int) by omega)]

theorem lexc_shift (i j c : Int) (a b : Nat) : lexc (i - c) (j - c) a b = lexc i j a b := by
  unfold lexc
  by_cases h1 : i < j
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]
    by_cases h2 : i = j
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem sig64_pos {be m : Nat} (h : ¬ (be = 0 ∧ m = 0)) : 0 < sig64 be m := by
  unfold sig64; split <;> omega

theorem nv64_pos {be m : Nat} (h : ¬ (be = 0 ∧ m = 0)) : 0 < nv64 be m :=
  Nat.mul_pos (sig64_pos h) (Nat.two_pow_pos _)

theorem nv64_zero : nv64 0 0 = 0 := rfl

theorem toR_cmpInt_nat (a b : Nat) : toR (cmpInt (a : Int) (b : Int)) = some (cmpN a b) := by
  unfold cmpInt cmpN
  by_cases h1 : a < b
  · rw [ite_eq_left (by omega), ite_eq_left h1]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    by_cases h2 : a = b
    · subst h2; simp; rfl
    · rw [ite_eq_left (by omega), ite_eq_right h2]; rfl

theorem toR_cmpInt_neg (a b : Nat) : toR (cmpInt (-(a : Int)) (-(b : Int))) = some (oppR (cmpN a b)) := by
  unfold cmpInt cmpN
  by_cases h1 : a < b
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · subst h2; simp; rfl
    · rw [ite_eq_left (by omega), ite_eq_right h2]; rfl

theorem mkF64_fin {s : Bool} {be m : Nat} (h0 : ¬ (be = 0 ∧ m = 0)) (hb : be ≠ 2 ^ 11 - 1) :
    mkF64 s be m = .B754_finite s (posOfNat (sig64 be m)) (zOfInt (((max be 1 : Nat) : Int) - 1075)) := by
  unfold mkF64 sig64
  by_cases hb0 : be = 0
  · subst hb0
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]; rfl
  · rw [ite_eq_right hb0, ite_eq_right hb, ite_eq_right hb0, Nat.add_comm]
    congr 2; omega

theorem sfc_fin64 (s1 : Bool) (be1 m1 : Nat) (s2 : Bool) (be2 m2 : Nat)
    (hm1 : m1 < 2 ^ 52) (hm2 : m2 < 2 ^ 52) (h1 : ¬ (be1 = 0 ∧ m1 = 0)) (h2 : ¬ (be2 = 0 ∧ m2 = 0)) :
    Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
      (.S754_finite s1 (posOfNat (sig64 be1 m1)) (zOfInt (((max be1 1 : Nat) : Int) - 1075)))
      (.S754_finite s2 (posOfNat (sig64 be2 m2)) (zOfInt (((max be2 1 : Nat) : Int) - 1075))) =
      toR (cmpInt (iv64 s1 be1 m1) (iv64 s2 be2 m2)) := by
  rw [sfc_fin, intOfZ_zOfInt, intOfZ_zOfInt, posToNat_posOfNat (sig64_pos h1),
    posToNat_posOfNat (sig64_pos h2), lexc_shift, ← cmpN_nv64 hm1 hm2]
  have p1 := nv64_pos h1
  have p2 := nv64_pos h2
  unfold iv64
  cases s1 <;> cases s2 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact (toR_cmpInt_nat _ _).symm
  · unfold cmpInt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · unfold cmpInt; rw [ite_eq_left (by omega)]; rfl
  · exact (toR_cmpInt_neg _ _).symm

theorem avF64_fin {s : Bool} {be m : Nat} (hb : be ≠ 2 ^ 11 - 1) : avF64 s be m = .fin (iv64 s be m) := by
  unfold avF64; rw [ite_eq_right hb]

theorem mkF64_zero (s : Bool) : mkF64 s 0 0 = .B754_zero s := rfl
theorem mkF64_inf (s : Bool) : mkF64 s (2 ^ 11 - 1) 0 = .B754_infinity s := rfl
theorem mkF64_nan (s : Bool) {m : Nat} (hm : m ≠ 0) : mkF64 s (2 ^ 11 - 1) m = .B754_nan s (posOfNat m) := by
  unfold mkF64; rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hm]
theorem avF64_inf (s : Bool) : avF64 s (2 ^ 11 - 1) 0 = .inf s := rfl
theorem avF64_nan (s : Bool) {m : Nat} (hm : m ≠ 0) : avF64 s (2 ^ 11 - 1) m = .nan := by
  unfold avF64; rw [ite_eq_left rfl, ite_eq_right hm]

/-- The four shapes of a binary64 word. -/
theorem cls64 (be m : Nat) :
    (be = 2 ^ 11 - 1 ∧ m ≠ 0) ∨ (be = 2 ^ 11 - 1 ∧ m = 0) ∨ (be = 0 ∧ m = 0) ∨
      (¬ (be = 0 ∧ m = 0) ∧ be ≠ 2 ^ 11 - 1) := by
  by_cases h1 : be = 2 ^ 11 - 1 <;> by_cases h2 : m = 0 <;> by_cases h3 : be = 0 <;> simp_all

theorem bcompare_mkF64 (s1 : Bool) (be1 m1 : Nat) (s2 : Bool) (be2 m2 : Nat)
    (hm1 : m1 < 2 ^ 52) (hm2 : m2 < 2 ^ 52) :
    Binary.Bcompare (mkF64 s1 be1 m1) (mkF64 s2 be2 m2) =
      toR (cmpAV (avF64 s1 be1 m1) (avF64 s2 be2 m2)) := by
  unfold Binary.Bcompare BinarySingleNaN.Bcompare
  rcases cls64 be1 m1 with ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h1'⟩ <;>
  rcases cls64 be2 m2 with ⟨rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, h2'⟩ <;>
  (try rw [mkF64_nan s1 h1, avF64_nan s1 h1]) <;> (try rw [mkF64_nan s2 h2, avF64_nan s2 h2]) <;>
  (try rw [mkF64_fin (s := s1) h1 h1', avF64_fin (s := s1) h1']) <;>
  (try rw [mkF64_fin (s := s2) h2 h2', avF64_fin (s := s2) h2']) <;>
  simp only [mkF64_inf, mkF64_zero, avF64_inf, Binary.B2BSN, BinarySingleNaN.B2SF] <;>
  first
  | exact sfc_fin64 _ _ _ _ _ _ hm1 hm2 h1 h2
  | (have p1 := nv64_pos h1
     unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF64, iv64, nv64_zero, cmpInt, toR, p1,
       show ¬ ((nv64 be1 m1 : Nat) : Int) < 0 by omega])
  | (have p2 := nv64_pos h2
     unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF64, iv64, nv64_zero, cmpInt, toR, p2,
       show ¬ ((nv64 be2 m2 : Nat) : Int) < 0 by omega])
  | (unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF64, iv64, nv64_zero, cmpInt, toR])

theorem sign_decide64 {n : Nat} (h : n < 2 ^ 64) : decide (2 ^ 63 ≤ n) = (n / 2 ^ 63 % 2 == 1) := by
  by_cases h' : 2 ^ 63 ≤ n
  · rw [decide_eq_true h']
    have : n / 2 ^ 63 = 1 := by omega
    rw [this]; rfl
  · rw [decide_eq_false h']
    have : n / 2 ^ 63 = 0 := by omega
    rw [this]; rfl

theorem view64_eq {n : Nat} (h : n < 2 ^ 64) :
    view64 n = mkF64 (n / 2 ^ 63 % 2 == 1) (n / 2 ^ 52 % 2 ^ 11) (n % 2 ^ 52) := by
  rw [← sign_decide64 h]; rfl

theorem match_cmp_id (o : Option RC) :
    (match o with
      | none => none
      | some .Lt => some .Lt
      | some .Eq => some .Eq
      | some .Gt => some .Gt : Option RC) = o := by
  rcases o with _ | (_ | _ | _) <;> rfl

theorem compare_view64 (x y : float) :
    Float.compare x y = Binary.Bcompare (view64 x.bits.toNat) (view64 y.bits.toNat) := by
  rw [← decode64_view, ← decode64_view]
  exact match_cmp_id _

/-- **`Float.compare` is the x86 four-way comparison** (`ucomisd`), with
`none` for unordered. -/
theorem F64.compare_eq (x y : float) : Float.compare x y = toR (X86Float.F64.cmp x.bits y.bits) := by
  rw [compare_view64, view64_eq x.bits.isLt, view64_eq y.bits.isLt, bcompare_mkF64 _ _ _ _ _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), lib_cmp64]
  rfl

theorem F64.cmp_ceq (x y : float) : Float.cmp .Ceq x y = X86Float.F64.eq x.bits y.bits := by
  unfold Float.cmp; rw [F64.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.eq_iff (f := X86Float.F64.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F64.cmp _ _ = _
  cases X86Float.F64.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F64.cmp_cne (x y : float) : Float.cmp .Cne x y = !X86Float.F64.eq x.bits y.bits := by
  rw [← F64.cmp_ceq]; unfold Float.cmp
  rcases Float.compare x y with _ | (_ | _ | _) <;> rfl

theorem F64.cmp_clt (x y : float) : Float.cmp .Clt x y = X86Float.F64.lt x.bits y.bits := by
  unfold Float.cmp; rw [F64.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.lt_iff (f := X86Float.F64.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F64.cmp _ _ = _
  cases X86Float.F64.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F64.cmp_cle (x y : float) : Float.cmp .Cle x y = X86Float.F64.le x.bits y.bits := by
  unfold Float.cmp; rw [F64.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.le_iff (f := X86Float.F64.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F64.cmp _ _ = _ ∨ X86Float.F64.cmp _ _ = _
  cases X86Float.F64.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F64.cmp_cgt (x y : float) : Float.cmp .Cgt x y = X86Float.F64.lt y.bits x.bits := by
  unfold Float.cmp; rw [F64.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.lt_swap_iff (f := X86Float.F64.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F64.cmp _ _ = _
  cases X86Float.F64.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F64.cmp_cge (x y : float) : Float.cmp .Cge x y = X86Float.F64.le y.bits x.bits := by
  unfold Float.cmp; rw [F64.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.le_swap_iff (f := X86Float.F64.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F64.cmp _ _ = _ ∨ X86Float.F64.cmp _ _ = _
  cases X86Float.F64.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F64.ordered_eq (x y : float) : Float.ordered x y = !X86Float.F64.unordered x.bits y.bits := by
  unfold Float.ordered ordered_of_comparison; rw [F64.compare_eq]
  show _ = !((X86Float.F64.cmp x.bits y.bits) == .unordered)
  cases X86Float.F64.cmp x.bits y.bits <;> rfl

open CompCert4Lean.X86.Builtins1 CompCert4Lean.Common.Values in
/-- `__builtin_fmin` is `minsd` (the second operand on equal or unordered operands). -/
theorem F64.builtin_fmin (x y : float) :
    (platform_builtin_sem .BI_fmin).bs_sem [val.Vfloat x, val.Vfloat y] =
      some (val.Vfloat ⟨X86Float.F64.min x.bits y.bits⟩) := by
  show some (val.Vfloat (match Float.compare x y with
    | some .Lt => x
    | some .Eq | some .Gt | none => y)) = _
  rw [F64.compare_eq]
  show _ = some (val.Vfloat ⟨if X86Float.F64.cmp x.bits y.bits == .lt then x.bits else y.bits⟩)
  cases X86Float.F64.cmp x.bits y.bits <;> rfl

open CompCert4Lean.X86.Builtins1 CompCert4Lean.Common.Values in
/-- `__builtin_fmax` is `maxsd` (the second operand on equal or unordered operands). -/
theorem F64.builtin_fmax (x y : float) :
    (platform_builtin_sem .BI_fmax).bs_sem [val.Vfloat x, val.Vfloat y] =
      some (val.Vfloat ⟨X86Float.F64.max x.bits y.bits⟩) := by
  show some (val.Vfloat (match Float.compare x y with
    | some .Gt => x
    | some .Eq | some .Lt | none => y)) = _
  rw [F64.compare_eq]
  show _ = some (val.Vfloat ⟨if X86Float.F64.cmp x.bits y.bits == .gt then x.bits else y.bits⟩)
  cases X86Float.F64.cmp x.bits y.bits <;> rfl

/-! ## binary32 -/

abbrev z23 : ZZ := ZArith.BinInt.Z.of_nat 23
abbrev z8 : ZZ := ZArith.BinInt.Z.of_nat 8

theorem z23_pos : Bits.Zlt Bits.Z0 z23 := by change (0 : Int) < 23; decide
theorem z8_pos : Bits.Zlt Bits.Z0 z8 := by change (0 : Int) < 8; decide
theorem z23_fmt : Bits.Zlt (Bits.prec z23) (Bits.emax z8) := by change (24 : Int) < 128; decide

abbrev B32 := Binary.binary_float (Bits.prec z23) (Bits.emax z8)

/-- The `Flocq` value a binary32 word decodes to, by fields. -/
def view32 (n : Nat) : B32 :=
  let s := decide (2 ^ 31 ≤ n)
  let m : Nat := n % 2 ^ 23
  let e : Nat := n / 2 ^ 23 % 2 ^ 8
  if e = 0 then
    (if m = 0 then .B754_zero s else .B754_finite s (posOfNat m) (zOfInt (-149)))
  else if e = 2 ^ 8 - 1 then
    (if m = 0 then .B754_infinity s else .B754_nan s (posOfNat m))
  else .B754_finite s (posOfNat (m + 2 ^ 23)) (zOfInt ((e : Int) - 150))

theorem decode32_view (n : Nat) :
    Bits.binary_float_of_bits_unchecked z23 z8 z23_pos z8_pos z23_fmt (ZArith.BinInt.Z.of_nat n) =
      view32 n := by
  unfold Bits.binary_float_of_bits_unchecked Bits.binary_float_of_bits_aux Bits.split_bits
  have hmm : iz (Bits.Zpower Bits.Ztwo z23) = 2 ^ 23 := by decide
  have hem : iz (Bits.Zpower Bits.Ztwo z8) = 2 ^ 8 := by decide
  have hs : Bits.Zle_bool (Bits.Zmul (Bits.Zpower Bits.Ztwo z23) (Bits.Zpower Bits.Ztwo z8))
      (ZArith.BinInt.Z.of_nat n) = decide (2 ^ 31 ≤ n) := by
    show ZArith.BinInt.Z.leb (ZArith.BinInt.Z.mul _ _) _ = _
    rw [leb_iz, iz_mul, hmm, hem, iz_ofNat]; simp only [decide_eq_decide]; omega
  have hm : Bits.Zmod (ZArith.BinInt.Z.of_nat n) (Bits.Zpower Bits.Ztwo z23) =
      zOfInt ((n % 2 ^ 23 : Nat) : Int) := by
    apply z_ext; show iz (ZArith.BinInt.Z.modulo _ _) = _
    rw [iz_mod _ _ (by rw [hmm]; decide), hmm, iz_ofNat, intOfZ_zOfInt]; omega
  have he : Bits.Zmod (Bits.Zdiv (ZArith.BinInt.Z.of_nat n) (Bits.Zpower Bits.Ztwo z23))
      (Bits.Zpower Bits.Ztwo z8) = zOfInt ((n / 2 ^ 23 % 2 ^ 8 : Nat) : Int) := by
    apply z_ext
    show iz (ZArith.BinInt.Z.modulo (ZArith.BinInt.Z.div _ _) _) = _
    rw [iz_mod _ _ (by rw [hem]; decide), iz_div _ _ (by rw [hmm]; decide), hmm, hem, iz_ofNat,
      intOfZ_zOfInt]; omega
  simp only [hs, hm, he]
  unfold view32
  simp only []
  have hemin : Bits.emin z23 z8 = zOfInt (-149) := by decide
  have hm2 : iz (Bits.Zpower Bits.Ztwo z23) = 2 ^ 23 := hmm
  generalize hmv : n % 2 ^ 23 = m at *
  generalize hev : n / 2 ^ 23 % 2 ^ 8 = e at *
  have hmlt : m < 2 ^ 23 := hmv ▸ Nat.mod_lt _ (by decide)
  have helt : e < 2 ^ 8 := hev ▸ Nat.mod_lt _ (by decide)
  have he0 : Bits.Zeq_bool (zOfInt (e : Int)) Bits.Z0 = decide (e = 0) := by
    show ZArith.Zbool.Zeq_bool _ _ = _
    rw [eqb_iz, intOfZ_zOfInt]; simp only [decide_eq_decide]; exact ⟨fun h => by
      have : ((e : Nat) : Int) = 0 := h
      omega, fun h => by subst h; rfl⟩
  have he1 : Bits.Zeq_bool (zOfInt (e : Int)) (Bits.Zsub (Bits.Zpower Bits.Ztwo z8) Bits.Zone) =
      decide (e = 2 ^ 8 - 1) := by
    show ZArith.Zbool.Zeq_bool _ (ZArith.BinInt.Z.sub _ _) = _
    rw [eqb_iz, intOfZ_zOfInt, iz_sub, hem]; simp only [decide_eq_decide]
    change ((e : Nat) : Int) = 2 ^ 8 - 1 ↔ _; omega
  rw [he0, he1, hemin]
  by_cases hz : e = 0
  · subst hz
    by_cases hm0 : m = 0
    · subst hm0; simp [Binary.FF2B_unchecked]; rfl
    · rw [zOfInt_nat_pos (Nat.pos_of_ne_zero hm0)]
      simp [hm0, Binary.FF2B_unchecked]
  · by_cases hx : e = 2 ^ 8 - 1
    · subst hx
      by_cases hm0 : m = 0
      · subst hm0; simp [Binary.FF2B_unchecked]; rfl
      · rw [zOfInt_nat_pos (Nat.pos_of_ne_zero hm0)]
        simp [hm0, Binary.FF2B_unchecked]
    · have ha : Bits.Zadd (zOfInt (m : Int)) (Bits.Zpower Bits.Ztwo z23) = Zpos (posOfNat (m + 2 ^ 23)) := by
        rw [← zOfInt_nat_pos (by omega)]; apply z_ext
        show iz (ZArith.BinInt.Z.add _ _) = _
        rw [iz_add, hm2, intOfZ_zOfInt, intOfZ_zOfInt]; omega
      have hx2 : Bits.Zsub (Bits.Zadd (zOfInt (e : Int)) (zOfInt (-149))) Bits.Zone =
          zOfInt ((e : Int) - 150) := by
        apply z_ext
        show iz (ZArith.BinInt.Z.sub (ZArith.BinInt.Z.add _ _) _) = _
        rw [iz_sub, iz_add, intOfZ_zOfInt, intOfZ_zOfInt, intOfZ_zOfInt]
        show (e : Int) + -149 - 1 = _; omega
      rw [ha, hx2]
      simp [hz, hx, Binary.FF2B_unchecked]

/-- Significand times `2^(max be 1 - 1)`: a finite binary32 value is this
times `2^-149`, with its sign. -/
def nv32 (be m : Nat) : Nat := (if be = 0 then m else 2 ^ 23 + m) * 2 ^ (max be 1 - 1)

def iv32 (s : Bool) (be m : Nat) : Int := if s then -(nv32 be m : Int) else (nv32 be m : Int)

theorem rat_finite32 (s : Bool) (be m : Nat) :
    (Value.finite s be m : Value Format.binary32).rat = (iv32 s be m : Rat) * (2 : Rat) ^ (-149 : Int) := by
  have hq : ((max be 1 : Nat) : Int) - (Format.binary32.bias : Int) - (Format.binary32.fracBits : Int)
      = ((max be 1 - 1 : Nat) : Int) + (-149) := by
    have : Format.binary32.bias = 127 := rfl
    have : Format.binary32.fracBits = 23 := rfl
    omega
  show Value.signRat s * ((if be = 0 then m else 2 ^ 23 + m : Nat) : Rat) * (2 : Rat) ^ (((max be 1 : Nat) : Int) - _ - _) = _
  rw [hq, Rat.zpow_add (by decide), Rat.zpow_natCast]
  unfold iv32 nv32
  cases s <;> simp [Value.signRat, Rat.mul_assoc, Rat.intCast_natCast, Rat.neg_mul]

def av32 (n : Nat) : AV :=
  if n / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 then
    (if n % 2 ^ 23 = 0 then .inf (n / 2 ^ 31 % 2 == 1) else .nan)
  else .fin (iv32 (n / 2 ^ 31 % 2 == 1) (n / 2 ^ 23 % 2 ^ 8) (n % 2 ^ 23))

theorem bexp32 (a : BitVec 32) : IEEEFloat.Bits.bexp (f := X86Float.F32.fmt) a = a.toNat / 2 ^ 23 % 2 ^ 8 := rfl
theorem frac32 (a : BitVec 32) : IEEEFloat.Bits.frac (f := X86Float.F32.fmt) a = a.toNat % 2 ^ 23 := rfl
theorem sign32 (a : BitVec 32) : IEEEFloat.Bits.sign (f := X86Float.F32.fmt) a = (a.toNat / 2 ^ 31 % 2 == 1) := rfl
theorem maxBExp32 : X86Float.F32.fmt.maxBExp = 2 ^ 8 - 1 := rfl

/-! ### Local copy of kim-em/lean-hardware-float#42, item 3 (binary32). Delete once upstream. -/

def mkV32 (s : Bool) (be m : Nat) : Value Format.binary32 :=
  if be = 2 ^ 8 - 1 then (if m = 0 then .inf s else .nan s m) else .finite s be m

def avF32 (s : Bool) (be m : Nat) : AV :=
  if be = 2 ^ 8 - 1 then (if m = 0 then .inf s else .nan) else .fin (iv32 s be m)

theorem cmp_mkV32 (sa : Bool) (be1 m1 : Nat) (sb : Bool) (be2 m2 : Nat) :
    cmpVal (mkV32 sa be1 m1) (mkV32 sb be2 m2) = cmpAV (avF32 sa be1 m1) (avF32 sb be2 m2) := by
  have hc : (0 : Rat) < (2 : Rat) ^ (-149 : Int) := Rat.zpow_pos (by decide)
  unfold cmpVal mkV32 avF32
  by_cases h1 : be1 = 2 ^ 8 - 1 <;>
  by_cases h2 : m1 = 0 <;>
  by_cases h3 : be2 = 2 ^ 8 - 1 <;>
  by_cases h4 : m2 = 0 <;>
  cases sa <;> cases sb <;>
  simp [h1, h2, h3, h4, Value.isNaN, cmpAV, rat_finite32, rat_mul_pos_lt hc, Rat.intCast_lt_intCast,
    cmpInt]

theorem lib_cmp32 (a b : BitVec 32) :
    X86Float.F32.cmp a b = cmpAV (av32 a.toNat) (av32 b.toNat) :=
  cmp_mkV32 _ _ _ _ _ _

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

/-- `Flocq`'s view of a binary32 word, by fields (`view32` of the word). -/
def mkF32 (s : Bool) (be m : Nat) : B32 :=
  if be = 0 then
    (if m = 0 then .B754_zero s else .B754_finite s (posOfNat m) (zOfInt (-149)))
  else if be = 2 ^ 8 - 1 then
    (if m = 0 then .B754_infinity s else .B754_nan s (posOfNat m))
  else .B754_finite s (posOfNat (m + 2 ^ 23)) (zOfInt ((be : Int) - 150))

def sig32 (be m : Nat) : Nat := if be = 0 then m else 2 ^ 23 + m

theorem nv32_eq (be m : Nat) : nv32 be m = sig32 be m * 2 ^ (max be 1 - 1) := rfl

theorem nv32_lt {be1 m1 be2 m2 : Nat} (hm1 : m1 < 2 ^ 23) (h : max be1 1 < max be2 1) :
    nv32 be1 m1 < nv32 be2 m2 := by
  rw [nv32_eq, nv32_eq]
  have hs1 : sig32 be1 m1 < 2 ^ 24 := by unfold sig32; split <;> omega
  have hs2 : 2 ^ 23 ≤ sig32 be2 m2 := by unfold sig32; split <;> omega
  calc sig32 be1 m1 * 2 ^ (max be1 1 - 1) < 2 ^ 24 * 2 ^ (max be1 1 - 1) :=
        Nat.mul_lt_mul_of_pos_right hs1 (Nat.two_pow_pos _)
    _ ≤ 2 ^ 23 * 2 ^ (max be2 1 - 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ sig32 be2 m2 * 2 ^ (max be2 1 - 1) := Nat.mul_le_mul_right _ hs2

theorem cmpN_nv32 {be1 m1 be2 m2 : Nat} (hm1 : m1 < 2 ^ 23) (hm2 : m2 < 2 ^ 23) :
    cmpN (nv32 be1 m1) (nv32 be2 m2) =
      lexc ((max be1 1 : Nat) : Int) ((max be2 1 : Nat) : Int) (sig32 be1 m1) (sig32 be2 m2) := by
  unfold cmpN lexc
  rcases Nat.lt_trichotomy (max be1 1) (max be2 1) with h | h | h
  · have := nv32_lt (m2 := m2) hm1 h
    rw [ite_eq_left this, ite_eq_left (show ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega)]
  · have hq : max be1 1 - 1 = max be2 1 - 1 := by omega
    rw [nv32_eq, nv32_eq, hq,
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega),
      ite_eq_left (show ((max be1 1 : Nat) : Int) = ((max be2 1 : Nat) : Int) by omega)]
    have hp := Nat.two_pow_pos (max be2 1 - 1)
    by_cases h1 : sig32 be1 m1 < sig32 be2 m2
    · rw [ite_eq_left h1, ite_eq_left (Nat.mul_lt_mul_of_pos_right h1 hp)]
    · by_cases h2 : sig32 be1 m1 = sig32 be2 m2
      · rw [h2]; simp
      · have h3 : sig32 be2 m2 < sig32 be1 m1 := by omega
        have h4 := Nat.mul_lt_mul_of_pos_right h3 hp
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Nat.not_lt.2 (Nat.le_of_lt h4)), ite_eq_right (Nat.ne_of_gt h4)]
  · have := nv32_lt (m2 := m1) hm2 h
    rw [ite_eq_right (Nat.not_lt.2 (Nat.le_of_lt this)), ite_eq_right (Nat.ne_of_gt this),
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) < ((max be2 1 : Nat) : Int) by omega),
      ite_eq_right (show ¬ ((max be1 1 : Nat) : Int) = ((max be2 1 : Nat) : Int) by omega)]

theorem sig32_pos {be m : Nat} (h : ¬ (be = 0 ∧ m = 0)) : 0 < sig32 be m := by
  unfold sig32; split <;> omega

theorem nv32_pos {be m : Nat} (h : ¬ (be = 0 ∧ m = 0)) : 0 < nv32 be m :=
  Nat.mul_pos (sig32_pos h) (Nat.two_pow_pos _)

theorem nv32_zero : nv32 0 0 = 0 := rfl

theorem mkF32_fin {s : Bool} {be m : Nat} (h0 : ¬ (be = 0 ∧ m = 0)) (hb : be ≠ 2 ^ 8 - 1) :
    mkF32 s be m = .B754_finite s (posOfNat (sig32 be m)) (zOfInt (((max be 1 : Nat) : Int) - 150)) := by
  unfold mkF32 sig32
  by_cases hb0 : be = 0
  · subst hb0
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]; rfl
  · rw [ite_eq_right hb0, ite_eq_right hb, ite_eq_right hb0, Nat.add_comm]
    congr 2; omega

theorem sfc_fin32 (s1 : Bool) (be1 m1 : Nat) (s2 : Bool) (be2 m2 : Nat)
    (hm1 : m1 < 2 ^ 23) (hm2 : m2 < 2 ^ 23) (h1 : ¬ (be1 = 0 ∧ m1 = 0)) (h2 : ¬ (be2 = 0 ∧ m2 = 0)) :
    Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
      (.S754_finite s1 (posOfNat (sig32 be1 m1)) (zOfInt (((max be1 1 : Nat) : Int) - 150)))
      (.S754_finite s2 (posOfNat (sig32 be2 m2)) (zOfInt (((max be2 1 : Nat) : Int) - 150))) =
      toR (cmpInt (iv32 s1 be1 m1) (iv32 s2 be2 m2)) := by
  rw [sfc_fin, intOfZ_zOfInt, intOfZ_zOfInt, posToNat_posOfNat (sig32_pos h1),
    posToNat_posOfNat (sig32_pos h2), lexc_shift, ← cmpN_nv32 hm1 hm2]
  have p1 := nv32_pos h1
  have p2 := nv32_pos h2
  unfold iv32
  cases s1 <;> cases s2 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact (toR_cmpInt_nat _ _).symm
  · unfold cmpInt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · unfold cmpInt; rw [ite_eq_left (by omega)]; rfl
  · exact (toR_cmpInt_neg _ _).symm

theorem avF32_fin {s : Bool} {be m : Nat} (hb : be ≠ 2 ^ 8 - 1) : avF32 s be m = .fin (iv32 s be m) := by
  unfold avF32; rw [ite_eq_right hb]

theorem mkF32_zero (s : Bool) : mkF32 s 0 0 = .B754_zero s := rfl
theorem mkF32_inf (s : Bool) : mkF32 s (2 ^ 8 - 1) 0 = .B754_infinity s := rfl
theorem mkF32_nan (s : Bool) {m : Nat} (hm : m ≠ 0) : mkF32 s (2 ^ 8 - 1) m = .B754_nan s (posOfNat m) := by
  unfold mkF32; rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right hm]
theorem avF32_inf (s : Bool) : avF32 s (2 ^ 8 - 1) 0 = .inf s := rfl
theorem avF32_nan (s : Bool) {m : Nat} (hm : m ≠ 0) : avF32 s (2 ^ 8 - 1) m = .nan := by
  unfold avF32; rw [ite_eq_left rfl, ite_eq_right hm]

/-- The four shapes of a binary32 word. -/
theorem cls32 (be m : Nat) :
    (be = 2 ^ 8 - 1 ∧ m ≠ 0) ∨ (be = 2 ^ 8 - 1 ∧ m = 0) ∨ (be = 0 ∧ m = 0) ∨
      (¬ (be = 0 ∧ m = 0) ∧ be ≠ 2 ^ 8 - 1) := by
  by_cases h1 : be = 2 ^ 8 - 1 <;> by_cases h2 : m = 0 <;> by_cases h3 : be = 0 <;> simp_all

theorem bcompare_mkF32 (s1 : Bool) (be1 m1 : Nat) (s2 : Bool) (be2 m2 : Nat)
    (hm1 : m1 < 2 ^ 23) (hm2 : m2 < 2 ^ 23) :
    Binary.Bcompare (mkF32 s1 be1 m1) (mkF32 s2 be2 m2) =
      toR (cmpAV (avF32 s1 be1 m1) (avF32 s2 be2 m2)) := by
  unfold Binary.Bcompare BinarySingleNaN.Bcompare
  rcases cls32 be1 m1 with ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h1'⟩ <;>
  rcases cls32 be2 m2 with ⟨rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h2, h2'⟩ <;>
  (try rw [mkF32_nan s1 h1, avF32_nan s1 h1]) <;> (try rw [mkF32_nan s2 h2, avF32_nan s2 h2]) <;>
  (try rw [mkF32_fin (s := s1) h1 h1', avF32_fin (s := s1) h1']) <;>
  (try rw [mkF32_fin (s := s2) h2 h2', avF32_fin (s := s2) h2']) <;>
  simp only [mkF32_inf, mkF32_zero, avF32_inf, Binary.B2BSN, BinarySingleNaN.B2SF] <;>
  first
  | exact sfc_fin32 _ _ _ _ _ _ hm1 hm2 h1 h2
  | (have p1 := nv32_pos h1
     unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF32, iv32, nv32_zero, cmpInt, toR, p1,
       show ¬ ((nv32 be1 m1 : Nat) : Int) < 0 by omega])
  | (have p2 := nv32_pos h2
     unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF32, iv32, nv32_zero, cmpInt, toR, p2,
       show ¬ ((nv32 be2 m2 : Nat) : Int) < 0 by omega])
  | (unfold BinarySingleNaN.SFcompare Lib.Floats.Model.Rocq.Coq.Floats.SpecFloat.SFcompare
     cases s1 <;> cases s2 <;> simp [cmpAV, avF32, iv32, nv32_zero, cmpInt, toR])

theorem sign_decide32 {n : Nat} (h : n < 2 ^ 32) : decide (2 ^ 31 ≤ n) = (n / 2 ^ 31 % 2 == 1) := by
  by_cases h' : 2 ^ 31 ≤ n
  · rw [decide_eq_true h']
    have : n / 2 ^ 31 = 1 := by omega
    rw [this]; rfl
  · rw [decide_eq_false h']
    have : n / 2 ^ 31 = 0 := by omega
    rw [this]; rfl

theorem view32_eq {n : Nat} (h : n < 2 ^ 32) :
    view32 n = mkF32 (n / 2 ^ 31 % 2 == 1) (n / 2 ^ 23 % 2 ^ 8) (n % 2 ^ 23) := by
  rw [← sign_decide32 h]; rfl

theorem compare_view32 (x y : float32) :
    Float32.compare x y = Binary.Bcompare (view32 x.bits.toNat) (view32 y.bits.toNat) := by
  rw [← decode32_view, ← decode32_view]
  exact match_cmp_id _

/-- **`Float32.compare` is the x86 four-way comparison** (`ucomiss`), with
`none` for unordered. -/
theorem F32.compare_eq (x y : float32) : Float32.compare x y = toR (X86Float.F32.cmp x.bits y.bits) := by
  rw [compare_view32, view32_eq x.bits.isLt, view32_eq y.bits.isLt, bcompare_mkF32 _ _ _ _ _ _
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), lib_cmp32]
  rfl

theorem F32.cmp_ceq (x y : float32) : Float32.cmp .Ceq x y = X86Float.F32.eq x.bits y.bits := by
  unfold Float32.cmp; rw [F32.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.eq_iff (f := X86Float.F32.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F32.cmp _ _ = _
  cases X86Float.F32.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F32.cmp_cne (x y : float32) : Float32.cmp .Cne x y = !X86Float.F32.eq x.bits y.bits := by
  rw [← F32.cmp_ceq]; unfold Float32.cmp
  rcases Float32.compare x y with _ | (_ | _ | _) <;> rfl

theorem F32.cmp_clt (x y : float32) : Float32.cmp .Clt x y = X86Float.F32.lt x.bits y.bits := by
  unfold Float32.cmp; rw [F32.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.lt_iff (f := X86Float.F32.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F32.cmp _ _ = _
  cases X86Float.F32.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F32.cmp_cle (x y : float32) : Float32.cmp .Cle x y = X86Float.F32.le x.bits y.bits := by
  unfold Float32.cmp; rw [F32.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.le_iff (f := X86Float.F32.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F32.cmp _ _ = _ ∨ X86Float.F32.cmp _ _ = _
  cases X86Float.F32.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F32.cmp_cgt (x y : float32) : Float32.cmp .Cgt x y = X86Float.F32.lt y.bits x.bits := by
  unfold Float32.cmp; rw [F32.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.lt_swap_iff (f := X86Float.F32.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F32.cmp _ _ = _
  cases X86Float.F32.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F32.cmp_cge (x y : float32) : Float32.cmp .Cge x y = X86Float.F32.le y.bits x.bits := by
  unfold Float32.cmp; rw [F32.compare_eq]
  apply Bool.eq_iff_iff.2
  refine Iff.trans ?_ (X86Float.Spec.le_swap_iff (f := X86Float.F32.fmt) x.bits y.bits).symm
  show _ ↔ X86Float.F32.cmp _ _ = _ ∨ X86Float.F32.cmp _ _ = _
  cases X86Float.F32.cmp x.bits y.bits <;> simp [toR, cmp_of_comparison]

theorem F32.ordered_eq (x y : float32) : Float32.ordered x y = !X86Float.F32.unordered x.bits y.bits := by
  unfold Float32.ordered ordered_of_comparison; rw [F32.compare_eq]
  show _ = !((X86Float.F32.cmp x.bits y.bits) == .unordered)
  cases X86Float.F32.cmp x.bits y.bits <;> rfl

/-! ## Float to integer -/

/-! ### Local copy of kim-em/lean-hardware-float#42, item 5

The rational floor of a dyadic.  Delete once upstream. -/

theorem rat_two_pow_nat (k : Nat) : (2 : Rat) ^ (k : Int) = (((2 ^ k : Nat) : Int) : Rat) := by
  rw [Rat.zpow_natCast, Rat.intCast_natCast]; simp

theorem rat_mul_zpow_lt (a b : Rat) (k : Nat) :
    a * (2 : Rat) ^ (-(k : Int)) < b ↔ a < b * (((2 ^ k : Nat) : Int) : Rat) := by
  have hP : (0 : Rat) < (((2 ^ k : Nat) : Int) : Rat) := by
    rw [← rat_two_pow_nat]; exact Rat.zpow_pos (by decide)
  rw [← Rat.mul_lt_mul_right hP, ← rat_two_pow_nat, Rat.mul_assoc, ← Rat.zpow_add (by decide)]
  rw [show -(k : Int) + k = 0 by omega, Rat.zpow_zero, Rat.mul_one]

/-- `⌊n · 2^-k⌋ = n / 2^k` for natural `n`. -/
theorem floor_nat_mul_zpow (n k : Nat) :
    (((n : Int) : Rat) * (2 : Rat) ^ (-(k : Int))).floor = ((n / 2 ^ k : Nat) : Int) := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  apply Int.le_antisymm
  · have : (((n : Int) : Rat) * (2 : Rat) ^ (-(k : Int))).floor < ((n / 2 ^ k : Nat) : Int) + 1 := by
      apply Rat.floor_lt_iff.2
      rw [rat_mul_zpow_lt, ← Rat.intCast_mul, Rat.intCast_lt_intCast]
      have := Nat.lt_mul_div_succ n hk
      have h2 : ((n / 2 ^ k : Nat) : Int) + 1 = ((n / 2 ^ k + 1 : Nat) : Int) := by omega
      rw [h2, ← Int.natCast_mul, Int.ofNat_lt, Nat.mul_comm]; exact this
    omega
  · apply Rat.le_floor_iff.2
    apply Rat.not_lt.1
    rw [rat_mul_zpow_lt, ← Rat.intCast_mul, Rat.intCast_lt_intCast, ← Int.natCast_mul]
    have := Nat.div_mul_le_self n (2 ^ k)
    omega

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

def sgn (s : Bool) (n : Nat) : Int := if s then -(n : Int) else (n : Int)

theorem iz_condZopp (s : Bool) (z : ZZ) :
    iz (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s z) = if s then - iz z else iz z := by
  cases s
  · rfl
  · exact iz_opp z

theorem iz_pow_pos2 (q : positive) : iz (IEEE754_extra.Zpower_pos IEEE754_extra.Ztwo q) = 2 ^ posToNat q :=
  intOfZ_zOfInt _

/-- `ZofB` on a finite `Flocq` float with integer exponent `e`. -/
theorem zofB_fin {prec emax : ZZ} [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] (s : Bool) (p : positive) (e : Int) :
    (IEEE754_extra.ZofB (prec := prec) (emax := emax) (.B754_finite s p (zOfInt e))).map intOfZ =
      some (sgn s (if 0 ≤ e then posToNat p * 2 ^ e.toNat else posToNat p / 2 ^ (-e).toNat)) := by
  rcases e with (_ | n) | n
  · show some (iz (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (Zpos p))) = _
    rw [iz_condZopp]; cases s <;> simp [sgn, iz_zpos]
  · show some (iz (ZArith.BinInt.Z.mul (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (Zpos p))
      (IEEE754_extra.Zpower_pos IEEE754_extra.Ztwo (posOfNat (n + 1))))) = _
    rw [iz_mul, iz_condZopp, iz_pow_pos2, posToNat_posOfNat (by omega),
      ite_eq_left (show 0 ≤ Int.ofNat (n + 1) from Int.natCast_nonneg (n + 1)),
      show (Int.ofNat (n + 1)).toNat = n + 1 from rfl]
    cases s <;> simp [sgn, iz_zpos, Int.neg_mul]
  · show some (iz (CompCert4Lean.Flocq.Core.Zaux.cond_Zopp s (ZArith.BinInt.Z.div (Zpos p)
      (IEEE754_extra.Zpower_pos IEEE754_extra.Ztwo (posOfNat (n + 1)))))) = _
    rw [iz_condZopp, iz_div _ _ (by rw [iz_pow_pos2]; exact Int.pow_pos (by decide)), iz_pow_pos2,
      posToNat_posOfNat (by omega), iz_zpos]
    have h : ¬ (0 ≤ Int.negSucc n) := by omega
    have h2 : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [ite_eq_right h, h2]
    cases s <;> simp [sgn] <;> rfl

/-- Keep an integer result only if it lies in `[lo, hi]`. -/
def rng (lo hi : Int) (o : Option Int) : Option Int :=
  o.bind fun t => if lo ≤ t ∧ t ≤ hi then some t else none

theorem zofB_range_eq {prec emax : ZZ} [CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 prec]
    [BinarySingleNaN.Prec_lt_emax prec emax] (f : Binary.binary_float prec emax) (T : Option Int)
    (h : (IEEE754_extra.ZofB f).map intOfZ = T) (lo hi : ZZ) :
    IEEE754_extra.ZofB_range f lo hi = (rng (iz lo) (iz hi) T).map zOfInt := by
  unfold IEEE754_extra.ZofB_range
  subst h
  cases IEEE754_extra.ZofB f with
  | none => rfl
  | some z =>
    show (if ZArith.BinInt.Z.leb lo z && ZArith.BinInt.Z.leb z hi then some z else none) = _
    rw [leb_iz, leb_iz]
    simp only [rng, Option.map_some, Option.bind_some]
    by_cases h1 : iz lo ≤ iz z <;> by_cases h2 : iz z ≤ iz hi <;> simp [h1, h2, zOfInt_intOfZ]

local instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 (Bits.prec z52) := by
  change (0 : Int) < 53; decide
local instance : BinarySingleNaN.Prec_lt_emax (Bits.prec z52) (Bits.emax z11) :=
  ⟨by change (53 : Int) < 1024; decide⟩

theorem nat_shift (g a k : Nat) :
    g * 2 ^ a / 2 ^ k = if k ≤ a then g * 2 ^ (a - k) else g / 2 ^ (k - a) := by
  split
  · rename_i h
    rw [show a = (a - k) + k by omega, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k),
      show a - k + k - k = a - k by omega]
  · rename_i h
    rw [show k = a + (k - a) by omega, Nat.pow_add, Nat.mul_comm g,
      Nat.mul_div_mul_left _ _ (Nat.two_pow_pos a), show a + (k - a) - a = k - a by omega]

/-- Truncation of a binary64 word, by fields; `none` for infinities and NaNs. -/
def tr64 (s : Bool) (be m : Nat) : Option Int :=
  if be = 2 ^ 11 - 1 then none else some (sgn s (nv64 be m / 2 ^ 1074))

/-! ### Local copy of kim-em/lean-hardware-float#42, item 4 (binary64)

`Spec.truncate` of a finite encoding as a `Nat` quotient.  Delete once upstream. -/

theorem truncate_finite64 (s : Bool) (be m : Nat) :
    IEEEFloat.Spec.truncate X86Float.F64.fmt (Value.finite s be m) = sgn s (nv64 be m / 2 ^ 1074) := by
  unfold IEEEFloat.Spec.truncate
  rw [show (Value.finite s be m : Value X86Float.F64.fmt).rat = _ from rat_finite64 s be m]
  cases s
  · show Rat.floor (((nv64 be m : Int) : Rat) * (2 : Rat) ^ (-((1074 : Nat) : Int))) = _
    rw [floor_nat_mul_zpow]; rfl
  · show -Rat.floor (-(((-(nv64 be m : Int) : Int) : Rat) * (2 : Rat) ^ (-((1074 : Nat) : Int)))) = _
    rw [Rat.intCast_neg, Rat.neg_mul, Rat.neg_neg, floor_nat_mul_zpow]; rfl

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

theorem zofB_mkF64 (s : Bool) (be m : Nat) (hm : m < 2 ^ 52) :
    (IEEE754_extra.ZofB (mkF64 s be m)).map intOfZ = tr64 s be m := by
  rcases cls64 be m with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h'⟩
  · rw [mkF64_nan s h]; rfl
  · rfl
  · rw [mkF64_zero]; show some (0 : Int) = _; cases s <;> simp [tr64, sgn, nv64_zero]
  · rw [mkF64_fin h h', zofB_fin, posToNat_posOfNat (sig64_pos h)]
    unfold tr64; rw [ite_eq_right h', nv64_eq, nat_shift]
    by_cases hb : 1074 ≤ max be 1 - 1
    · rw [ite_eq_left (by omega), ite_eq_left hb, show (((max be 1 : Nat) : Int) - 1075).toNat = max be 1 - 1 - 1074 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hb, show (-(((max be 1 : Nat) : Int) - 1075)).toNat = 1074 - (max be 1 - 1) by omega]

theorem F64.toInt?_eq (lo hi : Int) (a : BitVec 64) :
    IEEEFloat.Spec.toInt? X86Float.F64.fmt lo hi a =
      rng lo hi (tr64 (a.toNat / 2 ^ 63 % 2 == 1) (a.toNat / 2 ^ 52 % 2 ^ 11) (a.toNat % 2 ^ 52)) := by
  have hd : decode (f := X86Float.F64.fmt) a =
      mkV64 (a.toNat / 2 ^ 63 % 2 == 1) (a.toNat / 2 ^ 52 % 2 ^ 11) (a.toNat % 2 ^ 52) := rfl
  unfold IEEEFloat.Spec.toInt?; rw [hd]
  generalize (a.toNat / 2 ^ 63 % 2 == 1) = s
  generalize a.toNat / 2 ^ 52 % 2 ^ 11 = be
  generalize a.toNat % 2 ^ 52 = m
  unfold mkV64 tr64
  by_cases hb : be = 2 ^ 11 - 1
  · rw [ite_eq_left hb, ite_eq_left hb]; by_cases hm0 : m = 0 <;> simp [hm0, rng]
  · rw [ite_eq_right hb, ite_eq_right hb]
    simp only [truncate_finite64, rng, Option.bind_some]

theorem zofB_decode64 (x : float) :
    (IEEE754_extra.ZofB (Bits.b64_of_bits_unchecked (ZArith.BinInt.Z.of_nat x.bits.toNat))).map intOfZ =
      tr64 (x.bits.toNat / 2 ^ 63 % 2 == 1) (x.bits.toNat / 2 ^ 52 % 2 ^ 11) (x.bits.toNat % 2 ^ 52) := by
  have := decode64_view x.bits.toNat
  rw [view64_eq x.bits.isLt] at this
  show (IEEE754_extra.ZofB (Bits.binary_float_of_bits_unchecked z52 z11 z52_pos z11_pos z52_fmt
    (ZArith.BinInt.Z.of_nat x.bits.toNat))).map intOfZ = _
  rw [this]
  exact zofB_mkF64 _ _ _ (Nat.mod_lt _ (by decide))

theorem iz_int_min : iz Integers.Int.min_signed = -(2 ^ 31) := by decide
theorem iz_int_max : iz Integers.Int.max_signed = 2 ^ 31 - 1 := by decide
theorem iz_int_maxu : iz Integers.Int.max_unsigned = 2 ^ 32 - 1 := by decide
theorem iz_long_min : iz Integers.Int64.min_signed = -(2 ^ 63) := by decide
theorem iz_long_max : iz Integers.Int64.max_signed = 2 ^ 63 - 1 := by decide
theorem iz_long_maxu : iz Integers.Int64.max_unsigned = 2 ^ 64 - 1 := by decide

/-- `Float.to_int` is truncation to `[-2^31, 2^31 - 1]` (`none` outside, and
for NaNs and infinities), the specification behind `F64.toInt32?`. -/
theorem F64.to_int_eq (x : float) :
    Float.to_int x = (IEEEFloat.Spec.toInt? X86Float.F64.fmt (-(2 ^ 31)) (2 ^ 31 - 1) x.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold Float.to_int
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode64 x) _ _)).trans ?_
  rw [F64.toInt?_eq, Option.map_map, iz_int_min, iz_int_max]
  rfl

theorem F64.to_intu_eq (x : float) :
    Float.to_intu x = (IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 32 - 1) x.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold Float.to_intu
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode64 x) _ _)).trans ?_
  rw [F64.toInt?_eq, Option.map_map, iz_int_maxu]
  rfl

theorem F64.to_long_eq (x : float) :
    Float.to_long x = (IEEEFloat.Spec.toInt? X86Float.F64.fmt (-(2 ^ 63)) (2 ^ 63 - 1) x.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold Float.to_long
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode64 x) _ _)).trans ?_
  rw [F64.toInt?_eq, Option.map_map, iz_long_min, iz_long_max]
  rfl

theorem F64.to_longu_eq (x : float) :
    Float.to_longu x = (IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 64 - 1) x.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold Float.to_longu
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode64 x) _ _)).trans ?_
  rw [F64.toInt?_eq, Option.map_map, iz_long_maxu]
  rfl

local instance : CompCert4Lean.Flocq.Core.FLX.Prec_gt_0 (Bits.prec z23) := by
  change (0 : Int) < 24; decide
local instance : BinarySingleNaN.Prec_lt_emax (Bits.prec z23) (Bits.emax z8) :=
  ⟨by change (24 : Int) < 128; decide⟩

/-- Truncation of a binary32 word, by fields; `none` for infinities and NaNs. -/
def tr32 (s : Bool) (be m : Nat) : Option Int :=
  if be = 2 ^ 8 - 1 then none else some (sgn s (nv32 be m / 2 ^ 149))

/-! ### Local copy of kim-em/lean-hardware-float#42, item 4 (binary32)

`Spec.truncate` of a finite encoding as a `Nat` quotient.  Delete once upstream. -/

theorem truncate_finite32 (s : Bool) (be m : Nat) :
    IEEEFloat.Spec.truncate X86Float.F32.fmt (Value.finite s be m) = sgn s (nv32 be m / 2 ^ 149) := by
  unfold IEEEFloat.Spec.truncate
  rw [show (Value.finite s be m : Value X86Float.F32.fmt).rat = _ from rat_finite32 s be m]
  cases s
  · show Rat.floor (((nv32 be m : Int) : Rat) * (2 : Rat) ^ (-((149 : Nat) : Int))) = _
    rw [floor_nat_mul_zpow]; rfl
  · show -Rat.floor (-(((-(nv32 be m : Int) : Int) : Rat) * (2 : Rat) ^ (-((149 : Nat) : Int)))) = _
    rw [Rat.intCast_neg, Rat.neg_mul, Rat.neg_neg, floor_nat_mul_zpow]; rfl

/-! ### end of local copy (kim-em/lean-hardware-float#42) -/

theorem zofB_mkF32 (s : Bool) (be m : Nat) (hm : m < 2 ^ 23) :
    (IEEE754_extra.ZofB (mkF32 s be m)).map intOfZ = tr32 s be m := by
  rcases cls32 be m with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h'⟩
  · rw [mkF32_nan s h]; rfl
  · rfl
  · rw [mkF32_zero]; show some (0 : Int) = _; cases s <;> simp [tr32, sgn, nv32_zero]
  · rw [mkF32_fin h h', zofB_fin, posToNat_posOfNat (sig32_pos h)]
    unfold tr32; rw [ite_eq_right h', nv32_eq, nat_shift]
    by_cases hb : 149 ≤ max be 1 - 1
    · rw [ite_eq_left (by omega), ite_eq_left hb, show (((max be 1 : Nat) : Int) - 150).toNat = max be 1 - 1 - 149 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right hb, show (-(((max be 1 : Nat) : Int) - 150)).toNat = 149 - (max be 1 - 1) by omega]

theorem F32.toInt?_eq (lo hi : Int) (a : BitVec 32) :
    IEEEFloat.Spec.toInt? X86Float.F32.fmt lo hi a =
      rng lo hi (tr32 (a.toNat / 2 ^ 31 % 2 == 1) (a.toNat / 2 ^ 23 % 2 ^ 8) (a.toNat % 2 ^ 23)) := by
  have hd : decode (f := X86Float.F32.fmt) a =
      mkV32 (a.toNat / 2 ^ 31 % 2 == 1) (a.toNat / 2 ^ 23 % 2 ^ 8) (a.toNat % 2 ^ 23) := rfl
  unfold IEEEFloat.Spec.toInt?; rw [hd]
  generalize (a.toNat / 2 ^ 31 % 2 == 1) = s
  generalize a.toNat / 2 ^ 23 % 2 ^ 8 = be
  generalize a.toNat % 2 ^ 23 = m
  unfold mkV32 tr32
  by_cases hb : be = 2 ^ 8 - 1
  · rw [ite_eq_left hb, ite_eq_left hb]; by_cases hm0 : m = 0 <;> simp [hm0, rng]
  · rw [ite_eq_right hb, ite_eq_right hb]
    simp only [truncate_finite32, rng, Option.bind_some]

theorem zofB_decode32 (x : float32) :
    (IEEE754_extra.ZofB (Bits.b32_of_bits_unchecked (ZArith.BinInt.Z.of_nat x.bits.toNat))).map intOfZ =
      tr32 (x.bits.toNat / 2 ^ 31 % 2 == 1) (x.bits.toNat / 2 ^ 23 % 2 ^ 8) (x.bits.toNat % 2 ^ 23) := by
  have := decode32_view x.bits.toNat
  rw [view32_eq x.bits.isLt] at this
  show (IEEE754_extra.ZofB (Bits.binary_float_of_bits_unchecked z23 z8 z23_pos z8_pos z23_fmt
    (ZArith.BinInt.Z.of_nat x.bits.toNat))).map intOfZ = _
  rw [this]
  exact zofB_mkF32 _ _ _ (Nat.mod_lt _ (by decide))
/-- `Float32.to_int` is truncation to `[-2^31, 2^31 - 1]` (`none` outside, and
for NaNs and infinities), the specification behind `F32.toInt32?`. -/
theorem F32.to_int_eq (x : float32) :
    Float32.to_int x = (IEEEFloat.Spec.toInt? X86Float.F32.fmt (-(2 ^ 31)) (2 ^ 31 - 1) x.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold Float32.to_int
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode32 x) _ _)).trans ?_
  rw [F32.toInt?_eq, Option.map_map, iz_int_min, iz_int_max]
  rfl

theorem F32.to_intu_eq (x : float32) :
    Float32.to_intu x = (IEEEFloat.Spec.toInt? X86Float.F32.fmt 0 (2 ^ 32 - 1) x.bits).map
      (fun t => Integers.Int.repr (zOfInt t)) := by
  unfold Float32.to_intu
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode32 x) _ _)).trans ?_
  rw [F32.toInt?_eq, Option.map_map, iz_int_maxu]
  rfl

theorem F32.to_long_eq (x : float32) :
    Float32.to_long x = (IEEEFloat.Spec.toInt? X86Float.F32.fmt (-(2 ^ 63)) (2 ^ 63 - 1) x.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold Float32.to_long
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode32 x) _ _)).trans ?_
  rw [F32.toInt?_eq, Option.map_map, iz_long_min, iz_long_max]
  rfl

theorem F32.to_longu_eq (x : float32) :
    Float32.to_longu x = (IEEEFloat.Spec.toInt? X86Float.F32.fmt 0 (2 ^ 64 - 1) x.bits).map
      (fun t => Integers.Int64.repr (zOfInt t)) := by
  unfold Float32.to_longu
  refine (congrArg (Option.map _) (zofB_range_eq _ _ (zofB_decode32 x) _ _)).trans ?_
  rw [F32.toInt?_eq, Option.map_map, iz_long_maxu]
  rfl

end CompCert4Lean.Lib.Floats.Bridge
