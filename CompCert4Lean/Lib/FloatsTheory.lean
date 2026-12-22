/-
SPDX-License-Identifier: MIT

Proofs of the `lib/Floats.v` theorems stated in `Lib/Floats.lean`, from
lean-hardware-float's theory (its class tables, scaling, conversion and
truncation lemmas), together with the general lean-hardware-float facts they
use.  Independently written; the statements are the `…Statement`
propositions of `Lib/Floats.lean`, and the theorem names are CompCert's.
-/
import Lean.Elab.Tactic
import CompCert4Lean.Lib.Floats

/-! ## Facts about lean-hardware-float -/
namespace CompCert4Lean.Lib.Floats.HW
open IEEEFloat X86Float

variable {f : Format} {rm : RoundingMode}

open RatPow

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
  · rw [decode_eq_decodeFields]; unfold decodeFields
    rw [Bits.bexp_ofFields hbe hm, Bits.frac_ofFields hbe hm, Bits.sign_ofFields hbe hm]
    have : be ≠ f.maxBExp := by unfold Format.maxBExp; omega
    simp [this]
  · unfold Value.rat
    rw [Value.toRat?_finite, Option.getD_some, Value.qexp_finite_pos _ _ (by omega)]
    have hb0 : be ≠ 0 := by omega
    simp only [Value.sig, hb0, ↓reduceIte, Nat.add_zero]
    rw [Rat.mul_assoc, ← RatPow.two_zpow_natCast, ← RatPow.two_zpow_add]
    congr 2; omega

/-- `recipPow2? a = some z` makes `z` an exact reciprocal of `a`. -/
theorem recipPow2?_spec (hf : f.WF) {a z : Bits f} (h : recipPow2? a = some z) :
    (decode a).rat * (decode z).rat = 1 := by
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
    rw [da, dz, ra, rz]
    have e : (((2 * f.bias - a.bexp : Nat) : Int) - f.bias) = -((a.bexp : Int) - f.bias) := by omega
    rw [e, Rat.mul_assoc, Rat.mul_comm (2 ^ _), Rat.mul_assoc, ← RatPow.two_zpow_add,
      show -((a.bexp : Int) - f.bias) + ((a.bexp : Int) - f.bias) = 0 by omega,
      ← Rat.mul_assoc, Value.signRat_mul_self]
    simp
  · cases h

/-- For `uint32`: `float` of a `uint32` is `float` of its exact `double`. -/
theorem f32_ofUInt32_via_f64 (n : UInt32) :
    (F32.ofUInt32 n).toBits = (F64.toF32 (F64.ofUInt32 n)).toBits := by
  refine (X86Float.SSE.convert_ofInt (f := F32.fmt) (g := F64.fmt) Format.binary64_wf (by decide)
    .nearestEven .nearestEven (n := (n.toNat : Int)) ?_).symm
  have : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  rw [Int.natAbs_natCast]
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by decide)))

/-- Doubling is multiplication by an encoding of two. -/
theorem add_self_eq_mul_two {p : Bits f} (hp : (decode p).toRat? = some ((2 : Rat) ^ (1 : Int)))
    (a : Bits f) : (Spec.add x86Policy f rm a a).1 = (Spec.mul x86Policy f rm a p).1 := by
  rw [X86Float.SSE.add_self]
  cases ha : a.isNaN
  · rw [X86Float.SSE.mul_pow2 _ hp ha]
  · rw [X86Float.SSE.mul_pow2_nan hp ha]

end CompCert4Lean.Lib.Floats.HW

namespace CompCert4Lean.Lib.Floats

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib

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
private theorem map_int32 {f : IEEEFloat.Format} (a : IEEEFloat.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt).map (fun i => g i.toInt) =
      (IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact congrArg g (Int32.toInt_ofInt_of_le (by omega) (by omega))

private theorem map_int64 {f : IEEEFloat.Format} (a : IEEEFloat.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt).map (fun i => g i.toInt) =
      (IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact congrArg g (Int64.toInt_ofInt_of_le (by omega) (by omega))

private theorem map_uint32 {f : IEEEFloat.Format} (a : IEEEFloat.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)).map
        (fun i => g (i.toNat : _root_.Int)) =
      (IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f 0 (2 ^ 32 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    congr 1
    rw [UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
    omega

private theorem map_uint64 {f : IEEEFloat.Format} (a : IEEEFloat.Bits f) {W : Type}
    (g : _root_.Int → W) :
    ((IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)).map
        (fun i => g (i.toNat : _root_.Int)) =
      (IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a).map g := by
  rw [Option.map_map]
  cases h : IEEEFloat.Spec.toInt? f 0 (2 ^ 64 - 1) a with
  | none => rfl
  | some t =>
    obtain ⟨-, -, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ a t).1 h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    congr 1
    rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
    omega

private theorem isNaN64_eq (x : float) :
    isNaN64 x = IEEEFloat.Bits.isNaN (f := X86Float.F64.fmt) x.bits := by
  unfold isNaN64 IEEEFloat.Bits.isNaN
  rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
  show _ = (if x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 then
    (if x.bits.toNat % 2 ^ 52 = 0 then IEEEFloat.Value.inf _ else IEEEFloat.Value.nan _ _)
      else IEEEFloat.Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 52 % 2 ^ 11 = 2 ^ 11 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 52 = 0 <;> simp [h1, h2, IEEEFloat.Value.isNaN]

private theorem isNaN32_eq (x : float32) :
    isNaN32 x = IEEEFloat.Bits.isNaN (f := X86Float.F32.fmt) x.bits := by
  unfold isNaN32 IEEEFloat.Bits.isNaN
  rw [IEEEFloat.decode_eq_decodeFields]; unfold IEEEFloat.decodeFields
  show _ = (if x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 then
    (if x.bits.toNat % 2 ^ 23 = 0 then IEEEFloat.Value.inf _ else IEEEFloat.Value.nan _ _)
      else IEEEFloat.Value.finite _ _ _).isNaN
  by_cases h1 : x.bits.toNat / 2 ^ 23 % 2 ^ 8 = 2 ^ 8 - 1 <;>
  by_cases h2 : x.bits.toNat % 2 ^ 23 = 0 <;> simp [h1, h2, IEEEFloat.Value.isNaN]

theorem comparison_of_cmp_swap (c : IEEEFloat.Spec.Cmp) :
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
  exact congrArg (fun p => float.mk p.1) (X86Float.SSE.mul_comm h)

theorem mul2_add :
    mul2_addStatement := by
  intro f
  have h2 : (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits = 0x4000000000000000#64 := by
    show (X86Float.F64.ofInt32 (Int32.ofBitVec (BitVec.ofFin (Integers.Int.toFin
      (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))))).toBits = _
    decide +kernel
  have hp : (IEEEFloat.decode (f := X86Float.F64.fmt) 0x4000000000000000#64).toRat? =
      some ((2 : Rat) ^ (1 : _root_.Int)) := by decide +kernel
  apply float.ext
  show (IEEEFloat.Spec.add X86Float.x86Policy X86Float.F64.fmt .nearestEven f.bits f.bits).1 =
    (IEEEFloat.Spec.mul X86Float.x86Policy X86Float.F64.fmt .nearestEven f.bits
      (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits).1
  rw [h2]
  exact HW.add_self_eq_mul_two (f := X86Float.F64.fmt) hp f.bits

theorem div_mul_inverse :
    div_mul_inverseStatement := by
  intro x y z h
  unfold exact_inverse at h
  cases hr : HW.recipPow2? (f := X86Float.F64.fmt) y.bits with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h; cases h
    exact congrArg float.mk (X86Float.SSE.div_eq_mul_of_mul_eq_one
      (f := X86Float.F64.fmt) (a := x.bits) (HW.recipPow2?_spec (by decide) hr))

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  unfold cmp compare
  rw [cmp_of_comparison_swap]
  congr 1
  have hs : IEEEFloat.Spec.cmp X86Float.F64.fmt y.bits x.bits =
      (IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits).swap :=
    IEEEFloat.Spec.cmp_swap (f := X86Float.F64.fmt) x.bits y.bits
  show (comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits y.bits)).map CompOpp =
    comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F64.fmt y.bits x.bits)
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
    obtain ⟨hfin, htr, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).1 ht
    rw [(X86Float.SSE.toInt?_eq_some_iff _ _ _ _).2 ⟨hfin, htr, by omega, by omega⟩]
    simp only [Option.map_some]
    rw [Integers.Int.unsigned_repr_proof_api _ (zrange32 t hlo hhi)]

theorem of_intu_of_long :
    of_intu_of_longStatement := by
  intro n
  apply float.ext
  show (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven
      ((BitVec.ofFin (Integers.Int.toFin n)).toNat : _root_.Int)).1 =
    (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven
      (BitVec.ofFin (Integers.Int64.toFin (Integers.Int64.repr (Integers.Int.unsigned n)))).toInt).1
  have hlt : n.val < 2 ^ 32 := word_val_lt n
  have hv : (BitVec.ofFin (Integers.Int64.toFin
      (Integers.Int64.repr (Integers.Int.unsigned n)))).toNat = n.val := by
    change (Integers.WordCore.repr 64 n.intval).val = _
    rw [word_intval, wordValReprOfNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hbt := bv_toInt_of_lt (BitVec.ofFin (Integers.Int64.toFin
    (Integers.Int64.repr (Integers.Int.unsigned n)))) (by rw [hv]; show 2 * n.val < 2 ^ 64; omega)
  rw [hv] at hbt
  exact congrArg (fun z => (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven z).1) hbt.symm

theorem of_intu_of_int_1 :
    of_intu_of_int_1Statement := by
  intro x hx
  have hc : Integers.Int.unsigned ox8000_0000 = Integers.Int.half_modulus := by decide
  have hh : intOfZ Integers.Int.half_modulus = 2 ^ 31 := by decide
  have hlt := (Integers.Int.ltu_inv_proof x ox8000_0000 hx).2
  rw [hc] at hlt
  change intOfZ (Integers.Int.unsigned x) < intOfZ Integers.Int.half_modulus at hlt
  rw [intOfZ_unsigned, hh] at hlt
  apply float.ext
  show (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven
      ((BitVec.ofFin (Integers.Int.toFin x)).toNat : _root_.Int)).1 =
    (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven
      (BitVec.ofFin (Integers.Int.toFin x)).toInt).1
  have hbt := bv_toInt_of_lt (BitVec.ofFin (Integers.Int.toFin x)) (by change 2 * x.val < 2 ^ 32; omega)
  exact congrArg (fun z => (IEEEFloat.Spec.ofInt X86Float.x86Policy X86Float.F64.fmt .nearestEven z).1) hbt.symm

theorem to_intu_to_int_1 :
    to_intu_to_int_1Statement := by
  intro x n hc h
  rw [to_intu_spec] at h
  rw [to_int_spec]
  have hcb : (of_intu ox8000_0000).bits = 0x41E0000000000000#64 := by
    show (X86Float.F64.ofUInt32 (UInt32.ofBitVec (BitVec.ofFin (Integers.Int.toFin ox8000_0000)))).toBits = _
    decide +kernel
  have hcf : IEEEFloat.Bits.isFinite (f := X86Float.F64.fmt) 0x41E0000000000000#64 = true := by
    decide +kernel
  have hcr : (IEEEFloat.decode (f := X86Float.F64.fmt) 0x41E0000000000000#64).rat =
      (2 ^ 31 : _root_.Int) := by decide +kernel
  have hlt : IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits 0x41E0000000000000#64 = .lt := by
    unfold cmp compare at hc
    change cmp_of_comparison .Clt (comparison_of_cmp
      (IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits (of_intu ox8000_0000).bits)) = true at hc
    rw [hcb] at hc
    revert hc
    cases IEEEFloat.Spec.cmp X86Float.F64.fmt x.bits 0x41E0000000000000#64 <;> decide
  cases ht : IEEEFloat.Spec.toInt? X86Float.F64.fmt 0 (2 ^ 32 - 1) x.bits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    obtain ⟨hfin, htr, hlo, hhi⟩ := (X86Float.SSE.toInt?_eq_some_iff _ _ _ _).1 ht
    have hr := (IEEEFloat.Spec.cmp_lt_iff_of_finite (f := X86Float.F64.fmt) hfin hcf).1 hlt
    rw [hcr] at hr
    have ht31 : t ≤ 2 ^ 31 - 1 := by
      rcases (IEEEFloat.Spec.truncate_eq_iff _ _).1 htr with ⟨-, -, h1, -⟩ | ⟨-, h2, -, -⟩
      · have : (t : Rat) < ((2 ^ 31 : _root_.Int) : Rat) := by grind
        have := Rat.intCast_lt_intCast.1 this
        omega
      · omega
    rw [(X86Float.SSE.toInt?_eq_some_iff _ _ _ _).2 ⟨hfin, htr, by omega, ht31⟩]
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
  exact congrArg (fun p => float32.mk p.1) (X86Float.SSE.mul_comm h)

theorem mul2_add :
    mul2_addStatement := by
  intro f
  have h2 : (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits = 0x40000000#32 := by
    show (X86Float.F32.ofInt32 (Int32.ofBitVec (BitVec.ofFin (Integers.Int.toFin
      (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2)))))).toBits = _
    decide +kernel
  have hp : (IEEEFloat.decode (f := X86Float.F32.fmt) 0x40000000#32).toRat? =
      some ((2 : Rat) ^ (1 : _root_.Int)) := by decide +kernel
  apply float32.ext
  show (IEEEFloat.Spec.add X86Float.x86Policy X86Float.F32.fmt .nearestEven f.bits f.bits).1 =
    (IEEEFloat.Spec.mul X86Float.x86Policy X86Float.F32.fmt .nearestEven f.bits
      (of_int (Integers.Int.repr (ZArith.BinInt.Z.of_nat 2))).bits).1
  rw [h2]
  exact HW.add_self_eq_mul_two (f := X86Float.F32.fmt) hp f.bits

theorem div_mul_inverse :
    div_mul_inverseStatement := by
  intro x y z h
  unfold exact_inverse at h
  cases hr : HW.recipPow2? (f := X86Float.F32.fmt) y.bits with
  | none => rw [hr] at h; cases h
  | some w =>
    rw [hr] at h; cases h
    exact congrArg float32.mk (X86Float.SSE.div_eq_mul_of_mul_eq_one
      (f := X86Float.F32.fmt) (a := x.bits) (HW.recipPow2?_spec (by decide) hr))

theorem cmp_swap : cmp_swapStatement := by
  intro c x y
  unfold cmp compare
  rw [cmp_of_comparison_swap]
  congr 1
  have hs : IEEEFloat.Spec.cmp X86Float.F32.fmt y.bits x.bits =
      (IEEEFloat.Spec.cmp X86Float.F32.fmt x.bits y.bits).swap :=
    IEEEFloat.Spec.cmp_swap (f := X86Float.F32.fmt) x.bits y.bits
  show (comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F32.fmt x.bits y.bits)).map CompOpp =
    comparison_of_cmp (IEEEFloat.Spec.cmp X86Float.F32.fmt y.bits x.bits)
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

theorem of_intu_double :
    of_intu_doubleStatement := by
  intro n
  exact congrArg float32.mk (HW.f32_ofUInt32_via_f64 _)

private theorem toInt?_toF64 (lo hi : _root_.Int) (f : float32) :
    IEEEFloat.Spec.toInt? X86Float.F64.fmt lo hi (to_double f).bits =
      IEEEFloat.Spec.toInt? X86Float.F32.fmt lo hi f.bits :=
  X86Float.SSE.toInt?_convert (f := X86Float.F32.fmt) (g := X86Float.F64.fmt) (by decide) (by decide)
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