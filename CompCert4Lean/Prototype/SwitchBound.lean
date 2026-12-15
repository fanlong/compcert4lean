import CompCert4Lean.Prototype.Services
import CompCert4Lean.Backend.Selectiontyping

/-!
# The prototype switch compiler meets RTL's jumptable bound

`compileSwitchComplete` emits at most one jumptable, of `span + 1` entries, and only
when `span < 2^30 - 1`. So every table has at most `2^30 - 1` entries, and
`4 * length ≤ Int.max_unsigned` holds as `wt_Ijumptable` requires. This
discharges `Selectiontyping.SwitchOk` for the prototype's oracle.
-/

namespace CompCert4Lean.Prototype

open Common.Switch Backend.Selectiontyping
open Foundation.Numbers.Rocq.Coq

theorem intOfZ_list_length_z_aux {α : Type} (l : List α) (n : Z) :
    intOfZ (Lib.Coqlib.list_length_z_aux l n) = intOfZ n + l.length := by
  induction l generalizing n with
  | nil => simp [Lib.Coqlib.list_length_z_aux]
  | cons a tl ih =>
      simp only [Lib.Coqlib.list_length_z_aux, ih, ZArith.BinInt.Z.succ,
        ZArith.BinInt.Z.add, intOfZ_zOfInt, List.length_cons]
      have hone : intOfZ (Zpos xH) = 1 := rfl
      rw [hone]; omega

theorem intOfZ_list_length_z {α : Type} (l : List α) :
    intOfZ (Lib.Coqlib.list_length_z l) = l.length := by
  rw [Lib.Coqlib.list_length_z, intOfZ_list_length_z_aux]; simp [intOfZ]

theorem switchTree_bounded (fuel default : Nat) (cases : table) (lo hi : Int) :
    TreeBounded (switchTree fuel default cases lo hi) := by
  induction fuel generalizing cases lo hi with
  | zero =>
      simp only [switchTree]
      induction cases with
      | nil => trivial
      | cons c cs ih => exact ih
  | succ fuel ih =>
      unfold switchTree
      split
      · trivial
      · split <;> trivial
      · split <;> trivial
      · split <;> trivial
      · dsimp only
        split
        · trivial
        · exact ⟨ih _ _ _, ih _ _ _⟩

theorem intOfZ_max_unsigned :
    intOfZ Lib.Integers.Int.max_unsigned = 4294967295 := by decide

theorem compileSwitchComplete_bounded (modulus : Z) (default : Nat) (cases : table) :
    TreeBounded (compileSwitchComplete modulus default cases) := by
  unfold compileSwitchComplete compileSwitchWith
  simp only
  split
  · split
    · rename_i h
      refine ⟨?_, trivial⟩
      simp only [ZArith.BinInt.Z.le, ZArith.BinInt.Z.mul, intOfZ_zOfInt,
        intOfZ_list_length_z, List.length_map, List.length_range, intOfZ_max_unsigned]
      have h4 : intOfZ (ZArith.BinInt.Z.of_nat 4) = 4 := by decide
      rw [h4]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · exact switchTree_bounded _ _ _ _ _
  · trivial

theorem selectionForComplete_switchOk (configuration : Config.CompilerConfig) :
    SwitchOk (selectionForComplete configuration) :=
  fun m dfl cases _ => compileSwitchComplete_bounded m dfl cases

end CompCert4Lean.Prototype
