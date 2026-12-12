import CompCert4Lean.Allocator.ColoringInvariants
import CompCert4Lean.Allocator.XTLWF

/-!
# Stability of live-range splitting

At the end of `splitRanges`, the range maps are closed under the splitting rules: along every
edge the successor's `before` ranges are the predecessor's `after` ranges, ranges not defined
by an instruction run through it, definitions are the `after` ranges, uses are `before`
ranges, and the parameter ranges are the entry's `before` ranges (all up to `rangeRoot`).
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.SplitStable

open CompCert4Lean.Allocator ColoringInvariants

/-! ## Union-find -/

/-- Parent links point down: the representative search terminates at a root. -/
def DownP (p : Array Nat) : Prop := ∀ x, step p x ≤ x

/-- Equal representatives stay equal. -/
def Coarser (p p' : Array Nat) : Prop :=
  ∀ a b, rangeRoot p a = rangeRoot p b → rangeRoot p' a = rangeRoot p' b

theorem Coarser.refl (p : Array Nat) : Coarser p p := fun _ _ h => h

theorem Coarser.trans {a b c : Array Nat} (h1 : Coarser a b) (h2 : Coarser b c) : Coarser a c :=
  fun x y h => h2 x y (h1 x y h)

theorem step_ge {p : Array Nat} {x : Nat} (hx : p.size ≤ x) : step p x = x := by
  unfold step; rw [Array.getElem?_eq_none hx]; rfl

theorem forest_of_down {p : Array Nat} (h : DownP p) : Forest p.size p (p.size + 1) := by
  refine ⟨rfl, fun x => ?_, ⟨fun x => p.size - x, fun x hx => ⟨by show p.size - x < p.size + 1; omega,
    fun _ => ?_⟩⟩⟩
  · by_cases hx : x < p.size
    · exact .inl (Nat.lt_of_le_of_lt (h x) hx)
    · exact .inr (step_ge (by omega))
  · have h1 := h x
    have h2 : step p x ≠ x := hx
    have hl := nonroot_lt hx
    show p.size - x < p.size - step p x
    omega

theorem root_lt {p : Array Nat} (h : DownP p) {x : Nat} (hx : x < p.size) : rangeRoot p x < p.size :=
  rangeRoot_closed (· < p.size) p (fun y hy => Nat.lt_of_le_of_lt (h y) hy) x hx

theorem unify_spec {st : RangeState} (hd : DownP st.parents) {l r : Nat} (hl : l < st.parents.size)
    (hr : r < st.parents.size) :
    DownP (unifyRanges l r st).parents ∧ Coarser st.parents (unifyRanges l r st).parents ∧
      rangeRoot (unifyRanges l r st).parents l = rangeRoot (unifyRanges l r st).parents r ∧
      (unifyRanges l r st).parents.size = st.parents.size ∧
      (unifyRanges l r st).variables = st.variables ∧ (unifyRanges l r st).entries = st.entries := by
  unfold unifyRanges
  simp only
  split
  · rename_i he
    exact ⟨hd, Coarser.refl _, by simpa using he, rfl, rfl, rfl⟩
  · rename_i hne
    have hne' : rangeRoot st.parents l ≠ rangeRoot st.parents r := by simpa using hne
    have hF := forest_of_down hd
    have ra := hF.root l
    have rb := hF.root r
    have la := root_lt hd hl
    have lb := root_lt hd hr
    have hformula := fun x => hF.rangeRoot_set (left := min (rangeRoot st.parents l) (rangeRoot st.parents r))
      (right := max (rangeRoot st.parents l) (rangeRoot st.parents r))
      (by rcases Nat.le_total (rangeRoot st.parents l) (rangeRoot st.parents r) with h | h
          · rw [Nat.min_eq_left h]; exact ra
          · rw [Nat.min_eq_right h]; exact rb)
      (by rcases Nat.le_total (rangeRoot st.parents l) (rangeRoot st.parents r) with h | h
          · rw [Nat.max_eq_right h]; exact rb
          · rw [Nat.max_eq_left h]; exact ra)
      (by omega) (by omega) x
    refine ⟨?_, ?_, ?_, by simp, rfl, rfl⟩
    · intro z
      rw [step_set]
      split
      · rename_i hz; omega
      · exact hd z
    · intro a b hab
      rw [hformula a, hformula b, hab]
    · rw [hformula l, hformula r]
      have hmax : max (rangeRoot st.parents l) (rangeRoot st.parents r) < st.parents.size := by omega
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · rw [Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)]
        simp [Nat.ne_of_lt h, hmax, lb]
      · rw [Nat.max_eq_left (Nat.le_of_lt h), Nat.min_eq_right (Nat.le_of_lt h)]
        simp [Nat.ne_of_gt h, hmax, la]

theorem push_spec {p : Array Nat} (hd : DownP p) :
    DownP (p.push p.size) ∧ ∀ x, rangeRoot (p.push p.size) x = rangeRoot p x := by
  have hstep : ∀ z, step (p.push p.size) z = step p z := by
    intro z
    unfold step
    rw [Array.getElem?_push]
    split
    · rename_i hz; subst hz; rw [Array.getElem?_eq_none (Nat.le_refl _)]; rfl
    · rfl
  have hd' : DownP (p.push p.size) := fun z => by rw [hstep]; exact hd z
  have hiter : ∀ k x, iter (p.push p.size) k x = iter p k x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; show iter _ k _ = iter _ k _; rw [hstep, ih]
  refine ⟨hd', fun x => ?_⟩
  obtain ⟨k, hk⟩ := rangeRoot_reach p x
  have hF' := forest_of_down hd'
  have hF := forest_of_down hd
  exact hF'.rangeRoot_eq (by rw [hstep]; exact hF.step_root x) (k := k) (by rw [hiter]; exact hk)

end CompCert4Lean.Allocator.SplitStable
