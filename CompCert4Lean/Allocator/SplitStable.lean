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

/-! ## Merging range maps -/

def mergeStep (a : IndexMap × RangeState) (b : Nat × Nat) : IndexMap × RangeState :=
  match a.1[b.1]? with
  | none => (a.1.insert b.1 b.2, a.2)
  | some previous => (a.1, unifyRanges previous b.2 a.2)

theorem mergeRanges_eq (left right : IndexMap) (st : RangeState) :
    mergeRanges left right st = right.toList.foldl mergeStep (left, st) := by
  unfold mergeRanges
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  rfl

def Bounded (n : Nat) (m : IndexMap) : Prop := ∀ (k v : Nat), m[k]? = some v → v < n

theorem mergeFold_spec : ∀ (L : List (Nat × Nat)) (acc : IndexMap) (st : RangeState),
    DownP st.parents → Bounded st.parents.size acc → (∀ p ∈ L, p.2 < st.parents.size) →
    DownP (L.foldl mergeStep (acc, st)).2.parents ∧
      Coarser st.parents (L.foldl mergeStep (acc, st)).2.parents ∧
      (L.foldl mergeStep (acc, st)).2.parents.size = st.parents.size ∧
      (L.foldl mergeStep (acc, st)).2.variables = st.variables ∧
      (L.foldl mergeStep (acc, st)).2.entries = st.entries ∧
      (∀ (k v : Nat), acc[k]? = some v → (L.foldl mergeStep (acc, st)).1[k]? = some v) ∧
      (∀ p ∈ L, ∃ v, (L.foldl mergeStep (acc, st)).1[p.1]? = some v ∧
        rangeRoot (L.foldl mergeStep (acc, st)).2.parents v =
          rangeRoot (L.foldl mergeStep (acc, st)).2.parents p.2) ∧
      (∀ (k v : Nat), (L.foldl mergeStep (acc, st)).1[k]? = some v → acc[k]? = some v ∨ (k, v) ∈ L)
  | [], acc, st, hd, _, _ => by
      exact ⟨hd, Coarser.refl _, rfl, rfl, rfl, fun _ _ h => h, fun p hp => absurd hp (List.not_mem_nil),
        fun _ _ h => Or.inl h⟩
  | (k, w) :: L, acc, st, hd, hacc, hL => by
      simp only [List.foldl_cons]
      have hw : w < st.parents.size := hL _ (.head _)
      have hL' : ∀ p ∈ L, p.2 < st.parents.size := fun p hp => hL p (.tail _ hp)
      cases hk : acc[k]? with
      | none =>
          have hstep : mergeStep (acc, st) (k, w) = (acc.insert k w, st) := by
            simp [mergeStep, hk]
          rw [hstep]
          have hacc' : Bounded st.parents.size (acc.insert k w) := by
            intro k' v hv
            rw [Std.TreeMap.getElem?_insert] at hv
            split at hv
            · cases hv; exact hw
            · exact hacc _ _ hv
          obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := mergeFold_spec L (acc.insert k w) st hd hacc' hL'
          refine ⟨i1, i2, i3, i4, i5, fun k' v hv => i6 _ _ ?_, ?_, fun k' v hv => ?_⟩
          · rw [Std.TreeMap.getElem?_insert]
            split
            · rename_i he; simp at he; subst he; rw [hk] at hv; cases hv
            · exact hv
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨w, i6 _ _ (by simp), rfl⟩
            · exact i7 p hp
          · rcases i8 k' v hv with h | h
            · rw [Std.TreeMap.getElem?_insert] at h
              split at h
              · rename_i he; simp at he; subst he; cases h; exact .inr (.head _)
              · exact .inl h
            · exact .inr (.tail _ h)
      | some prev =>
          have hstep : mergeStep (acc, st) (k, w) = (acc, unifyRanges prev w st) := by
            simp [mergeStep, hk]
          rw [hstep]
          have hp : prev < st.parents.size := hacc _ _ hk
          obtain ⟨u1, u2, u3, u4, u5, u6⟩ := unify_spec hd hp hw
          obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := mergeFold_spec L acc _ u1 (u4 ▸ hacc)
            (fun p hp => u4 ▸ hL' p hp)
          refine ⟨i1, u2.trans i2, i3.trans u4, i4.trans u5, i5.trans u6, i6, ?_,
            fun k' v hv => (i8 k' v hv).imp id (List.Mem.tail _)⟩
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨prev, i6 _ _ hk, i2 _ _ u3⟩
          · exact i7 p hp

theorem merge_spec (left right : IndexMap) (st : RangeState) (hd : DownP st.parents)
    (hl : Bounded st.parents.size left) (hr : Bounded st.parents.size right) :
    DownP (mergeRanges left right st).2.parents ∧
      Coarser st.parents (mergeRanges left right st).2.parents ∧
      (mergeRanges left right st).2.parents.size = st.parents.size ∧
      (mergeRanges left right st).2.variables = st.variables ∧
      (mergeRanges left right st).2.entries = st.entries ∧
      (∀ (k v : Nat), left[k]? = some v → (mergeRanges left right st).1[k]? = some v) ∧
      (∀ (k w : Nat), right[k]? = some w → ∃ v, (mergeRanges left right st).1[k]? = some v ∧
        rangeRoot (mergeRanges left right st).2.parents v =
          rangeRoot (mergeRanges left right st).2.parents w) ∧
      (∀ (k v : Nat), (mergeRanges left right st).1[k]? = some v → left[k]? = some v ∨ right[k]? = some v) := by
  rw [mergeRanges_eq]
  have hmem : ∀ p ∈ right.toList, right[p.1]? = some p.2 := fun p hp =>
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := mergeFold_spec right.toList left st hd hl
    (fun p hp => hr _ _ (hmem p hp))
  refine ⟨i1, i2, i3, i4, i5, i6, fun k w hk => i7 (k, w)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk), fun k v hv => ?_⟩
  rcases i8 k v hv with h | h
  · exact .inl h
  · exact .inr (hmem _ h)

theorem bounded_merge {left right : IndexMap} {st : RangeState} {n : Nat} (hl : Bounded n left)
    (hr : Bounded n right)
    (h8 : ∀ (k v : Nat), (mergeRanges left right st).1[k]? = some v → left[k]? = some v ∨ right[k]? = some v) :
    Bounded n (mergeRanges left right st).1 := fun k v hv => by
  rcases h8 k v hv with h | h
  · exact hl _ _ h
  · exact hr _ _ h

end CompCert4Lean.Allocator.SplitStable
