import CompCert4Lean.Allocator.Complete.ColoringInvariants
import CompCert4Lean.Allocator.Complete.XTLWF

/-!
# Stability of live-range splitting

At the end of `splitRanges`, the range maps are closed under the splitting rules: along every
edge the successor's `before` ranges are the predecessor's `after` ranges, ranges not defined
by an instruction run through it, definitions are the `after` ranges, uses are `before`
ranges, and the parameter ranges are the entry's `before` ranges (all up to `rangeRoot`).
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.SplitStable

open CompCert4Lean.Allocator.Complete ColoringInvariants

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

theorem mergeFold_spec : ∀ (L : List (Nat × Nat)) (acc : IndexMap) (st : RangeState),
    DownP st.parents → MapBound st.parents.size acc → (∀ p ∈ L, p.2 < st.parents.size) →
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
          have hacc' : MapBound st.parents.size (acc.insert k w) := by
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
    (hl : MapBound st.parents.size left) (hr : MapBound st.parents.size right) :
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

theorem bounded_merge {left right R : IndexMap} {n : Nat} (hl : MapBound n left)
    (hr : MapBound n right)
    (h8 : ∀ (k v : Nat), R[k]? = some v → left[k]? = some v ∨ right[k]? = some v) :
    MapBound n R := fun k v hv => by
  rcases h8 k v hv with h | h
  · exact hl _ _ h
  · exact hr _ _ h

/-! ## One splitting step -/

/-- The splitting rules hold at `k` (up to the representatives of `p`). -/
def Stable (p : Array Nat) (E : Nat → RangeInfo) (k : Nat) : Prop :=
  (∀ s ∈ (E k).successors, ∀ (key i : Nat), (E s).before[key]? = some i →
      ∃ j, (E k).after[key]? = some j ∧ rangeRoot p j = rangeRoot p i) ∧
  (∀ (key j : Nat), (E k).after[key]? = some j → (E k).definitions.contains key = false →
      ∃ i, (E k).before[key]? = some i ∧ rangeRoot p i = rangeRoot p j) ∧
  (∀ (key d j : Nat), (E k).definitions[key]? = some d → (E k).after[key]? = some j →
      rangeRoot p d = rangeRoot p j) ∧
  (∀ (key u : Nat), (E k).uses[key]? = some u →
      ∃ i, (E k).before[key]? = some i ∧ rangeRoot p i = rangeRoot p u)

theorem stable_mono {p p' : Array Nat} {E E' : Nat → RangeInfo} {k : Nat} (hc : Coarser p p')
    (hk : E' k = E k)
    (hs : ∀ s ∈ (E k).successors, ∀ (key i : Nat), (E' s).before[key]? = some i →
      (E s).before[key]? = some i)
    (h : Stable p E k) : Stable p' E' k := by
  obtain ⟨hA, hB, hC, hD⟩ := h
  unfold Stable
  rw [hk]
  refine ⟨fun s hs' key i hi => ?_, fun key j hj hn => ?_,
    fun key d j hd hj => hc _ _ (hC key d j hd hj), fun key u hu => ?_⟩
  · obtain ⟨j, hj, hr⟩ := hA s hs' key i (hs s hs' key i hi); exact ⟨j, hj, hc _ _ hr⟩
  · obtain ⟨i, hi, hr⟩ := hB key j hj hn; exact ⟨i, hi, hc _ _ hr⟩
  · obtain ⟨i, hi, hr⟩ := hD key u hu; exact ⟨i, hi, hc _ _ hr⟩

theorem stable_empty {p : Array Nat} {E : Nat → RangeInfo} {k : Nat} (h : E k = {}) : Stable p E k := by
  unfold Stable
  rw [h]
  simp

theorem afterFold_spec : ∀ (L : List Nat) (acc : IndexMap) (cur : RangeState),
    DownP cur.parents → MapBound cur.parents.size acc →
    (∀ s, MapBound cur.parents.size (entryOf cur s).before) →
    DownP (L.foldl splitAfterStep (acc, cur)).2.parents ∧
      Coarser cur.parents (L.foldl splitAfterStep (acc, cur)).2.parents ∧
      (L.foldl splitAfterStep (acc, cur)).2.parents.size = cur.parents.size ∧
      (L.foldl splitAfterStep (acc, cur)).2.variables = cur.variables ∧
      (L.foldl splitAfterStep (acc, cur)).2.entries = cur.entries ∧
      MapBound cur.parents.size (L.foldl splitAfterStep (acc, cur)).1 ∧
      (∀ (key v : Nat), acc[key]? = some v → (L.foldl splitAfterStep (acc, cur)).1[key]? = some v) ∧
      (∀ s ∈ L, ∀ (key i : Nat), (entryOf cur s).before[key]? = some i →
        ∃ j, (L.foldl splitAfterStep (acc, cur)).1[key]? = some j ∧
          rangeRoot (L.foldl splitAfterStep (acc, cur)).2.parents j =
            rangeRoot (L.foldl splitAfterStep (acc, cur)).2.parents i)
  | [], acc, cur, hd, ha, _ =>
      ⟨hd, Coarser.refl _, rfl, rfl, rfl, ha, fun _ _ h => h, fun s hs => absurd hs List.not_mem_nil⟩
  | s :: L, acc, cur, hd, ha, hb => by
      simp only [List.foldl_cons]
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := merge_spec acc (entryOf cur s).before cur hd ha (hb s)
      have hstep : splitAfterStep (acc, cur) s = mergeRanges acc (entryOf cur s).before cur := rfl
      rw [hstep]
      have hbm : MapBound (mergeRanges acc (entryOf cur s).before cur).2.parents.size
          (mergeRanges acc (entryOf cur s).before cur).1 := by
        rw [m3]; exact bounded_merge ha (hb s) m8
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := afterFold_spec L _ _ m1 hbm
        (fun q => by rw [m3, entryOf_congr m5 q]; exact hb q)
      refine ⟨i1, m2.trans i2, i3.trans m3, i4.trans m4, i5.trans m5, by rw [← m3]; exact i6,
        fun key v hv => i7 _ _ (m6 _ _ hv), ?_⟩
      intro s' hs' key i hi
      rcases List.mem_cons.1 hs' with rfl | hs'
      · obtain ⟨v, hv, hr⟩ := m7 key i hi
        exact ⟨v, i7 _ _ hv, i2 _ _ hr⟩
      · exact i8 s' hs' key i (by rw [entryOf_congr m5 s']; exact hi)

def udStep (after : IndexMap) (state : RangeState) (p : Nat × Nat) : RangeState :=
  match after[p.1]? with
  | some liveRange => unifyRanges p.2 liveRange state
  | none => state

theorem unifyDefinitions_eq (entry : RangeInfo) (after : IndexMap) (state : RangeState) :
    unifyDefinitions entry after state = entry.definitions.toList.foldl (udStep after) state := rfl

theorem udFold_spec (after : IndexMap) : ∀ (L : List (Nat × Nat)) (cur : RangeState),
    DownP cur.parents → MapBound cur.parents.size after → (∀ p ∈ L, p.2 < cur.parents.size) →
    DownP (L.foldl (udStep after) cur).parents ∧
      Coarser cur.parents (L.foldl (udStep after) cur).parents ∧
      (L.foldl (udStep after) cur).parents.size = cur.parents.size ∧
      (L.foldl (udStep after) cur).variables = cur.variables ∧
      (L.foldl (udStep after) cur).entries = cur.entries ∧
      ∀ p ∈ L, ∀ (j : Nat), after[p.1]? = some j →
        rangeRoot (L.foldl (udStep after) cur).parents p.2 =
          rangeRoot (L.foldl (udStep after) cur).parents j
  | [], cur, hd, _, _ => ⟨hd, Coarser.refl _, rfl, rfl, rfl, fun p hp => absurd hp List.not_mem_nil⟩
  | (key, d) :: L, cur, hd, ha, hL => by
      simp only [List.foldl_cons]
      have hdl : d < cur.parents.size := hL _ (.head _)
      cases hk : after[key]? with
      | none =>
          have hs : udStep after cur (key, d) = cur := by simp [udStep, hk]
          rw [hs]
          obtain ⟨i1, i2, i3, i4, i5, i6⟩ := udFold_spec after L cur hd ha
            (fun p hp => hL p (.tail _ hp))
          refine ⟨i1, i2, i3, i4, i5, fun p hp j hj => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · simp only at hj; rw [hk] at hj; cases hj
          · exact i6 p hp j hj
      | some lr =>
          have hs : udStep after cur (key, d) = unifyRanges d lr cur := by simp [udStep, hk]
          rw [hs]
          have hlr : lr < cur.parents.size := ha _ _ hk
          obtain ⟨u1, u2, u3, u4, u5, u6⟩ := unify_spec hd hdl hlr
          obtain ⟨i1, i2, i3, i4, i5, i6⟩ := udFold_spec after L _ u1 (by rw [u4]; exact ha)
            (fun p hp => by rw [u4]; exact hL p (.tail _ hp))
          refine ⟨i1, u2.trans i2, i3.trans u4, i4.trans u5, i5.trans u6, fun p hp j hj => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · simp only at hj; rw [hk] at hj; cases hj; exact i2 _ _ u3
          · exact i6 p hp j hj

theorem across_get (entry : RangeInfo) (after : IndexMap) (key v : Nat)
    (hn : entry.definitions.contains key = false) (hv : after[key]? = some v) :
    (splitAcross entry after)[key]? = some v := by
  unfold splitAcross
  rw [Std.TreeMap.foldl_eq_foldl_keys]
  have hnk : key ∉ entry.definitions.keys := by
    rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]; simp [hn]
  generalize entry.definitions.keys = keys at hnk
  induction keys generalizing after with
  | nil => exact hv
  | cons k rest ih =>
      simp only [List.foldl_cons]
      have hne : k ≠ key := fun h => hnk (h ▸ List.mem_cons_self ..)
      refine ih _ ?_ (fun h => hnk (List.mem_cons_of_mem _ h))
      rw [Std.TreeMap.getElem?_erase]
      simp [hne, hv]

theorem contains_of_size {A B : IndexMap} (hsub : ∀ k, A.contains k = true → B.contains k = true)
    (hs : B.size = A.size) (k : Nat) (hk : B.contains k = true) : A.contains k = true := by
  cases hA : A.contains k
  · exfalso
    have hkB : k ∈ B.keys := by rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]; exact hk
    have h1 := nodup_length_le A.keys (B.keys.erase k) Std.TreeMap.nodup_keys (fun x hx => by
      have hxA : A.contains x = true := by
        rw [Std.TreeMap.contains_iff_mem, ← Std.TreeMap.mem_keys]; exact hx
      have hne : x ≠ k := fun h => by subst h; rw [hA] at hxA; cases hxA
      rw [List.mem_erase_of_ne hne, Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]
      exact hsub x hxA)
    rw [List.length_erase_of_mem hkB, Std.TreeMap.length_keys, Std.TreeMap.length_keys] at h1
    have hpos : 0 < B.keys.length := List.length_pos_of_mem hkB
    rw [Std.TreeMap.length_keys] at hpos
    omega
  · rfl

theorem core (st : RangeState) (m : Nat) (entry : RangeInfo) (he : st.entries[m]? = some entry)
    (hd : DownP st.parents) (hok : RangeOK st) :
    DownP (splitStep m st).1.parents ∧ Coarser st.parents (splitStep m st).1.parents ∧
      (∀ q, q ≠ m → entryOf (splitStep m st).1 q = entryOf st q) ∧
      ∃ b a : IndexMap, entryOf (splitStep m st).1 m = { entry with before := b, after := a } ∧
        (∀ s ∈ entry.successors, ∀ (key i : Nat), (entryOf st s).before[key]? = some i →
          ∃ j, a[key]? = some j ∧
            rangeRoot (splitStep m st).1.parents j = rangeRoot (splitStep m st).1.parents i) ∧
        (∀ (key j : Nat), a[key]? = some j → entry.definitions.contains key = false →
          ∃ i, b[key]? = some i ∧
            rangeRoot (splitStep m st).1.parents i = rangeRoot (splitStep m st).1.parents j) ∧
        (∀ (key d j : Nat), entry.definitions[key]? = some d → a[key]? = some j →
          rangeRoot (splitStep m st).1.parents d = rangeRoot (splitStep m st).1.parents j) ∧
        (∀ (key u : Nat), entry.uses[key]? = some u →
          ∃ i, b[key]? = some i ∧
            rangeRoot (splitStep m st).1.parents i = rangeRoot (splitStep m st).1.parents u) ∧
        ((splitStep m st).2 = false → ∀ (key i : Nat), b[key]? = some i → entry.before[key]? = some i) := by
  have hn : st.parents.size = st.variables.size := hok.parents_size
  have hbE : ∀ q, InfoBound st.parents.size (entryOf st q) := fun q => hn ▸ hok.entryOf q
  have hentry : entryOf st m = entry := by unfold entryOf; rw [he]; rfl
  have hEb := hbE m
  rw [hentry] at hEb
  have hmlt : m < st.entries.size := (Array.getElem?_eq_some_iff.mp he).1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ :=
    afterFold_spec entry.successors entry.after st hd hEb.2.1 (fun q => (hbE q).1)
  generalize hA : entry.successors.foldl splitAfterStep (entry.after, st) = A at a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨after, s1⟩ := A
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8
  have hsA : splitAfter entry st = (after, s1) := hA
  have hdefb : ∀ p ∈ entry.definitions.toList, p.2 < s1.parents.size := fun p hp => by
    rw [a3]; exact hEb.2.2.2 _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ :=
    udFold_spec after entry.definitions.toList s1 a1 (by rw [a3]; exact a6) hdefb
  rw [← unifyDefinitions_eq] at u1 u2 u3 u4 u5 u6
  generalize hU : unifyDefinitions entry after s1 = s2 at u1 u2 u3 u4 u5 u6
  have hacb : MapBound s2.parents.size (splitAcross entry after) := by
    rw [u3, a3]; exact splitAcross_bound entry after _ a6
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    merge_spec entry.before (splitAcross entry after) s2 u1 (by rw [u3, a3]; exact hEb.1) hacb
  generalize hF : mergeRanges entry.before (splitAcross entry after) s2 = F at f1 f2 f3 f4 f5 f6 f7 f8
  obtain ⟨b1, s3⟩ := F
  dsimp only at f1 f2 f3 f4 f5 f6 f7 f8
  have hb1 : MapBound s3.parents.size b1 := by
    rw [f3]; exact bounded_merge (by rw [u3, a3]; exact hEb.1) hacb f8
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    merge_spec b1 entry.uses s3 f1 hb1 (by rw [f3, u3, a3]; exact hEb.2.2.1)
  generalize hG : mergeRanges b1 entry.uses s3 = G at g1 g2 g3 g4 g5 g6 g7 g8
  obtain ⟨b2, s4⟩ := G
  dsimp only at g1 g2 g3 g4 g5 g6 g7 g8
  have hss : splitStep m st = ({ s4 with entries := s4.entries.set! m { entry with before := b2, after := after } },
      b2.size != entry.before.size) := by
    unfold splitStep
    rw [he]
    dsimp only
    rw [hsA]
    dsimp only
    rw [hU, hF]
    dsimp only
    rw [hG]
  rw [hss]
  dsimp only
  have hent : s4.entries = st.entries := g5.trans (f5.trans (u5.trans a5))
  have hset := fun q => entryOf_set s4 s4.entries m q { entry with before := b2, after := after }
    (by rw [hent]; exact hmlt)
  have hs4 : ∀ q, entryOf { s4 with entries := s4.entries } q = entryOf st q := fun q => entryOf_congr hent q
  have hc14 : Coarser s1.parents s4.parents := u2.trans (f2.trans g2)
  refine ⟨g1, a2.trans hc14, fun q hq => ?_, b2, after, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hset]; simp only [Ne.symm hq, ↓reduceIte]; exact hs4 q
  · rw [hset]; simp
  · intro s hs key i hi
    obtain ⟨j, hj, hr⟩ := a8 s hs key i hi
    exact ⟨j, hj, hc14 _ _ hr⟩
  · intro key j hj hnd
    obtain ⟨v, hv, hr⟩ := f7 key j (across_get entry after key j hnd hj)
    exact ⟨v, g6 _ _ hv, g2 _ _ hr⟩
  · intro key d j hd' hj
    exact (f2.trans g2) _ _ (u6 (key, d) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hd') j hj)
  · intro key u hu
    exact g7 key u hu
  · intro hf key i hi
    have hsz : b2.size = entry.before.size := by simpa using hf
    have hsub : ∀ k, entry.before.contains k = true → b2.contains k = true := by
      intro k hk
      have hk' : entry.before[k]?.isSome = true := by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk'
      rw [Std.TreeMap.contains_eq_isSome_getElem?, g6 _ _ (f6 _ _ hv)]; rfl
    have hc : entry.before.contains key = true :=
      contains_of_size hsub hsz key (by rw [Std.TreeMap.contains_eq_isSome_getElem?, hi]; rfl)
    have hc' : entry.before[key]?.isSome = true := by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc'
    have := g6 _ _ (f6 _ _ hv)
    rw [hi] at this
    cases this
    exact hv

/-! ## The fixpoint -/

/-- Every edge is recorded as a predecessor link. -/
def Links (st : RangeState) : Prop :=
  ∀ k s, s ∈ (entryOf st k).successors → s < st.entries.size → k ∈ (entryOf st s).predecessors

def FI (st : RangeState) : Prop := RangeOK st ∧ DownP st.parents ∧ Links st

theorem step_stable (st : RangeState) (m : Nat) (hF : FI st) :
    FI (splitStep m st).1 ∧
      (entryOf (splitStep m st).1 m).predecessors = (entryOf st m).predecessors ∧
      ((splitStep m st).2 = true → m < st.entries.size) ∧
      (∀ k, Stable st.parents (entryOf st) k → k ≠ m →
        ((splitStep m st).2 = true → m ∉ (entryOf st k).successors) →
        Stable (splitStep m st).1.parents (entryOf (splitStep m st).1) k) ∧
      (((splitStep m st).2 = true → m ∉ (entryOf st m).successors) →
        Stable (splitStep m st).1.parents (entryOf (splitStep m st).1) m) := by
  obtain ⟨hok, hd, hl⟩ := hF
  obtain ⟨b1, b2, b3, b4⟩ := splitStep_bound m st hok
  have hFI : DownP (splitStep m st).1.parents → FI (splitStep m st).1 := fun hd' => by
    refine ⟨b1, hd', fun k s hs hlt => ?_⟩
    rw [(b3 k).2.2.1] at hs
    rw [(b3 s).2.2.2.1]
    exact hl k s hs (b4 ▸ hlt)
  cases he : st.entries[m]? with
  | none =>
      have hsn := splitStep_none st m he
      rw [hsn]
      dsimp only
      refine ⟨⟨hok, hd, hl⟩, rfl, ?_, fun k hk _ _ => hk, fun _ => stable_empty ?_⟩
      · intro h; cases h
      · unfold entryOf; rw [he]; rfl
  | some entry =>
      obtain ⟨c1, c2, c3, b, a, c4, cA, cB, cC, cD, cS⟩ := core st m entry he hd hok
      have hentry : entryOf st m = entry := by unfold entryOf; rw [he]; rfl
      have hmlt : m < st.entries.size := (Array.getElem?_eq_some_iff.mp he).1
      have hsub : ∀ s, (s = m → (splitStep m st).2 = false) → ∀ (key i : Nat),
          (entryOf (splitStep m st).1 s).before[key]? = some i → (entryOf st s).before[key]? = some i := by
        intro s hs key i hi
        by_cases hsm : s = m
        · subst hsm; rw [c4] at hi; rw [hentry]; exact cS (hs rfl) key i hi
        · rw [c3 s hsm] at hi; exact hi
      refine ⟨hFI c1, (b3 m).2.2.2.1, fun _ => hmlt, fun k hk hkm hc => ?_, fun hc => ?_⟩
      · refine stable_mono c2 (c3 k hkm) (fun s hs => hsub s (fun hsm => ?_)) hk
        subst hsm
        cases h : (splitStep s st).2
        · rfl
        · exact absurd hs (hc h)
      · unfold Stable
        rw [c4]
        refine ⟨fun s hs key i hi => cA s hs key i (hsub s (fun hsm => ?_) key i hi), cB, cC, cD⟩
        subst hsm
        cases h : (splitStep s st).2
        · rfl
        · rw [hentry] at hc; exact absurd hs (hc h)

def requeue (L : List Nat) (acc : List Nat × IndexSet) : List Nat × IndexSet :=
  L.foldl (fun acc p => if acc.2.contains p then acc else (p :: acc.1, acc.2.insert p)) acc

theorem requeue_cons (x : Nat) (L : List Nat) (acc : List Nat × IndexSet) :
    requeue (x :: L) acc = requeue L (if acc.2.contains x then acc else (x :: acc.1, acc.2.insert x)) := rfl

theorem requeue_spec : ∀ (L P : List Nat) (Q : IndexSet), (∀ p, Q.contains p = true → p ∈ P) →
    (∀ p, (requeue L (P, Q)).2.contains p = true → p ∈ (requeue L (P, Q)).1) ∧
      (∀ p ∈ P, p ∈ (requeue L (P, Q)).1) ∧ (∀ p ∈ L, p ∈ (requeue L (P, Q)).1)
  | [], P, Q, h => ⟨h, fun _ h => h, fun p hp => absurd hp List.not_mem_nil⟩
  | x :: L, P, Q, h => by
      by_cases hx : Q.contains x = true
      · have he : requeue (x :: L) (P, Q) = requeue L (P, Q) := by rw [requeue_cons]; simp [hx]
        rw [he]
        obtain ⟨r1, r2, r3⟩ := requeue_spec L P Q h
        refine ⟨r1, r2, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact r2 _ (h _ hx)
        · exact r3 p hp
      · have he : requeue (x :: L) (P, Q) = requeue L (x :: P, Q.insert x) := by
          rw [requeue_cons]; simp [hx]
        rw [he]
        obtain ⟨r1, r2, r3⟩ := requeue_spec L (x :: P) (Q.insert x) (fun p hp => by
          rw [Std.TreeSet.contains_insert] at hp
          rcases Bool.or_eq_true_iff.mp hp with hp | hp
          · have : x = p := by simpa using hp
            subst this; exact .head _
          · exact .tail _ (h p hp))
        refine ⟨r1, fun p hp => r2 _ (.tail _ hp), fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact r2 _ (.head _)
        · exact r3 p hp

theorem splitFixpoint_cons (index : Nat) (pending : List Nat) (queued : IndexSet) (st : RangeState)
    (hinv : SplitInv st) :
    splitFixpoint (index :: pending) queued st hinv =
      if (splitStep index st).2 = true then
        splitFixpoint (requeue (entryOf (splitStep index st).1 index).predecessors
            (pending, queued.erase index)).1
          (requeue (entryOf (splitStep index st).1 index).predecessors (pending, queued.erase index)).2
          (splitStep index st).1 ((splitStep_spec st hinv index).2.2.1)
      else splitFixpoint pending (queued.erase index) (splitStep index st).1
        ((splitStep_spec st hinv index).2.2.1) := by
  rw [splitFixpoint]
  rfl

theorem fixpoint_stable : ∀ (bound : Nat) (pending : List Nat) (queued : IndexSet) (st : RangeState)
    (hinv : SplitInv st), splitPotential st < bound → FI st →
    (∀ p, queued.contains p = true → p ∈ pending) →
    (∀ k, k ∉ pending → Stable st.parents (entryOf st) k) →
    FI (splitFixpoint pending queued st hinv) ∧
      ∀ k, Stable (splitFixpoint pending queued st hinv).parents
        (entryOf (splitFixpoint pending queued st hinv)) k
  | 0, _, _, _, _, hlt, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | bound + 1, pending, queued, st, hinv, hlt, hF, hQ, hS => by
      induction pending generalizing queued st with
      | nil => rw [splitFixpoint]; exact ⟨hF, fun k => hS k List.not_mem_nil⟩
      | cons m pending ih =>
          rw [splitFixpoint_cons]
          obtain ⟨t1, t2, t3, t4, t5⟩ := step_stable st m hF
          have hQ' : ∀ p, (queued.erase m).contains p = true → p ∈ pending := by
            intro p hp
            rw [Std.TreeSet.contains_erase] at hp
            obtain ⟨hne, hp⟩ := Bool.and_eq_true_iff.mp hp
            have hne' : m ≠ p := by simpa using hne
            rcases List.mem_cons.1 (hQ p hp) with h | h
            · exact absurd h.symm hne'
            · exact h
          have hSk : ∀ k, k ≠ m → k ∉ pending → Stable st.parents (entryOf st) k := fun k h1 h2 =>
            hS k (fun h => by
              rcases List.mem_cons.1 h with h | h
              · exact h1 h
              · exact h2 h)
          split
          · rename_i hc
            obtain ⟨r1, r2, r3⟩ := requeue_spec (entryOf (splitStep m st).1 m).predecessors pending
              (queued.erase m) hQ'
            refine fixpoint_stable bound _ _ _ _
              (Nat.lt_of_lt_of_le (splitPotential_step_lt st hinv m hc) (Nat.le_of_lt_succ hlt)) t1 r1 ?_
            intro k hk
            have hpred : ∀ j, j ∈ (entryOf st m).predecessors →
                j ∈ (requeue (entryOf (splitStep m st).1 m).predecessors (pending, queued.erase m)).1 :=
              fun j hj => r3 j (by rw [t2]; exact hj)
            by_cases hkm : k = m
            · subst hkm
              exact t5 (fun _ hs => hk (hpred k (hF.2.2 k k hs (t3 hc))))
            · exact t4 k (hSk k hkm (fun h => hk (r2 k h))) hkm
                (fun _ hs => hk (hpred k (hF.2.2 k m hs (t3 hc))))
          · rename_i hc
            have hc' : (splitStep m st).2 = false := by simpa using hc
            refine ih _ _ _ (by rw [splitPotential_step st hinv m hc']; exact hlt) t1 hQ' ?_
            intro k hk
            by_cases hkm : k = m
            · subst hkm; exact t5 (fun h => by rw [hc'] at h; cases h)
            · exact t4 k (hSk k hkm hk) hkm (fun h => by rw [hc'] at h; cases h)

/-! ## Whole splitting -/

def arStep (types : Backend.RTLtyping.regenv) (acc : IndexMap × RangeState) (register : Backend.Registers.reg) :
    IndexMap × RangeState :=
  if acc.1.contains (regKey register) then acc
  else (acc.1.insert (regKey register) (newRange (types register) acc.2).1, (newRange (types register) acc.2).2)

theorem addRanges_eq (types : Backend.RTLtyping.regenv) (registers : List Backend.Registers.reg)
    (state : RangeState) : addRanges types registers state = registers.foldl (arStep types) ({}, state) := rfl

def SizeEq (st : RangeState) : Prop := st.parents.size = st.variables.size

theorem arFold_spec (types : Backend.RTLtyping.regenv) : ∀ (L : List Backend.Registers.reg)
    (acc : IndexMap × RangeState), SizeEq acc.2 → DownP acc.2.parents →
    SizeEq (L.foldl (arStep types) acc).2 ∧ DownP (L.foldl (arStep types) acc).2.parents ∧
      ∀ x, rangeRoot (L.foldl (arStep types) acc).2.parents x = rangeRoot acc.2.parents x
  | [], _, hs, hd => ⟨hs, hd, fun _ => rfl⟩
  | r :: L, acc, hs, hd => by
      simp only [List.foldl_cons]
      by_cases hc : acc.1.contains (regKey r) = true
      · have he : arStep types acc r = acc := by simp [arStep, hc]
        rw [he]; exact arFold_spec types L acc hs hd
      · have he : (arStep types acc r).2 = (newRange (types r) acc.2).2 := by simp [arStep, hc]
        have hp : (newRange (types r) acc.2).2.parents = acc.2.parents.push acc.2.parents.size := by
          simp only [newRange]; rw [hs]
        obtain ⟨p1, p2⟩ := push_spec hd
        have hs' : SizeEq (arStep types acc r).2 := by
          rw [he]; unfold SizeEq; simp only [newRange, Array.size_push]; rw [hs]
        have hd' : DownP (arStep types acc r).2.parents := by rw [he, hp]; exact p1
        obtain ⟨i1, i2, i3⟩ := arFold_spec types L _ hs' hd'
        refine ⟨i1, i2, fun x => ?_⟩
        rw [i3, he, hp, p2]

theorem addRanges_down (types : Backend.RTLtyping.regenv) (registers : List Backend.Registers.reg)
    (st : RangeState) (hs : SizeEq st) (hd : DownP st.parents) :
    SizeEq (addRanges types registers st).2 ∧ DownP (addRanges types registers st).2.parents ∧
      ∀ x, rangeRoot (addRanges types registers st).2.parents x = rangeRoot st.parents x := by
  rw [addRanges_eq]; exact arFold_spec types registers _ hs hd

theorem record_down (types : Backend.RTLtyping.regenv) (indices : Std.HashMap Nat Nat) :
    ∀ (L : List (Backend.RTL.node × Backend.RTL.instruction)) (st : RangeState), SizeEq st → DownP st.parents →
      SizeEq (L.foldl (recordStep types indices) st) ∧ DownP (L.foldl (recordStep types indices) st).parents
  | [], _, hs, hd => ⟨hs, hd⟩
  | pair :: L, st, hs, hd => by
      simp only [List.foldl_cons]
      obtain ⟨a1, a2, -⟩ := addRanges_down types (Backend.RTL.instr_uses pair.2) st hs hd
      obtain ⟨b1, b2, -⟩ := addRanges_down types (Backend.RTL.instr_defs pair.2).toList _ a1 a2
      exact record_down types indices L _ b1 b2

theorem splitStart_down : DownP splitStart.parents := by
  intro x
  unfold step
  simp only [splitStart, List.getElem?_toArray]
  cases h : (List.range splitStartVariables.size)[x]? with
  | none => simp
  | some v =>
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
      simp only [List.getElem_range] at heq
      simp [heq]

/-- **Splitting is stable.** At the end of `splitRanges`, every entry satisfies the splitting
rules (`Stable`) and the parameter ranges are the entry's `before` ranges, up to `rangeRoot`. -/
theorem splitRanges_stable (source : Backend.RTL.function) (types : Backend.RTLtyping.regenv)
    (instructions : Array (Backend.RTL.node × Backend.RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) :
    DownP (splitRanges source types instructions indices entry).1.parents ∧
      (∀ k, Stable (splitRanges source types instructions indices entry).1.parents
        (entryOf (splitRanges source types instructions indices entry).1) k) ∧
      ∀ (key p i : Nat), (splitRanges source types instructions indices entry).2[key]? = some p →
        (entryOf (splitRanges source types instructions indices entry).1 entry).before[key]? = some i →
        rangeRoot (splitRanges source types instructions indices entry).1.parents p =
          rangeRoot (splitRanges source types instructions indices entry).1.parents i := by
  rw [_root_.CompCert4Lean.Allocator.Complete.splitRanges_eq]
  simp only
  generalize hrecorded : instructions.toList.foldl (recordStep types indices) splitStart = recorded
  have hrec : RecordInv indices instructions.toList recorded := by
    rw [← hrecorded]
    simpa using record_foldl types indices instructions.toList [] splitStart
      ⟨splitStart_ok, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨rok, rsize, rfacts⟩ := hrec
  have rdown : DownP recorded.parents := by
    rw [← hrecorded]
    exact (record_down types indices _ _ splitStart_ok.parents_size splitStart_down).2
  have rpreds : ∀ query, (entryOf recorded query).predecessors = [] := by
    intro query
    by_cases hq : query < instructions.toList.length
    · exact (rfacts query hq).2.1
    · unfold CompCert4Lean.Allocator.Complete.entryOf
      rw [Array.getElem?_eq_none (by omega)]; rfl
  generalize hlinked : linkAll recorded (List.range' 0 recorded.entries.size) = linked
  obtain ⟨l1, l2, l3⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => by simp [rpreds q] at hp) (by simp)
  rw [hlinked] at l1 l2 l3
  have lok : RangeOK linked := rok.of_sameButPreds l1
  have iok : RangeOK (splitInitial linked) := by
    refine ⟨lok.parents_size, lok.parents_lt, lok.machine, fun info hinfo => ?_, lok.notStack⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.entries original horiginal
    exact ⟨this.2.2.1, MapBound.empty _, this.2.2.1, this.2.2.2⟩
  have idown : DownP (splitInitial linked).parents := by
    show DownP linked.parents
    rw [l1.2.1]; exact rdown
  have ilinks : Links (splitInitial linked) := by
    intro j s hs hlt
    rw [entryOf_splitInitial] at hs ⊢
    simp only at hs ⊢
    have hlt' : s < recorded.entries.size := by
      simp only [splitInitial, Array.size_map] at hlt; rw [← l1.2.2.1]; exact hlt
    rw [(l1.2.2.2 j).2.2.2.2] at hs
    by_cases hj : j < recorded.entries.size
    · exact l3 j (by simp [List.mem_range']; omega) s hs hlt'
    · exfalso
      unfold CompCert4Lean.Allocator.Complete.entryOf at hs
      rw [Array.getElem?_eq_none (by omega)] at hs
      simp at hs
  obtain ⟨hFI, hstab⟩ := fixpoint_stable (splitPotential (splitInitial linked) + 1)
    (List.range linked.entries.size).reverse (setOfList (List.range linked.entries.size).reverse)
    (splitInitial linked) (splitInitial_inv linked) (Nat.lt_succ_self _) ⟨iok, idown, ilinks⟩
    (fun p hp => contains_setOfList _ p hp)
    (fun k hk => stable_empty (by
      unfold CompCert4Lean.Allocator.Complete.entryOf
      rw [Array.getElem?_eq_none]
      · rfl
      · simp only [splitInitial, Array.size_map]
        simp only [List.mem_reverse, List.mem_range] at hk
        omega))
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at hFI hstab
  obtain ⟨fok, fdown, -⟩ := hFI
  obtain ⟨a1, a2, a3, a4, a5⟩ := addRanges_spec types source.fn_params fixed fok
  obtain ⟨d1, d2, d3⟩ := addRanges_down types source.fn_params fixed fok.parents_size fdown
  have hsz : (addRanges types source.fn_params fixed).2.parents.size =
      (addRanges types source.fn_params fixed).2.variables.size := a1.parents_size
  have hbefore : MapBound (addRanges types source.fn_params fixed).2.parents.size
      (fixed.entries[entry]?.getD {}).before := by
    rw [hsz]; exact (fok.entryOf entry).1.mono a2
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := merge_spec _ _ _ d2 (by rw [hsz]; exact a4) hbefore
  have hent : ∀ q, entryOf (mergeRanges (addRanges types source.fn_params fixed).1
      (fixed.entries[entry]?.getD {}).before (addRanges types source.fn_params fixed).2).2 q =
      entryOf fixed q := fun q => entryOf_congr (m5.trans a3) q
  have hc : Coarser fixed.parents (mergeRanges (addRanges types source.fn_params fixed).1
      (fixed.entries[entry]?.getD {}).before (addRanges types source.fn_params fixed).2).2.parents :=
    fun x y hxy => m2 x y (by rw [d3, d3]; exact hxy)
  refine ⟨m1, fun k => stable_mono hc (hent k) (fun s _ key i hi => by rw [hent] at hi; exact hi)
    (hstab k), fun key p i hp hi => ?_⟩
  rw [hent] at hi
  obtain ⟨v, hv, hr⟩ := m7 key i hi
  rw [m6 key p hp] at hv
  cases hv
  exact hr

/-! ## Definition keys -/

theorem arFold_keys (types : Backend.RTLtyping.regenv) (key : Nat) : ∀ (L : List Backend.Registers.reg)
    (acc : IndexMap × RangeState), (L.foldl (arStep types) acc).1.contains key = true →
    acc.1.contains key = true ∨ ∃ r ∈ L, regKey r = key
  | [], _, h => .inl h
  | r :: L, acc, h => by
      simp only [List.foldl_cons] at h
      rcases arFold_keys types key L _ h with h | h
      · unfold arStep at h
        split at h
        · exact .inl h
        · rw [mapContains_insert] at h
          rcases Bool.or_eq_true_iff.mp h with h | h
          · exact .inr ⟨r, .head _, by simpa using h⟩
          · exact .inl h
      · obtain ⟨r', hr', he⟩ := h
        exact .inr ⟨r', .tail _ hr', he⟩

theorem arFold_entries (types : Backend.RTLtyping.regenv) : ∀ (L : List Backend.Registers.reg)
    (acc : IndexMap × RangeState), (L.foldl (arStep types) acc).2.entries = acc.2.entries
  | [], _ => rfl
  | r :: L, acc => by
      simp only [List.foldl_cons]
      rw [arFold_entries types L]
      unfold arStep; split <;> rfl

theorem addRanges_keys (types : Backend.RTLtyping.regenv) (L : List Backend.Registers.reg)
    (st : RangeState) (key : Nat) (h : (addRanges types L st).1.contains key = true) :
    ∃ r ∈ L, regKey r = key := by
  rw [addRanges_eq] at h
  rcases arFold_keys types key L _ h with h | h
  · simp at h
  · exact h

theorem addRanges_entries (types : Backend.RTLtyping.regenv) (L : List Backend.Registers.reg)
    (st : RangeState) : (addRanges types L st).2.entries = st.entries := by
  rw [addRanges_eq]; exact arFold_entries types L _

def DI (done : List (Backend.RTL.node × Backend.RTL.instruction)) (st : RangeState) : Prop :=
  st.entries.size = done.length ∧ ∀ k key, (entryOf st k).definitions.contains key = true →
    ∃ hk : k < done.length, ∃ r ∈ (Backend.RTL.instr_defs done[k].2).toList, regKey r = key

theorem record_defs (types : Backend.RTLtyping.regenv) (indices : Std.HashMap Nat Nat) :
    ∀ (rest done : List (Backend.RTL.node × Backend.RTL.instruction)) (st : RangeState),
      DI done st → DI (done ++ rest) (rest.foldl (recordStep types indices) st)
  | [], done, st, h => by simpa using h
  | pair :: rest, done, st, h => by
      have h1 : DI (done ++ [pair]) (recordStep types indices st pair) := by
        obtain ⟨hs, hk⟩ := h
        have he : (addRanges types (Backend.RTL.instr_defs pair.2).toList
            (addRanges types (Backend.RTL.instr_uses pair.2) st).2).2.entries = st.entries := by
          rw [addRanges_entries, addRanges_entries]
        refine ⟨by simp [recordStep, he, hs], fun k key hc => ?_⟩
        unfold recordStep at hc
        rw [entryOf_push] at hc
        rw [he] at hc
        split at hc
        · rename_i hlt
          obtain ⟨hk', r, hr, hre⟩ := hk k key hc
          refine ⟨by simp; omega, r, ?_, hre⟩
          rw [List.getElem_append_left hk']; exact hr
        · split at hc
          · rename_i heq
            subst heq
            obtain ⟨r, hr, hre⟩ := addRanges_keys _ _ _ _ hc
            refine ⟨by simp; omega, r, ?_, hre⟩
            rw [List.getElem_append_right (by omega)]
            simpa [hs] using hr
          · simp at hc
      have := record_defs types indices rest (done ++ [pair]) _ h1
      simpa using this

theorem splitRanges_defs (source : Backend.RTL.function) (types : Backend.RTLtyping.regenv)
    (instructions : Array (Backend.RTL.node × Backend.RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) (k key : Nat)
    (hc : (entryOf (splitRanges source types instructions indices entry).1 k).definitions.contains key = true) :
    ∃ hk : k < instructions.size, ∃ r ∈ (Backend.RTL.instr_defs instructions[k].2).toList, regKey r = key := by
  rw [_root_.CompCert4Lean.Allocator.Complete.splitRanges_eq] at hc
  simp only at hc
  generalize hrecorded : instructions.toList.foldl (recordStep types indices) splitStart = recorded at hc
  have hrec : DI instructions.toList recorded := by
    rw [← hrecorded]
    simpa using record_defs types indices instructions.toList [] splitStart
      ⟨by simp [splitStart], fun k key h => by
        unfold CompCert4Lean.Allocator.Complete.entryOf at h
        rw [Array.getElem?_eq_none (by simp [splitStart])] at h
        simp at h⟩
  generalize hlinked : linkAll recorded (List.range' 0 recorded.entries.size) = linked at hc
  obtain ⟨l1, -, -⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => .inr hp) (by simp)
  rw [hlinked] at l1
  have hP := splitFixpoint_preserves
    (fun st => ∀ q, (entryOf st q).definitions = (entryOf (splitInitial linked) q).definitions)
    (fun index st _ hst q => by
      rw [← hst q]
      cases he : st.entries[index]? with
      | none => rw [splitStep_none st index he]
      | some e =>
          obtain ⟨b, a, h1, -⟩ := splitStep_shape st index e he
          have hlt : index < st.entries.size := (Array.getElem?_eq_some_iff.mp he).1
          have := entryOf_set (splitStep index st).1 st.entries index q { e with before := b, after := a } hlt
          rw [← h1] at this
          rw [entryOf_congr (other := (splitStep index st).1) rfl q, this]
          split
          · rename_i hq; subst hq
            unfold CompCert4Lean.Allocator.Complete.entryOf; rw [he]; rfl
          · rfl)
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _) (fun _ => rfl)
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at hP hc
  have hent : (mergeRanges (addRanges types source.fn_params fixed).1
      (fixed.entries[entry]?.getD {}).before (addRanges types source.fn_params fixed).2).2.entries =
      fixed.entries := (mergeRanges_spec _ _ _).1.trans (addRanges_entries _ _ _)
  rw [entryOf_congr hent k, hP k, entryOf_splitInitial] at hc
  simp only at hc
  rw [(l1.2.2.2 k).2.2.2.1] at hc
  obtain ⟨hk, r, hr, hre⟩ := hrec.2 k key hc
  exact ⟨by simpa using hk, r, by simpa using hr, hre⟩

end CompCert4Lean.Allocator.Complete.SplitStable
