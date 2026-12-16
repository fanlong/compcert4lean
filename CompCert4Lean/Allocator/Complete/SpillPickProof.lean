import CompCert4Lean.Allocator.Complete.ColorCoverProof
import CompCert4Lean.Allocator.Complete.Degenerate

/-!
# Under `Degenerate`, the spill branch picks a spillable node

`cheaperSpill` prefers spillable nodes. So an unspillable spill choice means every active
node is unspillable and has degree at least its capacity. Take the active node `u` of least rank.
Its counted neighbours are registers or active (hence unspillable) nodes. The invariant `PInv`
shows they are neighbours of `u` in the initial graph `g0`, and competitors in the sense of
`Degenerate`. So `degree u` is at most the number of competitors, which is below capacity, a
contradiction.

`PInv` tracks, for an active, unspillable, unfixed node `u`:
* its unspillable mark comes from `g0`: a merge survivor that is not precoloured is spillable,
  because `canCoalesce` requires both sides spillable;
* its unspillable, unfixed neighbours are `g0` neighbours: merges only add the survivor `left`;
* a register neighbour of its class is a `g0` neighbour, unless `degree u < capacity`. A merge
  into a register passes `george`, and degrees of other nodes never rise.
-/

namespace CompCert4Lean.Allocator.Complete.SpillPickProof

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.Provenance
open CompCert4Lean.Allocator.Complete.SelectBoundProof CompCert4Lean.Allocator.Complete.ColorCoverProof
open CompCert4Lean.Allocator.Complete.Degenerate
open Common.AST Backend.Locations X86.Machregs

/-- Counting over sets: if every counted element of `S` is a counted element of `T` (up to a
map `f`), `S` counts no more. -/
theorem countP_cover (f : Nat → Nat) (p q : Nat → Bool) (S T : IndexSet)
    (h : ∀ y, S.contains y = true → p y = true → ∃ x, T.contains x = true ∧ q x = true ∧ f x = y) :
    S.toList.countP p ≤ T.toList.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine length_le_of_cover f _ _ ((nodup_toList S).filter _) fun y hy => ?_
  rw [List.mem_filter, mem_toList_contains] at hy
  obtain ⟨x, hx, hq, hf⟩ := h y hy.1 hy.2
  exact ⟨x, by rw [List.mem_filter, mem_toList_contains]; exact ⟨hx, hq⟩, hf⟩

/-- Shrinking the active set does not raise a true degree. -/
theorem uncached_le_of_sub (function : XFunction) {s s' : ColoringState} (hg : s'.graph = s.graph)
    (ha : ∀ x, s'.active.contains x = true → s.active.contains x = true) (u : Nat) :
    uncachedDegree context function s' u ≤ uncachedDegree context function s u := by
  rw [uncached_eq, uncached_eq, hg]
  refine countP_cover id _ _ _ _ fun y hy hp => ⟨y, hy, ?_, rfl⟩
  unfold Counts at hp ⊢
  split at hp
  · exact hp
  · exact hp
  · simp only [Bool.and_eq_true] at hp ⊢; exact ⟨ha y hp.1, hp.2⟩

/-- The invariant behind the spill step. -/
structure PInv (context : AllocationContext) (function : XFunction) (g0 : Interference)
    (s : ColoringState) : Prop where
  pres : ∀ x, s.active.contains x = true → g0.present.contains x = true
  mark : ∀ u, precolored function u = false → unsp s u = true →
    (g0.costs[u]?.getD {}).unspillable = true
  nbr : ∀ u w, s.active.contains u = true → unsp s u = true → precolored function u = false →
    (adj s.graph u).contains w = true → precolored function w = false → unsp s w = true →
    (adj g0 u).contains w = true
  reg : ∀ u w, s.active.contains u = true → unsp s u = true → precolored function u = false →
    precolored function w = true →
    Counts context function s.graph s.active (nodeClass function s.graph u) w = true →
    ((adj s.graph u).contains w = true ∨ (adj s.graph w).contains u = true) →
    (adj g0 u).contains w = true ∨
      uncachedDegree context function s u < nodeCapacity context function s u

theorem counts_fixed_active (function : XFunction) (g : Interference) (A B : IndexSet) (c w : Nat)
    (hw : precolored function w = true) : Counts context function g A c w = Counts context function g B c w := by
  unfold Counts
  unfold precolored at hw
  rcases h : (variableInfo function w).fixed with _ | ⟨r | ⟨_, _, _⟩⟩
  · rw [h] at hw; cases hw
  · rfl
  · rfl

/-- Steps that keep the graph and shrink the active set keep `PInv`. -/
theorem PInv.sub {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s r : ColoringState} (h : PInv context function g0 s) (hg : r.graph = s.graph)
    (ha : ∀ x, r.active.contains x = true → s.active.contains x = true) :
    PInv context function g0 r := by
  have hu : ∀ x, unsp r x = unsp s x := fun x => by simp only [unsp, hg]
  refine ⟨fun x hx => h.pres x (ha x hx), fun u hu1 hu2 => h.mark u hu1 (by rw [← hu]; exact hu2),
    fun u w h1 h2 h3 h4 h5 h6 => ?_, fun u w h1 h2 h3 h4 h5 h6 => ?_⟩
  · rw [hg] at h4; exact h.nbr u w (ha u h1) (by rw [← hu]; exact h2) h3 h4 h5 (by rw [← hu]; exact h6)
  · rw [hg] at h5 h6
    rw [counts_fixed_active function _ _ s.active _ _ h4] at h5
    rcases h.reg u w (ha u h1) (by rw [← hu]; exact h2) h3 h4 h5 h6 with e | e
    · exact .inl e
    · refine .inr (Nat.lt_of_le_of_lt (uncached_le_of_sub function hg ha u) ?_)
      rw [capacity_graph (s := s) (s' := r) context function u (by rw [hg])]; exact e

theorem pInv_initial (context : AllocationContext) (function : XFunction) (g0 : Interference)
    (hg : GraphOK g0) :
    PInv context function g0 (initialColoring context function g0) := by
  obtain ⟨hgr, hact, _⟩ := initialMoves_degrees context function g0
  have hfr := initialColoring_frame context function g0
  have hg' : (initialColoring context function g0).graph = g0 := by rw [hfr.1, hgr]
  have ha : (initialColoring context function g0).active =
      (initialMoves context function g0).active := by
    unfold initialColoring; rw [refreshNodes_active]
  refine ⟨fun x hx => ?_, fun u _ hu => by simpa [unsp, hg'] using hu,
    fun u w _ _ _ h4 _ _ => by rw [hg'] at h4; exact h4, fun u w _ _ _ _ _ h6 => ?_⟩
  · rw [ha, hact] at hx
    have e : (g0.present.foldl (fun (result : IndexSet) index =>
        if precolored function index then result else result.insert index) ({} : IndexSet)) =
        g0.present.foldl (fun (result : IndexSet) index =>
          if !precolored function index then result.insert index else result) ({} : IndexSet) := by
      congr 1; funext r i; cases precolored function i <;> rfl
    rw [e, contains_filterSet] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with hx | hx
    · simp at hx
    · exact hx.1
  · rw [hg'] at h6
    rcases h6 with h6 | h6
    · exact .inl h6
    · exact .inl (hg.sym w u h6)

/-! ## Merges -/

theorem all_toList (set : IndexSet) (p : Nat → Bool) : set.all p = set.toList.all p := by
  have : set.all p = Id.run (do
      for a in set do
        if p a = false then return false
      return true) := rfl
  rw [this, Std.TreeSet.forIn_eq_forIn_toList]
  generalize set.toList = values
  induction values with
  | nil => rfl
  | cons head tail ih =>
      by_cases h : p head
      · simp [h] at ih ⊢; exact ih
      · simp [h]

theorem counts_fixed_any (function : XFunction) (g g' : Interference) (A B : IndexSet) (c w : Nat)
    (hw : precolored function w = true) : Counts context function g A c w = Counts context function g' B c w := by
  unfold Counts
  unfold precolored at hw
  rcases h : (variableInfo function w).fixed with _ | ⟨r | ⟨_, _, _⟩⟩
  · rw [h] at hw; cases hw
  · rfl
  · rfl

theorem counts_class (function : XFunction) (g : Interference) (A : IndexSet) (c z : Nat)
    (h : Counts context function g A c z = true) : nodeClass function g z = c := by
  unfold Counts at h
  unfold nodeClass
  rcases e : (variableInfo function z).fixed with _ | ⟨r | ⟨_, _, _⟩⟩ <;> rw [e] at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := h.2; unfold nodeClass at this; rw [e] at this; exact this
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  · cases h

theorem capacity_of_class (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (x y : Nat) (h : nodeClass function s.graph x = nodeClass function s.graph y) :
    nodeCapacity context function s x = nodeCapacity context function s y := by
  unfold nodeCapacity; rw [h]

theorem unsp_combine (left right x : Nat) (g : Interference) (hx : x ≠ left) :
    ((combineGraph left right g).costs[x]?.getD {}).unspillable = (g.costs[x]?.getD {}).unspillable := by
  rw [combineGraph_costs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [Ne.symm hx]

theorem unsp_combine_left (left right : Nat) (g : Interference)
    (hl : (g.costs[left]?.getD {}).unspillable = false)
    (hr : (g.costs[right]?.getD {}).unspillable = false) :
    ((combineGraph left right g).costs[left]?.getD {}).unspillable = false := by
  rw [combineGraph_costs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : left < g.costs.size
  · rw [Array.getElem?_eq_getElem h, Option.getD_some] at hl
    simp [h, hl, hr]
  · simp [h, hl]

theorem pInv_combine {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : PInv context function g0 s) (hD : DegInv context function g0 s)
    (hasz : s.graph.adjacency.size = function.variables.size)
    {left right : Nat} (hne : left ≠ right) (hpre : precolored function right = false)
    (hrl : (adj s.graph left).contains right = false)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    (hra : s.active.contains right = true)
    (hcan : canCoalesce context function s left right = true) :
    PInv context function g0 (combineNodes context function left right s) := by
  obtain ⟨hg, _, _, _⟩ := combineNodes_fields context function left right s
  have ha := combineNodes_active context function left right s
  obtain ⟨_, hform⟩ := combineGraph_adj left right s.graph hne (hD.irr right) hrl
  have hnc : ∀ z, nodeClass function (combineGraph left right s.graph) z =
      nodeClass function s.graph z := fun z => nodeClass_combineGraph function left right z _ hcls hpre
  generalize hR : combineNodes context function left right s = R at hg ha
  have hsub : ∀ x, R.active.contains x = true → s.active.contains x = true ∧ x ≠ right := by
    intro x hx; rw [ha, contains_del] at hx; simp only [Bool.and_eq_true, bne_iff_ne] at hx
    exact ⟨hx.2, hx.1⟩
  have hun : ∀ x, x ≠ left → unsp R x = unsp s x := fun x hx => by
    simp only [unsp, hg]; exact unsp_combine left right x _ hx
  have hleft : precolored function left = false → unsp R left = false := by
    intro hl
    unfold canCoalesce at hcan
    rw [hl] at hcan
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcan
    simp only [unsp, hg]; exact unsp_combine_left left right _ hcan.1.1 hcan.1.2
  -- an unspillable, unfixed node of `R` is not `left`
  have hnl : ∀ u, unsp R u = true → precolored function u = false → u ≠ left := by
    intro u hu hp e; subst e; rw [hleft hp] at hu; cases hu
  have hcap : ∀ u, nodeCapacity context function R u = nodeCapacity context function s u :=
    fun u => capacity_graph context function u (by rw [hg, hnc])
  -- degrees of other active nodes do not rise
  have hdeg : ∀ u, R.active.contains u = true → u ≠ left →
      uncachedDegree context function R u ≤ uncachedDegree context function s u := by
    intro u hu hul
    obtain ⟨hus, hur⟩ := hsub u hu
    cases hN : (adj s.graph right).contains u
    · rw [← hR]; exact Nat.le_of_eq (combineNodes_uncached context hD left right hne hpre hrl hcls u hus hul hN)
    · rw [uncached_eq, uncached_eq, hg, ha, hnc]
      have hul' := hD.lt u hus
      refine countP_cover (fun x => if x = right then left else x) _ _ _ _ fun y hy hc => ?_
      rw [counts_graph _ _ _ _ (hnc y), counts_erase _ _ _ _ _ _ hpre] at hc
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      rw [hform u y hul', if_neg hul] at hy
      simp only [hN, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hy
      rcases hy with ⟨hy, _⟩ | rfl
      · exact ⟨y, hy, hc.1, by simp [hc.2]⟩
      · cases hlu : (adj s.graph u).contains y
        · refine ⟨right, hD.sym right u hra hus hN, ?_, by simp⟩
          rw [counts_active _ _ _ _ _ hpre, hra, Bool.true_and, beq_iff_eq, ← hcls]
          exact counts_class _ _ _ _ _ hc.1
        · exact ⟨y, hlu, hc.1, by simp [hne]⟩
  refine ⟨fun x hx => h.pres x (hsub x hx).1, fun u hu1 hu2 => ?_,
    fun u w h1 h2 h3 h4 h5 h6 => ?_, fun u w h1 h2 h3 h4 h5 h6 => ?_⟩
  · have hul := hnl u hu2 hu1
    rw [hun u hul] at hu2; exact h.mark u hu1 hu2
  · have hul := hnl u h2 h3
    have hwl := hnl w h6 h5
    obtain ⟨hus, _⟩ := hsub u h1
    rw [hun u hul] at h2; rw [hun w hwl] at h6
    rw [hg, hform u w (hD.lt u hus), if_neg hul] at h4
    have h4' : (adj s.graph u).contains w = true := by
      split at h4
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
        rcases h4 with h4 | h4
        · exact h4.1
        · exact absurd h4 hwl
      · exact h4
    exact h.nbr u w hus h2 h3 h4' h5 h6
  · have hul := hnl u h2 h3
    obtain ⟨hus, hur⟩ := hsub u h1
    rw [hun u hul] at h2
    rw [hg, hnc] at h5
    rw [counts_fixed_any function _ s.graph _ s.active _ _ h4] at h5
    have hwlt : w < s.graph.adjacency.size := by rw [hasz]; exact precolored_lt h4
    have hfin : uncachedDegree context function s u < nodeCapacity context function s u →
        uncachedDegree context function R u < nodeCapacity context function R u := fun e => by
      rw [hcap]; exact Nat.lt_of_le_of_lt (hdeg u h1 hul) e
    have hold : ((adj s.graph u).contains w = true ∨ (adj s.graph w).contains u = true) →
        (adj g0 u).contains w = true ∨
          uncachedDegree context function R u < nodeCapacity context function R u := fun e =>
      (h.reg u w hus h2 h3 h4 h5 e).imp id hfin
    -- the george case: `u` is a neighbour of `right` and `w = left` is precoloured
    have hgeorge : (adj s.graph right).contains u = true → w = left →
        (adj g0 u).contains w = true ∨
          uncachedDegree context function R u < nodeCapacity context function R u := by
      intro hN e
      subst e
      unfold canCoalesce at hcan
      rw [h4, if_pos rfl] at hcan
      unfold george at hcan
      dsimp only at hcan
      rw [all_toList, List.all_eq_true] at hcan
      have hc := hcan u ((mem_toList_contains _ _).mpr hN)
      have hcu : countsNeighbor context function s (nodeClass function s.graph right) u = true := by
        rw [countsNeighbor_eq, counts_active _ _ _ _ _ h3, hus, Bool.true_and, beq_iff_eq, ← hcls]
        exact (counts_class _ _ _ _ _ h5).symm
      rw [hcu, h3] at hc
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · refine .inr (hfin ?_)
        rw [← hD.exact u hus, capacity_of_class context function s u w (counts_class _ _ _ _ _ h5).symm |>.trans ?_]
        · exact hc
        · rfl
      · exact hold (.inr hc)
    rw [hg] at h6
    rcases h6 with h6 | h6
    · rw [hform u w (hD.lt u hus), if_neg hul] at h6
      split at h6
      · next hN =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h6
        rcases h6 with h6 | h6
        · exact hold (.inl h6.1)
        · exact hgeorge hN h6
      · exact hold (.inl h6)
    · rw [hform w u hwlt] at h6
      split at h6
      · next hwl =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h6
        rcases h6 with h6 | h6
        · exact hold (.inr (by rw [hwl]; exact h6))
        · exact hgeorge h6.1 hwl
      · split at h6
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h6
          rcases h6 with h6 | h6
          · exact hold (.inr h6.1)
          · exact absurd h6 hul
        · exact hold (.inr h6)

theorem PInv.shrink {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s t r : ColoringState} (h : PInv context function g0 s) (ht : Shrink s t)
    (hr : r = t ∨ ∃ S, r = refreshNodes context function S t) : PInv context function g0 r := by
  obtain ⟨w, a, rfl, _⟩ := ht
  rcases hr with rfl | ⟨S, rfl⟩
  · exact h.sub rfl fun _ h => h
  · exact h.sub (refreshNodes_frame context function S _).1 fun x hx => by
      rw [refreshNodes_active] at hx; exact hx

theorem pInv_coalesceMove {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (hp : PInv context function g0 s)
    {move : Nat} (hmin : s.workMoves.min? = some move) :
    PInv context function g0 (coalesceMove context function move s) := by
  rcases coalesceMove_sel context function move s (Std.TreeSet.contains_min? hmin) with
    ⟨t, ht, hr⟩ | ⟨a, b, left, right, hm, hcase, hne, hpre, hrl, hcan, he⟩
  · exact hp.shrink ht hr
  rw [he]
  have hmove := Std.TreeSet.contains_min? hmin
  have hpm : pending s move = true := by simp [pending, hmove]
  obtain ⟨la, lb⟩ := h.live move a b hpm hm
  have hra : s.active.contains right = true := by
    have hra' : Act function s right := by
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact la
      · exact lb
    rcases hra' with h' | h'
    · exact h'
    · rw [hpre] at h'; cases h'
  have hcls : nodeClass function s.graph left = nodeClass function s.graph right := by
    have hrt : ∀ y, nodeClass function g0 (rangeRoot s.parents y) = nodeClass function g0 y :=
      fun y => rangeRoot_closed (fun z => nodeClass function g0 z = nodeClass function g0 y)
        s.parents (fun z hz => (h.deg.cls.link z).trans hz) y rfl
    have hab := h.deg.cls.moves move a b hm
    rw [h.deg.cls.cls, h.deg.cls.cls]
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hrt, hrt]; exact hab.symm
    · rw [hrt, hrt]; exact hab
  have hk : Keep s { s with workMoves := s.workMoves.erase move } := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  exact pInv_combine (s := { s with workMoves := s.workMoves.erase move })
    (hp.sub rfl fun _ h => h) (h.deg.keep hk) h.asz hne hpre hrl hcls hra hcan

/-! ## The spill step -/

/-- If `cheaperSpill`'s choice is unspillable, so is every candidate. -/
theorem spillChoice_unsp (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (first : Nat) (h : unsp s (spillChoice context function s first) = true) :
    ∀ x, s.spill.contains x = true → unsp s x = true := by
  unfold spillChoice at h
  rw [Std.TreeSet.foldl_eq_foldl_toList] at h
  have key : ∀ (l : List Nat) (best : Nat),
      unsp s (l.foldl (fun best candidate =>
        if cheaperSpill context function s candidate best then candidate else best) best) = true →
      ∀ x ∈ l, unsp s x = true := by
    intro l
    induction l with
    | nil => intro _ _ x hx; cases hx
    | cons c rest ih =>
      intro best hb x hx
      rw [List.foldl_cons] at hb
      have hrest := ih _ hb
      -- the running choice after `c` is unspillable whenever the final one is
      have hmono : ∀ (l : List Nat) (b : Nat), unsp s (l.foldl (fun best candidate =>
          if cheaperSpill context function s candidate best then candidate else best) b) = true →
          unsp s b = true := by
        intro l
        induction l with
        | nil => intro b hb; exact hb
        | cons d rest' ih' =>
          intro b hb
          rw [List.foldl_cons] at hb
          have := ih' _ hb
          split at this
          · next hc =>
            unfold cheaperSpill at hc
            dsimp only at hc
            cases hbu : unsp s b
            · simp only [unsp] at this hbu
              rw [this, hbu] at hc; simp at hc
            · rfl
          · exact this
      have hstep := hmono rest _ hb
      rcases List.mem_cons.mp hx with rfl | hx
      · split at hstep
        · exact hstep
        · next hc =>
          cases hxu : unsp s x
          · exfalso; apply hc
            unfold cheaperSpill
            simp only [unsp] at hstep hxu
            simp [hstep, hxu]
          · rfl
      · exact hrest x hx
  intro x hx
  exact key _ first h x ((mem_toList_contains _ _).mpr hx)

theorem exists_min_rank (rank : Nat → Nat) :
    ∀ (l : List Nat), l ≠ [] → ∃ u ∈ l, ∀ v ∈ l, rank u ≤ rank v
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun v hv => by simp at hv; subst hv; exact Nat.le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨u, hu, hmin⟩ := exists_min_rank rank (b :: rest) (by simp)
    by_cases hau : rank a ≤ rank u
    · exact ⟨a, by simp, fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Nat.le_refl _
        · exact Nat.le_trans hau (hmin v hv)⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact hmin v hv⟩

/-- Under `Degenerate`, the spill branch picks a spillable node. -/
theorem spill_spillable {context : AllocationContext} {function : XFunction} {g0 : Interference}
    (hdg : Degenerate context function g0) {s : ColoringState} (h : SInv context function g0 s)
    (hp : PInv context function g0 s) {first : Nat} (hb : SpillBranch s first) :
    unsp s (spillChoice context function s first) = false := by
  cases hu : unsp s (spillChoice context function s first)
  · rfl
  exfalso
  obtain ⟨rank, hrank⟩ := hdg
  have hall := spillChoice_unsp context function s first hu
  -- every active node is on the spill list, unspillable, and of degree at least its capacity
  have hact : ∀ x, s.active.contains x = true →
      unsp s x = true ∧ nodeCapacity context function s x ≤ degree context function s x := by
    intro x hx
    obtain ⟨hl, _, hsp⟩ := h.mem x hx
    rw [not_contains_of_min_none _ hb.1, not_contains_of_min_none _ hb.2.2.1] at hl
    simp only [Bool.false_or] at hl
    exact ⟨hall x hl, hsp hl⟩
  have hsp := foldl_select_mem s.spill (fun candidate best =>
    cheaperSpill context function s candidate best) first (Std.TreeSet.contains_min? hb.2.2.2)
  have hc : s.active.contains (spillChoice context function s first) = true :=
    h.work _ (by simp [spillChoice] at hsp ⊢; simp [hsp])
  obtain ⟨u, huL, hmin⟩ := exists_min_rank rank s.active.toList (by
    intro e
    have := (mem_toList_contains _ _).mpr hc
    rw [e] at this; cases this)
  have hua := (mem_toList_contains _ _).mp huL
  have hmin' : ∀ v, s.active.contains v = true → rank u ≤ rank v :=
    fun v hv => hmin v ((mem_toList_contains _ _).mpr hv)
  obtain ⟨huu, hcap⟩ := hact u hua
  have hupre := h.deg.unfixed u hua
  have hcls : nodeClass function s.graph u = nodeClass function g0 u := h.deg.cls.cls u
  have hbound := hrank u (hp.pres u hua) (hp.mark u hupre huu) hupre
  rw [← hcls, ← nodeCapacity_eq context function s u] at hbound
  rw [h.deg.exact u hua, uncached_eq] at hcap
  have hle : (adj s.graph u).toList.countP
      (Counts context function s.graph s.active (nodeClass function s.graph u)) ≤
      (competitors context function g0 rank u).length := by
    unfold competitors
    rw [← List.countP_eq_length_filter]
    refine countP_cover id _ _ _ _ fun y hy hcy => ⟨y, ?_, ?_, rfl⟩
    · -- `y` is a neighbour of `u` in `g0`
      rcases hfy : (variableInfo function y).fixed with _ | ⟨r | ⟨_, _, _⟩⟩
      · have hyp : precolored function y = false := by unfold precolored; rw [hfy]; rfl
        rw [counts_active _ _ _ _ _ hyp] at hcy
        simp only [Bool.and_eq_true] at hcy
        exact hp.nbr u y hua huu hupre hy hyp (hact y hcy.1).1
      · have hyp : precolored function y = true := by unfold precolored; rw [hfy]; rfl
        rcases hp.reg u y hua huu hupre hyp hcy (.inl hy) with e | e
        · exact e
        · rw [uncached_eq] at e; omega
      · unfold Counts at hcy; rw [hfy] at hcy; cases hcy
    · -- and it competes
      unfold competes
      rw [← hcls]
      unfold Counts at hcy
      rcases hfy : (variableInfo function y).fixed with _ | ⟨r | ⟨_, _, _⟩⟩ <;> rw [hfy] at hcy
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcy
        have hyp : precolored function y = false := by unfold precolored; rw [hfy]; rfl
        have hyu := (hact y hcy.1).1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨hp.mark y hyp hyu, ?_⟩, hmin' y hcy.1⟩
        rw [← h.deg.cls.cls y]
        exact hcy.2
      · exact hcy
      · cases hcy
  omega

/-! ## The whole worklist phase -/

theorem invariants_colorWorklists {context : AllocationContext} {function : XFunction}
    {g0 : Interference} (hsize : g0.costs.size = function.variables.size)
    (hdg : Degenerate context function g0) :
    ∀ (s : ColoringState) (hinv : WorkInv s),
      SInv context function g0 s ∧ CInv function s ∧ PInv context function g0 s →
      let r := colorWorklists context function s hinv
      SInv context function g0 r ∧ CInv function r ∧ PInv context function g0 r := by
  intro s hinv h
  have hrem : ∀ (index : Nat) (t : ColoringState), PInv context function g0 t →
      PInv context function g0 (removeNode context function index t) := fun index t hp =>
    hp.sub (removeNode_fields context function index t).1 fun x hx => by
      rw [(removeNode_fields context function index t).2.1, contains_del] at hx
      simp only [Bool.and_eq_true] at hx; exact hx.2
  have hfrz : ∀ (index : Nat) (t : ColoringState), PInv context function g0 t →
      PInv context function g0 (freezeMoves context function index t) := fun index t hp =>
    hp.sub (freezeMoves_frame context function index t).1 fun x hx => by
      rw [freezeMoves_active] at hx; exact hx
  refine colorWorklists_preserves_branch context function
    (fun s => SInv context function g0 s ∧ CInv function s ∧ PInv context function g0 s)
    ?_ ?_ ?_ ?_ s hinv h
  · intro index s hmin h
    exact ⟨sInv_simplifyStep hmin h.1, cInv_removeNode h.2.1 index, hrem index s h.2.2⟩
  · intro move s _ hmin h
    exact ⟨sInv_coalesceMove h.1 hsize hmin, cInv_coalesceMove h.1 h.2.1 hmin,
      pInv_coalesceMove h.1 h.2.2 hmin⟩
  · intro index s h
    exact ⟨sInv_freezeMoves h.1 index, cInv_freezeMoves h.2.1 index, hfrz index s h.2.2⟩
  · intro first s hb h
    exact ⟨sInv_spillStep' hb h.1 (spill_spillable hdg h.1 h.2.2 hb),
      cInv_removeNode (cInv_freezeMoves h.2.1 _) _, hrem _ _ (hfrz _ _ h.2.2)⟩

/-- **`findColoring` succeeds** on an admissible reservation, with in-range indices, when the
uncoalesced graph is `Degenerate`. -/
theorem findColoring_ok_of_degenerate (configuration : Config.CompilerConfig)
    (context : AllocationContext) (function : XFunction) (liveness : Liveness)
    (hadm : reservedAdmissible context) (hb : IndexBounds function liveness)
    (hdg : Degenerate context function (buildInterference configuration function liveness)) :
    ∃ c, findColoring configuration context function liveness = .ok c := by
  have hg := buildInterference_gok configuration function liveness hb
  have hgp : GPres (buildInterference configuration function liveness) := ⟨hg.apres, hg.ppres⟩
  unfold findColoring
  dsimp only
  obtain ⟨h1, h2, _⟩ := invariants_colorWorklists hg.csize hdg _
    (initialColoring_work context function (buildInterference configuration function liveness))
    ⟨sInv_initial context function _ hg.graphOK hg.size hg.psize hg.ppres,
      cInv_initial context function _ hgp hg.psize, pInv_initial context function _ hg.graphOK⟩
  have hin := colorWorklists_inactive context function _ _ h1.mem
  generalize colorWorklists context function _ _ = s at h1 h2 hin
  have hsel := selectBound_of_sInv h1 hin
  have hcov : ∀ x, s.graph.present.contains x = true →
      (rangeRoot s.parents x ∈ s.stack ∧ rangeRoot s.parents x < function.variables.size) ∨
        precolored function (rangeRoot s.parents x) = true := by
    intro x hx
    rcases h2.cov x hx with hl | hl
    · rcases hl with hl | hl
      · rw [hin] at hl; cases hl
      · refine .inl ⟨hl, ?_⟩
        have := h1.stackLt _ hl; rw [h1.asz] at this; exact this
    · exact .inr hl
  cases he : assignColors context function s with
  | ok c => exact ⟨c, rfl⟩
  | error e =>
    exact absurd (assignColors_only_unspillable context function s hadm hcov e he)
      (assignColors_no_unspillable_error context function s hsel e he)

end CompCert4Lean.Allocator.Complete.SpillPickProof
