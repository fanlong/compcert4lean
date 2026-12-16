import CompCert4Lean.Allocator.Complete.SelectBoundProof
import CompCert4Lean.Allocator.Complete.ColoringProper

/-!
# Every interference node gets a colour

`assignColors` throws "missing color for an interference node" when a present node's
representative has no colour, and "empty machine register class" when a node's register pool is
empty. This file shows neither can happen for the state `colorWorklists` reaches from
`initialColoring`, given an admissible reservation: every present node's representative is
precoloured or on the select stack, because nodes only leave the active set by being pushed or
merged into a live representative, and merges add no present node besides `left`.
-/

namespace CompCert4Lean.Allocator.Complete.ColorCoverProof

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.Provenance
open CompCert4Lean.Allocator.Complete.SelectBoundProof
open Common.AST Backend.Locations X86.Machregs

/-! ## Present nodes of the graph -/

/-- Adjacency and preference targets are present. -/
def GPres (g : Interference) : Prop :=
  (∀ a b, (adj g a).contains b = true → g.present.contains b = true) ∧
    ∀ (l r : Nat), (g.preferences[l]?.getD ({} : IndexSet)).contains r = true → g.present.contains r = true

/-- `g'` has the present nodes of `g`, plus possibly `left`. -/
def PStep (left : Nat) (g g' : Interference) : Prop :=
  (∀ x, g.present.contains x = true → g'.present.contains x = true) ∧
    ∀ x, g'.present.contains x = true → g.present.contains x = true ∨ x = left

theorem PStep.refl (left : Nat) (g : Interference) : PStep left g g :=
  ⟨fun _ h => h, fun _ h => .inl h⟩

theorem PStep.trans {left : Nat} {a b c : Interference} (h1 : PStep left a b) (h2 : PStep left b c) :
    PStep left a c :=
  ⟨fun x h => h2.1 x (h1.1 x h), fun x h => (h2.2 x h).elim (h1.2 x) .inr⟩

theorem adj_graphEdge_sub (l n : Nat) (g : Interference) (y z : Nat)
    (h : (adj (graphEdge l n g) y).contains z = true) :
    (adj g y).contains z = true ∨ z = l ∨ z = n := by
  by_cases hln : l = n
  · subst hln
    have : (graphEdge l l g).adjacency = g.adjacency := by
      unfold graphEdge graphTouch; simp
    rw [adj, this] at h; exact .inl h
  · rw [graphEdge_adj l n g hln] at h
    split at h
    · rw [contains_ins] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact .inr (.inr h)
      · next hy => rw [hy.1]; exact .inl h
    · split at h
      · rw [contains_ins] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · exact .inr (.inl h)
        · next _ hy => rw [hy.1]; exact .inl h
      · exact .inl h

theorem graphEdge_present_iff (l n : Nat) (g : Interference) (x : Nat) :
    (graphEdge l n g).present.contains x = true ↔ g.present.contains x = true ∨ x = l ∨ x = n := by
  rw [graphEdge_mono]; simp only [Bool.or_eq_true, beq_iff_eq]; grind

theorem graphPreference_present_iff (l n : Nat) (g : Interference) (x : Nat) :
    (graphPreference l n g).present.contains x = true ↔
      g.present.contains x = true ∨ x = l ∨ x = n := by
  have : (graphPreference l n g).present = (g.present.insert l).insert n := by
    unfold graphPreference graphTouch; split <;> rfl
  rw [this, contains_ins, contains_ins]; simp only [Bool.or_eq_true, beq_iff_eq]; grind

theorem graphPreference_prefs_sub (l n : Nat) (g : Interference) (y z : Nat)
    (h : ((graphPreference l n g).preferences[y]?.getD ({} : IndexSet)).contains z = true) :
    (g.preferences[y]?.getD ({} : IndexSet)).contains z = true ∨ z = l ∨ z = n := by
  unfold graphPreference graphTouch at h
  split at h
  · exact .inl h
  · dsimp only at h
    rw [getD_modify, getD_modify, Array.size_modify] at h
    split at h
    · next hy =>
      rw [contains_ins] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact .inr (.inl h)
      · split at h
        · next hy' => rw [contains_ins] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
                      rcases h with h | h
                      · exact .inr (.inr h)
                      · exact .inl h
        · exact .inl h
    · split at h
      · rw [contains_ins] at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · exact .inr (.inr h)
        · exact .inl h
      · exact .inl h

theorem combineStep_pres (left right nb : Nat) (g : Interference) (hg : GPres g)
    (hnb : g.present.contains nb = true) :
    GPres (ColoringProper.combineStep left right nb g) ∧
      PStep left g (ColoringProper.combineStep left right nb g) := by
  let g1 : Interference := { g with adjacency := g.adjacency.modify nb fun x => x.erase right }
  have h1 : ∀ y z, (adj g1 y).contains z = true → (adj g y).contains z = true := by
    intro y z h
    simp only [g1, adj] at h ⊢
    rw [getD_modify] at h
    split at h
    · rw [contains_del] at h; simp only [Bool.and_eq_true] at h; exact h.2
    · exact h
  unfold ColoringProper.combineStep
  split
  · have hp := graphEdge_present_iff left nb g1
    have hpr := ColoringInvariants.graphEdge_prefs left nb g1
    refine ⟨⟨?_, ?_⟩, ⟨fun x hx => (hp x).2 (.inl hx), ?_⟩⟩
    · intro a b hab
      rw [hp]
      rcases adj_graphEdge_sub left nb g1 a b hab with h | h | h
      · exact .inl (hg.1 a b (h1 a b h))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · intro l r hlr; rw [hp]; rw [hpr.1] at hlr; exact .inl (hg.2 l r hlr)
    · intro x hx; rcases (hp x).1 hx with h | h | h
      · exact .inl h
      · exact .inr h
      · subst h; exact .inl hnb
  · exact ⟨⟨fun a b hab => hg.1 a b (h1 a b hab), hg.2⟩, PStep.refl _ _⟩

theorem combinePrefStep_pres (left right nb : Nat) (g : Interference) (hg : GPres g)
    (hnb : g.present.contains nb = true) :
    GPres (ColoringProper.combinePrefStep left right nb g) ∧
      PStep left g (ColoringProper.combinePrefStep left right nb g) := by
  let g1 : Interference := { g with preferences := g.preferences.modify nb fun x => x.erase right }
  have h1 : ∀ (y z : Nat), (g1.preferences[y]?.getD ({} : IndexSet)).contains z = true →
      (g.preferences[y]?.getD ({} : IndexSet)).contains z = true := by
    intro y z h
    simp only [g1] at h
    rw [getD_modify] at h
    split at h
    · rw [contains_del] at h; simp only [Bool.and_eq_true] at h; exact h.2
    · exact h
  unfold ColoringProper.combinePrefStep
  split
  · have hp := graphPreference_present_iff left nb g1
    have ha := graphPreference_adjacency left nb g1
    refine ⟨⟨?_, ?_⟩, ⟨fun x hx => (hp x).2 (.inl hx), ?_⟩⟩
    · intro a b hab
      rw [hp]; rw [adj, ha] at hab; exact .inl (hg.1 a b hab)
    · intro l r hlr; rw [hp]
      rcases graphPreference_prefs_sub left nb g1 l r hlr with h | h | h
      · exact .inl (hg.2 l r (h1 l r h))
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · intro x hx; rcases (hp x).1 hx with h | h | h
      · exact .inl h
      · exact .inr h
      · subst h; exact .inl hnb
  · exact ⟨⟨hg.1, fun l r h => hg.2 l r (h1 l r h)⟩, PStep.refl _ _⟩

theorem foldl_pres (F : Nat → Interference → Interference) (left : Nat)
    (hF : ∀ nb g, GPres g → g.present.contains nb = true → GPres (F nb g) ∧ PStep left g (F nb g)) :
    ∀ (l : List Nat) (g : Interference), GPres g → (∀ nb ∈ l, g.present.contains nb = true) →
      GPres (l.foldl (fun g nb => F nb g) g) ∧ PStep left g (l.foldl (fun g nb => F nb g) g)
  | [], g, hg, _ => ⟨hg, PStep.refl _ _⟩
  | nb :: rest, g, hg, hl => by
      obtain ⟨h1, h2⟩ := hF nb g hg (hl nb (by simp))
      obtain ⟨h3, h4⟩ := foldl_pres F left hF rest (F nb g) h1
        (fun x hx => h2.1 x (hl x (by simp [hx])))
      exact ⟨h3, h2.trans h4⟩

theorem combineGraph_pres (left right : Nat) (G : Interference) (hG : GPres G) :
    GPres (combineGraph left right G) ∧ PStep left G (combineGraph left right G) := by
  have hc : combineGraph left right G =
      let g1 := (G.adjacency[right]?.getD {}).toList.foldl
        (fun g nb => ColoringProper.combineStep left right nb g) G
      let g2 := (g1.preferences[right]?.getD {}).toList.foldl
        (fun g nb => ColoringProper.combinePrefStep left right nb g) g1
      { g2 with costs := g2.costs.set! left {
        amount := (g2.costs[left]?.getD {}).amount + (g2.costs[right]?.getD {}).amount
        accesses := (g2.costs[left]?.getD {}).accesses + (g2.costs[right]?.getD {}).accesses
        unspillable := (g2.costs[left]?.getD {}).unspillable || (g2.costs[right]?.getD {}).unspillable
        stackOnly := (g2.costs[left]?.getD {}).stackOnly || (g2.costs[right]?.getD {}).stackOnly } } := by
    unfold combineGraph
    simp only [Id.run_bind]
    rw [LivenessSound.forIn_eq_foldl_of _ _ _ (ColoringProper.combinePrefStep left right) (fun i s => by
      unfold ColoringProper.combinePrefStep; split <;> rfl)]
    rw [LivenessSound.forIn_eq_foldl_of _ _ _ (ColoringProper.combineStep left right) (fun i s => by
      unfold ColoringProper.combineStep; split <;> rfl)]
    rfl
  rw [hc]
  dsimp only
  obtain ⟨a1, a2⟩ := foldl_pres (ColoringProper.combineStep left right) left
    (fun nb g hg hnb => combineStep_pres left right nb g hg hnb) _ G hG
    (fun nb hnb => hG.1 right nb ((mem_toList_contains _ _).mp hnb))
  generalize (G.adjacency[right]?.getD {}).toList.foldl
    (fun g nb => ColoringProper.combineStep left right nb g) G = g1 at a1 a2
  obtain ⟨b1, b2⟩ := foldl_pres (ColoringProper.combinePrefStep left right) left
    (fun nb g hg hnb => combinePrefStep_pres left right nb g hg hnb) _ g1 a1
    (fun nb hnb => a1.2 right nb ((mem_toList_contains _ _).mp hnb))
  generalize (g1.preferences[right]?.getD {}).toList.foldl
    (fun g nb => ColoringProper.combinePrefStep left right nb g) g1 = g2 at b1 b2
  exact ⟨⟨fun a b h => b1.1 a b h, fun l r h => b1.2 l r h⟩, a2.trans b2⟩

/-! ## Present nodes are represented by live or precoloured nodes -/

structure CInv (function : XFunction) (s : ColoringState) : Prop where
  gp : GPres s.graph
  cov : ∀ x, s.graph.present.contains x = true →
    Live s (rangeRoot s.parents x) ∨ precolored function (rangeRoot s.parents x) = true

theorem CInv.frame {function : XFunction} {s r : ColoringState} (h : CInv function s)
    (hg : r.graph = s.graph) (hp : r.parents = s.parents) (hl : ∀ a, Live s a → Live r a) :
    CInv function r := by
  refine ⟨hg ▸ h.gp, fun x hx => ?_⟩
  rw [hg] at hx; rw [hp]
  rcases h.cov x hx with h1 | h1
  · exact .inl (hl _ h1)
  · exact .inr h1

theorem CInv.shrink {function : XFunction} {s t r : ColoringState} (h : CInv function s)
    (ht : Shrink s t) (hr : r = t ∨ ∃ S, r = refreshNodes context function S t) :
    CInv function r := by
  obtain ⟨w, a, rfl, _⟩ := ht
  rcases hr with rfl | ⟨S, rfl⟩
  · exact h.frame rfl rfl fun _ h => h
  · have hf := refreshNodes_frame context function S { s with workMoves := w, activeMoves := a }
    refine h.frame hf.1 hf.2.1 fun x hx => ?_
    unfold Live at hx ⊢
    rw [refreshNodes_active, refreshNodes_stack]; exact hx

theorem cInv_removeNode {context : AllocationContext} {function : XFunction} {s : ColoringState}
    (h : CInv function s) (index : Nat) : CInv function (removeNode context function index s) := by
  obtain ⟨hg, ha, _⟩ := removeNode_fields context function index s
  refine h.frame hg (removeNode_frame context function index s).2.1 fun x hx => ?_
  unfold Live at hx ⊢
  rw [ha, removeNode_stack, contains_del]
  by_cases e : x = index
  · exact .inr (by simp [e])
  · rcases hx with hx | hx
    · exact .inl (by simp [e, hx])
    · exact .inr (by simp [hx])

theorem cInv_freezeMoves {context : AllocationContext} {function : XFunction} {s : ColoringState}
    (h : CInv function s) (index : Nat) : CInv function (freezeMoves context function index s) := by
  have hf := freezeMoves_frame context function index s
  refine h.frame hf.1 hf.2.1 fun x hx => ?_
  unfold Live at hx ⊢
  rw [freezeMoves_active, freezeMoves_stack]; exact hx

theorem cInv_combine {context : AllocationContext} {function : XFunction} {s : ColoringState}
    (h : CInv function s) {left right : Nat} (hne : left ≠ right)
    (hla : Act function s left) (hlr : rangeRoot s.parents left = left)
    (hroot : ∀ w, rangeRoot (combineNodes context function left right s).parents w =
      if rangeRoot s.parents w = right then left else rangeRoot s.parents w) :
    CInv function (combineNodes context function left right s) := by
  obtain ⟨hg, _, _, _⟩ := combineNodes_fields context function left right s
  have ha := combineNodes_active context function left right s
  have hst := combineNodes_stack context function left right s
  obtain ⟨g1, g2⟩ := combineGraph_pres left right s.graph h.gp
  have hlive : ∀ a, a ≠ right → Live s a →
      Live (combineNodes context function left right s) a := by
    intro a hne' hx
    unfold Live at hx ⊢
    rw [ha, hst, contains_del]
    rcases hx with hx | hx
    · exact .inl (by simp [hne', hx])
    · exact .inr hx
  have hL : Live (combineNodes context function left right s) left ∨ precolored function left = true := by
    rcases hla with hx | hx
    · exact .inl (hlive left hne (.inl hx))
    · exact .inr hx
  refine ⟨hg ▸ g1, fun x hx => ?_⟩
  rw [hg] at hx
  rw [hroot]
  rcases g2.2 x hx with hx | rfl
  · split
    · exact hL
    · next hr =>
      rcases h.cov x hx with h1 | h1
      · exact .inl (hlive _ hr h1)
      · exact .inr h1
  · rw [hlr, if_neg hne]; exact hL

theorem cInv_coalesceMove {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (hc : CInv function s) {move : Nat}
    (hmin : s.workMoves.min? = some move) :
    CInv function (coalesceMove context function move s) := by
  rcases coalesceMove_sel context function move s (Std.TreeSet.contains_min? hmin) with
    ⟨t, ht, hr⟩ | ⟨a, b, left, right, hm, hcase, hne, hpre, _, _, he⟩
  · exact hc.shrink ht hr
  rw [he]
  have hmove := Std.TreeSet.contains_min? hmin
  have hpm : pending s move = true := by simp [pending, hmove]
  obtain ⟨la, lb⟩ := h.live move a b hpm hm
  have hF := h.win.forest
  have hroot : ∀ y, step s.parents (rangeRoot s.parents y) = rangeRoot s.parents y :=
    fun y => hF.step_root y
  have hLR : (Act function s left ∧ step s.parents left = left) ∧
      (Act function s right ∧ step s.parents right = right) ∧ left < function.variables.size := by
    rcases hcase with ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨⟨lb, hroot _⟩, ⟨la, hroot _⟩, precolored_lt hp⟩
    · exact ⟨⟨la, hroot _⟩, ⟨lb, hroot _⟩, rangeRoot_lt hF.bound (h.win.moves move a b hm).1⟩
  obtain ⟨⟨hla, hlr⟩, ⟨hra', hrr⟩, hln⟩ := hLR
  have hra : s.active.contains right = true := by
    rcases hra' with h' | h'
    · exact h'
    · rw [hpre] at h'; cases h'
  have hrs : right < s.parents.size := by
    rw [hF.size]
    have := h.deg.lt right hra; rw [h.asz] at this; exact this
  generalize hs1e : ({ s with workMoves := s.workMoves.erase move } : ColoringState) = s1
  have e1 : s1.graph = s.graph ∧ s1.parents = s.parents ∧ s1.active = s.active ∧
      s1.stack = s.stack := by
    subst hs1e; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨eg, ep, ea, es⟩ := e1
  have hc1 : CInv function s1 := hc.frame eg ep fun x hx => by unfold Live at hx ⊢; rw [ea, es]; exact hx
  obtain ⟨_, hp, _, _⟩ := combineNodes_fields context function left right s1
  refine cInv_combine hc1 hne (by unfold Act; rw [ea]; exact hla)
    (by rw [ep]; exact rangeRoot_self hF hlr) fun w => ?_
  rw [hp, ep, hF.rangeRoot_set (by unfold Nonroot; omega) (by unfold Nonroot; omega) hne hln]
  simp [hrs]

theorem cInv_colorWorklists {context : AllocationContext} {function : XFunction}
    {g0 : Interference} (hsize : g0.costs.size = function.variables.size)
    (h7 : SpillPicksSpillable context function g0) :
    ∀ (s : ColoringState) (hinv : WorkInv s), SInv context function g0 s ∧ CInv function s →
      SInv context function g0 (colorWorklists context function s hinv) ∧
        CInv function (colorWorklists context function s hinv) := by
  intro s hinv h
  refine colorWorklists_preserves_branch context function
    (fun s => SInv context function g0 s ∧ CInv function s) ?_ ?_ ?_ ?_ s hinv h
  · intro index s hmin h
    exact ⟨sInv_simplifyStep hmin h.1, cInv_removeNode h.2 index⟩
  · intro move s _ hmin h
    exact ⟨sInv_coalesceMove h.1 hsize hmin, cInv_coalesceMove h.1 h.2 hmin⟩
  · intro index s h
    exact ⟨sInv_freezeMoves h.1 index, cInv_freezeMoves h.2 index⟩
  · intro first s hb h
    exact ⟨sInv_spillStep h7 hb h.1, cInv_removeNode (cInv_freezeMoves h.2 _) _⟩

theorem cInv_initial (context : AllocationContext) (function : XFunction) (graph : Interference)
    (hgp : GPres graph) (hpref : graph.preferences.size = function.variables.size) :
    CInv function (initialColoring context function graph) := by
  obtain ⟨hgr, hact, _⟩ := initialMoves_degrees context function graph
  have hfr := initialColoring_frame context function graph
  have hF := (initialColoring_inv context function graph hpref).forest
  obtain ⟨_, _, _, hshape⟩ := refreshNodes_shape context function
    (initialMoves context function graph).active
    { initialMoves context function graph with simplify := {}, freeze := {}, spill := {} }
  have hI : initialColoring context function graph = _ := hshape
  have ha : (initialColoring context function graph).active =
      (initialMoves context function graph).active := by rw [hI]
  have hg' : (initialColoring context function graph).graph = graph := by rw [hfr.1, hgr]
  have hidr : ∀ x, step (initialColoring context function graph).parents x = x := by
    intro x; rw [hfr.2.1, (initialMoves_spec context function graph).2.1, step_range]
  refine ⟨by rw [hg']; exact hgp, fun x hx => ?_⟩
  rw [rangeRoot_self hF (hidr x)]
  rw [hg'] at hx
  cases hpa : precolored function x
  · left; left
    rw [ha, hact]
    have e : (graph.present.foldl (fun (result : IndexSet) index =>
        if precolored function index then result else result.insert index) ({} : IndexSet)) =
        graph.present.foldl (fun (result : IndexSet) index =>
          if !precolored function index then result.insert index else result) ({} : IndexSet) := by
      congr 1; funext r i; cases precolored function i <;> rfl
    rw [e, contains_filterSet]; simp [hx, hpa]
  · exact .inr rfl

/-- The worklist phase ends with every present node represented on the select stack or by a
precoloured node. -/
theorem covered_findColoring_state (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hg : GraphOK graph)
    (hasz : graph.adjacency.size = function.variables.size)
    (hpref : graph.preferences.size = function.variables.size)
    (hcosts : graph.costs.size = function.variables.size) (hgp : GPres graph)
    (h7 : SpillPicksSpillable context function graph) :
    let s := colorWorklists context function (initialColoring context function graph)
      (initialColoring_work context function graph)
    ∀ x, s.graph.present.contains x = true →
      (rangeRoot s.parents x ∈ s.stack ∧ rangeRoot s.parents x < function.variables.size) ∨
        precolored function (rangeRoot s.parents x) = true := by
  intro s x hx
  obtain ⟨h1, h2⟩ := cInv_colorWorklists hcosts h7 _ (initialColoring_work context function graph)
    ⟨sInv_initial context function graph hg hasz hpref hgp.2, cInv_initial context function graph hgp hpref⟩
  rcases h2.cov x hx with hl | hl
  · rcases hl with hl | hl
    · rw [colorWorklists_inactive context function _ _ h1.mem] at hl; cases hl
    · refine .inl ⟨hl, ?_⟩
      have := h1.stackLt _ hl; rw [h1.asz] at this; exact this
  · exact .inr hl

/-- `findColoring` succeeds on an admissible reservation once the spill branch is known to pick
spillable nodes. -/
theorem findColoring_ok_of (configuration : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (liveness : Liveness) (hadm : reservedAdmissible context)
    (hg : GraphOK (buildInterference configuration function liveness))
    (hasz : (buildInterference configuration function liveness).adjacency.size = function.variables.size)
    (hpref : (buildInterference configuration function liveness).preferences.size =
      function.variables.size)
    (hcosts : (buildInterference configuration function liveness).costs.size = function.variables.size)
    (hgp : GPres (buildInterference configuration function liveness))
    (h7 : SpillPicksSpillable context function (buildInterference configuration function liveness)) :
    ∃ c, findColoring configuration context function liveness = .ok c := by
  unfold findColoring
  dsimp only
  have hb := selectBound_findColoring_state context function _ hg hasz hpref hcosts hgp.2 h7
  have hcov := covered_findColoring_state context function _ hg hasz hpref hcosts hgp h7
  generalize colorWorklists context function _ _ = s at hb hcov
  cases he : assignColors context function s with
  | ok c => exact ⟨c, rfl⟩
  | error e =>
    exact absurd (assignColors_only_unspillable context function s hadm hcov e he)
      (assignColors_no_unspillable_error context function s hb e he)

/-- With an admissible reservation and in-range indices, `findColoring` succeeds, given that
the spill branch picks spillable nodes (`SpillPicksSpillable`, step 8 of the design). -/
theorem findColoring_ok (configuration : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (liveness : Liveness) (hadm : reservedAdmissible context)
    (hb : IndexBounds function liveness)
    (h7 : SpillPicksSpillable context function (buildInterference configuration function liveness)) :
    ∃ c, findColoring configuration context function liveness = .ok c := by
  have hg := buildInterference_gok configuration function liveness hb
  exact findColoring_ok_of configuration context function liveness hadm hg.graphOK hg.size hg.psize
    hg.csize ⟨hg.apres, hg.ppres⟩ h7

end CompCert4Lean.Allocator.Complete.ColorCoverProof
