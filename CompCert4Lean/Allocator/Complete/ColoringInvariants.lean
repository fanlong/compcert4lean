import CompCert4Lean.Allocator.Complete.Coloring

/-!
# Invariants of the coloring worklist phase

General facts about `colorWorklists` and its steps, shared by the completeness proofs.

* `Frame`: `removeNode`, `freezeMoves` and the non-merging branches of `coalesceMove` leave the
  graph, parent links, merge count and move table unchanged. `combineNodes_fields` describes
  what a merge changes.
* `Forest`: the parent links form a forest whose links stay in range. `Forest.root` shows that
  `rangeRoot` always returns a root despite its fuel. `Forest.set` shows that linking one root
  under another keeps a forest.
* `colorWorklists_preserves`: an invariant preserved by every step holds of the result.
* `coalesceMove_cases`: a coalescing step either changes nothing `Frame` tracks, or merges two
  distinct roots of a recorded move, the right one not precolored.
* `ClassInv`, `nodeClass_findColoring_state`: node classes never change during the worklist
  phase (initial moves join same-class nodes, so `combineGraph`'s `stackOnly` OR is harmless).
* `DegInv`, `degInv_findColoring_state`, `degree_exact`: the degree cache is exact on active nodes
  throughout the worklist phase. This needs a graph whose adjacency is symmetric, irreflexive and
  within the array (`GraphOK`), which `buildInterference` produces when every index it touches is
  in range (`IndexBounds`, `buildInterference_gok`).
* `MemInv`, `memInv_findColoring_state`: every active node is on a worklist, simplify nodes are
  below capacity and spill nodes at or above it, throughout the worklist phase.
-/

namespace CompCert4Lean.Allocator.Complete.ColoringInvariants

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open Common.AST Backend.Locations X86.Machregs

theorem graphEdge_costs (a b : Nat) (g : Interference) : (graphEdge a b g).costs = g.costs := by
  unfold graphEdge; split <;> rfl
theorem graphPreference_costs (a b : Nat) (g : Interference) : (graphPreference a b g).costs = g.costs := by
  unfold graphPreference; split <;> rfl

/-! ## Coalescing forests -/

/-- One step towards the range representative. -/
def step (parents : Array Nat) (x : Nat) : Nat := parents[x]?.getD x

/-- `x` is not its own representative. -/
def Nonroot (parents : Array Nat) (x : Nat) : Prop := step parents x ≠ x

instance (parents : Array Nat) (x : Nat) : Decidable (Nonroot parents x) :=
  inferInstanceAs (Decidable (_ ≠ _))

theorem search_closed (P : Nat → Prop) (parents : Array Nat)
    (hP : ∀ x, P x → P (step parents x)) : ∀ fuel x, P x → P (rangeRoot.search parents fuel x)
  | 0, x, h => by simpa [rangeRoot.search] using h
  | fuel + 1, x, h => by
      simp only [rangeRoot.search]
      split
      · exact h
      · exact search_closed P parents hP fuel _ (hP x h)

theorem rangeRoot_closed (P : Nat → Prop) (parents : Array Nat)
    (hP : ∀ x, P x → P (step parents x)) (x : Nat) (h : P x) : P (rangeRoot parents x) :=
  search_closed P parents hP _ x h

/-- Coalescing keeps the parent links a forest: every link either stays inside `[0, n)` or is a
self-loop, and an injective-on-chains rank `t` bounded by the merge count increases along links
between non-roots. -/
structure Forest (n : Nat) (parents : Array Nat) (count : Nat) : Prop where
  size : parents.size = n
  bound : ∀ x, step parents x < n ∨ step parents x = x
  rank : ∃ t : Nat → Nat, ∀ x, Nonroot parents x →
    t x < count ∧ (Nonroot parents (step parents x) → t x < t (step parents x))

theorem nonroot_lt {parents : Array Nat} {x : Nat} (h : Nonroot parents x) : x < parents.size := by
  unfold Nonroot step at h
  cases hx : parents[x]? with
  | none => rw [hx] at h; exact absurd rfl h
  | some y => exact (Array.getElem?_eq_some_iff.mp hx).1

theorem countP_lt_countP {α : Type} {l : List α} {p q : α → Bool} (hpq : ∀ a ∈ l, p a → q a)
    {a : α} (ha : a ∈ l) (hq : q a = true) (hp : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
      simp only [List.countP_cons]
      have hmono : rest.countP p ≤ rest.countP q :=
        List.countP_mono_left (fun y hy hpy => hpq y (by simp [hy]) hpy)
      rcases List.mem_cons.mp ha with hx | hx
      · subst hx; simp [hq, hp]; omega
      · have := ih (fun y hy hpy => hpq y (by simp [hy]) hpy) hx
        by_cases hpx : p x = true
        · simp [hpx, hpq x (by simp) hpx]; omega
        · simp [hpx]; split <;> omega

theorem Forest.root {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    (x : Nat) : ¬ Nonroot parents (rangeRoot parents x) := by
  obtain ⟨t, ht⟩ := hF.rank
  let D : Nat → Nat := fun x =>
    (List.range n).countP (fun y => decide (Nonroot parents y) && decide (t x ≤ t y))
  have hD : ∀ x, Nonroot parents x → 0 < D x := by
    intro x hx
    have hlt := nonroot_lt hx
    rw [hF.size] at hlt
    apply List.countP_pos_iff.mpr
    exact ⟨x, List.mem_range.mpr hlt, by simp [hx]⟩
  have hdec : ∀ x, Nonroot parents x → Nonroot parents (step parents x) →
      D (step parents x) < D x := by
    intro x hx hy
    have hxy := (ht x hx).2 hy
    have hlt := nonroot_lt hx
    rw [hF.size] at hlt
    apply countP_lt_countP (a := x)
    · intro z _ hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
      exact ⟨hz.1, by omega⟩
    · exact List.mem_range.mpr hlt
    · simp [hx]
    · simp; omega
  have hle : ∀ x, D x ≤ n := fun x => Nat.le_trans List.countP_le_length (by simp)
  have key : ∀ fuel x, (Nonroot parents x → D x ≤ fuel) →
      ¬ Nonroot parents (rangeRoot.search parents fuel x) := by
    intro fuel
    induction fuel with
    | zero =>
        intro x h hx
        simp only [rangeRoot.search] at hx
        have := hD x hx; have := h hx; omega
    | succ fuel ih =>
        intro x h
        simp only [rangeRoot.search]
        split
        · next heq =>
          intro hx; exact hx (by simpa [step] using heq)
        · next hne =>
          apply ih
          intro hy
          have hx : Nonroot parents x := by
            intro e; apply hne; simp [step] at e; simp [e]
          have h1 : D (step parents x) < D x := hdec x hx hy
          have := h hx
          change D (step parents x) ≤ fuel; omega
  exact key _ x (fun _ => by rw [hF.size]; exact hle x)

theorem step_set (parents : Array Nat) (right left z : Nat) :
    step (parents.set! right left) z =
      if z = right ∧ right < parents.size then left else step parents z := by
  unfold step
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hz : right = z
  · subst hz
    by_cases hr : right < parents.size
    · simp [hr]
    · simp [hr]
  · simp [hz, Ne.symm hz]

/-- Linking a root `right` under another root `left` keeps a forest. -/
theorem Forest.set {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    {left right : Nat} (hl : ¬ Nonroot parents left) (hne : left ≠ right) (hln : left < n) :
    Forest n (parents.set! right left) (count + 1) := by
  obtain ⟨t, ht⟩ := hF.rank
  have hs := step_set parents right left
  refine ⟨by simp [hF.size], ?_, ?_⟩
  · intro z
    rw [hs]
    split
    · exact .inl hln
    · exact hF.bound z
  · refine ⟨fun z => if z = right then count else t z, ?_⟩
    have hstepl : step (parents.set! right left) left = left := by
      rw [hs]
      split
      · next h => exact absurd h.1 hne
      · exact Classical.not_not.mp hl
    intro z hz
    unfold Nonroot at hz ⊢
    by_cases hzr : z = right ∧ right < parents.size
    · have e : step (parents.set! right left) z = left := by rw [hs]; simp [hzr]
      rw [e] at hz ⊢
      obtain ⟨rfl, _⟩ := hzr
      refine ⟨by simp, fun h => absurd hstepl h⟩
    · have e : step (parents.set! right left) z = step parents z := by
        rw [hs]; split
        · next h => exact absurd h hzr
        · rfl
      rw [e] at hz ⊢
      have hzn : Nonroot parents z := hz
      have hzne : z ≠ right := by
        intro e; subst e
        exact hzn (by unfold step; rw [Array.getElem?_eq_none (by omega)]; rfl)
      simp only [hzne, ite_false]
      refine ⟨by have := (ht z hzn).1; omega, fun hy => ?_⟩
      by_cases hyr : step parents z = right
      · rw [hyr]; simp; exact (ht z hzn).1
      · simp only [hyr, ite_false]
        have e' : step (parents.set! right left) (step parents z) = step parents (step parents z) := by
          rw [hs]; split
          · next h => exact absurd h.1 hyr
          · rfl
        rw [e'] at hy
        exact (ht z hzn).2 hy

/-- A property that holds along old links, of `left`, and that `right` passes to `left`, holds
along the new links. -/
theorem closed_set {parents : Array Nat} {left right : Nat} (P Q : Nat → Prop)
    (hP : ∀ x, P x → P (step parents x)) (hl : ¬ Nonroot parents left)
    (hQP : ∀ x, Q x → x ≠ left → P x) (hPQ : ∀ x, P x → Q x) (hrl : Q right → Q left) :
    ∀ x, Q x → Q (step (parents.set! right left) x) := by
  intro z hz
  rw [step_set]
  split
  · next h => obtain ⟨rfl, _⟩ := h; exact hrl hz
  · by_cases hzl : z = left
    · subst hzl; rw [Classical.not_not.mp hl]; exact hz
    · exact hPQ _ (hP z (hQP z hz hzl))

/-! ## Steps of the worklist phase -/

/-- `s'` agrees with `s` on the graph, the parent links, the merge count and the move table. -/
def Frame (s s' : ColoringState) : Prop :=
  s'.graph = s.graph ∧ s'.parents = s.parents ∧ s'.coalesced = s.coalesced ∧ s'.moves = s.moves

theorem Frame.refl (s : ColoringState) : Frame s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Frame.trans {a b c : ColoringState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem refreshNodes_frame (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState) :
    Frame s (refreshNodes context function indices s) := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices s
  rw [h]; exact Frame.refl _

theorem MovesOnly.frame {s s' : ColoringState} (h : MovesOnly s s') : Frame s s' := by
  obtain ⟨_, _, rfl, _⟩ := h; exact Frame.refl _

theorem removeNode_frame (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : Frame s (removeNode context function index s) := by
  unfold removeNode
  refine Frame.trans ?_ (refreshNodes_frame _ _ _ _)
  refine Frame.trans ?_ (MovesOnly.frame (enableMoves_spec _ _))
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem freezeMoves_frame (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : Frame s (freezeMoves context function index s) := by
  unfold freezeMoves
  exact (MovesOnly.frame (freezeFold_spec _ _)).trans (refreshNodes_frame _ _ _ _)

theorem combineGraph_costs (left right : Nat) (graph : Interference) :
    (combineGraph left right graph).costs = graph.costs.set! left {
      amount := (graph.costs[left]?.getD {}).amount + (graph.costs[right]?.getD {}).amount
      accesses := (graph.costs[left]?.getD {}).accesses + (graph.costs[right]?.getD {}).accesses
      unspillable := (graph.costs[left]?.getD {}).unspillable ||
        (graph.costs[right]?.getD {}).unspillable
      stackOnly := (graph.costs[left]?.getD {}).stackOnly ||
        (graph.costs[right]?.getD {}).stackOnly } := by
  unfold combineGraph
  have hloop : ∀ (l : List Nat) (g : Interference)
      (body : Nat → Interference → Id (ForInStep Interference)),
      (∀ x g, ∃ g', body x g = pure (.yield g') ∧ g'.costs = g.costs) →
      (Id.run (forIn l g body)).costs = g.costs := by
    intro l
    induction l with
    | nil => intro g body _; rfl
    | cons x rest ih =>
        intro g body hb
        obtain ⟨g', hg', hc⟩ := hb x g
        rw [List.forIn_cons, hg']
        exact (ih g' body hb).trans hc
  simp only [Id.run_bind]
  rw [hloop, hloop]
  · rfl
  all_goals
    intro x g
    split
    · exact ⟨_, rfl, by first | rw [graphEdge_costs] | rw [graphPreference_costs]⟩
    · exact ⟨_, rfl, rfl⟩

theorem combineNodes_fields (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) :
    let s' := combineNodes context function left right s
    s'.graph = combineGraph left right s.graph ∧ s'.parents = s.parents.set! right left ∧
      s'.coalesced = s.coalesced + 1 ∧ s'.moves = s.moves := by
  unfold combineNodes
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(refreshNodes_frame _ _ _ _).1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).1]
  · rw [(refreshNodes_frame _ _ _ _).2.1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.1]
  · rw [(refreshNodes_frame _ _ _ _).2.2.1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.2.1]
  · rw [(refreshNodes_frame _ _ _ _).2.2.2]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.2.2]

theorem precolored_lt {function : XFunction} {x : Nat} (h : precolored function x = true) :
    x < function.variables.size := by
  unfold precolored variableInfo at h
  rcases Nat.lt_or_ge x function.variables.size with hx | hx
  · exact hx
  · rw [Array.getElem?_eq_none hx] at h; simp at h

theorem rangeRoot_lt {parents : Array Nat} {n : Nat}
    (hb : ∀ x, step parents x < n ∨ step parents x = x) {x : Nat} (hx : x < n) :
    rangeRoot parents x < n :=
  rangeRoot_closed (· < n) parents (fun y hy => by rcases hb y with h | h; exact h; rw [h]; exact hy) x hx

theorem forIn_id_inv {α σ : Type} (P : σ → Prop) (l : List α) (body : α → σ → Id (ForInStep σ))
    (h : ∀ x ∈ l, ∀ s, P s → ∃ s', body x s = pure (.yield s') ∧ P s') :
    ∀ init, P init → P (Id.run (forIn l init body)) := by
  induction l with
  | nil => intro init hi; exact hi
  | cons x rest ih =>
      intro init hi
      obtain ⟨s', hs', hp⟩ := h x (by simp) init hi
      rw [List.forIn_cons, hs']
      exact ih (fun y hy => h y (by simp [hy])) s' hp

theorem step_range (n x : Nat) : step (List.range n).toArray x = x := by
  unfold step
  rw [List.getElem?_toArray]
  by_cases hx : x < n <;> simp [hx]

/-- An invariant preserved by each step of the worklist phase holds of its result. -/
theorem colorWorklists_preserves (context : AllocationContext) (function : XFunction)
    (I : ColoringState → Prop)
    (hremove : ∀ index s, I s → I (removeNode context function index s))
    (hcoalesce : ∀ move s, I s → I (coalesceMove context function move s))
    (hfreeze : ∀ index s, I s → I (freezeMoves context function index s)) :
    ∀ (s : ColoringState) (hinv : WorkInv s), I s → I (colorWorklists context function s hinv) := by
  intro s hinv
  induction s, hinv using colorWorklists.induct context function with
  | case1 s hinv first hs ih =>
      intro h; rw [colorWorklists]
      split
      · next index hidx => rw [hs] at hidx; cases hidx; exact ih (hremove _ _ h)
      · next hidx => rw [hs] at hidx; cases hidx
  | case2 s hinv hs first hw ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next move hm => rw [hw] at hm; cases hm; exact ih (hcoalesce _ _ h)
        · next hm => rw [hw] at hm; cases hm
  | case3 s hinv hs hw first hf ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next index hi => rw [hf] at hi; cases hi; exact ih (hfreeze _ _ h)
          · next hi => rw [hf] at hi; cases hi
  | case4 s hinv hs hw hf first hsp index ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next index' hi =>
              rw [hsp] at hi; cases hi
              exact ih (hremove _ _ (hfreeze _ _ h))
            · next hi => rw [hsp] at hi; cases hi
  | case5 s hinv hs hw hf hsp =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next hi => rw [hsp] at hi; cases hi
            · exact h

/-- The two outcomes of `coalesceMove`: nothing tracked by `Frame` changes, or two distinct roots
of a recorded move are merged, the right one not precolored. -/
theorem coalesceMove_cases (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) :
    Frame s (coalesceMove context function move s) ∨
      ∃ a b left right, s.moves[move]? = some (a, b) ∧
        ((left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a) ∨
          (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b)) ∧
        left ≠ right ∧ precolored function right = false ∧
        coalesceMove context function move s =
          combineNodes context function left right { s with workMoves := s.workMoves.erase move } := by
  unfold coalesceMove
  dsimp only
  cases hm : s.moves[move]? with
  | none =>
      left
      rw [show ((none : Option (Nat × Nat)).getD (0, 0)) = (0, 0) from rfl]
      generalize hp : (if precolored function (rangeRoot s.parents (0, 0).snd) = true then
        (rangeRoot s.parents (0, 0).snd, rangeRoot s.parents (0, 0).fst) else
        (rangeRoot s.parents (0, 0).fst, rangeRoot s.parents (0, 0).snd)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : l = r := by split at hp <;> cases hp <;> rfl
      subst hlr
      dsimp only
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact Frame.trans ⟨rfl, rfl, rfl, rfl⟩ (refreshNodes_frame _ _ _ _)
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [Option.getD_some]
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : (l = rangeRoot s.parents b ∧ r = rangeRoot s.parents a) ∨
          (l = rangeRoot s.parents a ∧ r = rangeRoot s.parents b) := by
        split at hp
        · cases hp; exact .inl ⟨rfl, rfl⟩
        · cases hp; exact .inr ⟨rfl, rfl⟩
      dsimp only
      split
      · exact .inl (Frame.trans ⟨rfl, rfl, rfl, rfl⟩ (refreshNodes_frame _ _ _ _))
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact .inr ⟨a, b, l, r, rfl, hlr, hc.1.1, Bool.eq_false_iff.mpr hc.1.2, rfl⟩
        · exact .inl ⟨rfl, rfl, rfl, rfl⟩

/-! ## Step 1: node classes never change -/

/-- The class invariant: every node keeps its initial class, links join same-class nodes, and
every recorded move joins same-class nodes. -/
structure ClassInv (function : XFunction) (g0 : Interference) (s : ColoringState) : Prop where
  cls : ∀ x, nodeClass function s.graph x = nodeClass function g0 x
  link : ∀ x, nodeClass function g0 (step s.parents x) = nodeClass function g0 x
  moves : ∀ (m a b : Nat), s.moves[m]? = some (a, b) →
    nodeClass function g0 a = nodeClass function g0 b

theorem ClassInv.frame {function : XFunction} {g0 : Interference} {s s' : ColoringState}
    (h : ClassInv function g0 s) (hf : Frame s s') : ClassInv function g0 s' := by
  obtain ⟨h1, h2, _, h4⟩ := hf
  exact ⟨by rw [h1]; exact h.cls, by rw [h2]; exact h.link, by rw [h4]; exact h.moves⟩

theorem nodeClass_combineGraph (function : XFunction) (left right x : Nat) (graph : Interference)
    (hcls : nodeClass function graph left = nodeClass function graph right)
    (hright : precolored function right = false) :
    nodeClass function (combineGraph left right graph) x = nodeClass function graph x := by
  have hc : ∀ y, ((combineGraph left right graph).costs[y]?.getD {}).stackOnly =
      if y = left ∧ left < graph.costs.size then
        ((graph.costs[left]?.getD {}).stackOnly || (graph.costs[right]?.getD {}).stackOnly)
      else (graph.costs[y]?.getD {}).stackOnly := by
    intro y
    rw [combineGraph_costs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hy : left = y
    · subst hy
      by_cases hl : left < graph.costs.size <;> simp [hl]
    · simp [hy, Ne.symm hy]
  unfold nodeClass at hcls ⊢
  have hrf : (variableInfo function right).fixed = none := by
    unfold precolored at hright; simpa using hright
  rw [hrf] at hcls
  simp only at hcls
  split
  · rfl
  · rw [hc x]
    split
    · next hx =>
      obtain ⟨rfl, _⟩ := hx
      revert hcls
      split
      · next hfix => intro _; simp_all
      · cases hsl : (graph.costs[x]?.getD {}).stackOnly <;>
          cases hsr : (graph.costs[right]?.getD {}).stackOnly <;> simp
        exact fun h => h.symm
    · rfl

theorem classInv_coalesceMove (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : ClassInv function g0 s) (move : Nat) :
    ClassInv function g0 (coalesceMove context function move s) := by
  have h1 : ClassInv function g0 { s with workMoves := s.workMoves.erase move } :=
    h.frame ⟨rfl, rfl, rfl, rfl⟩
  rcases coalesceMove_cases context function move s with hf | ⟨a, b, left, right, hm, hlr, hne, hpre, he⟩
  · exact h.frame hf
  · rw [he]
    have hroot : ∀ y, nodeClass function g0 (rangeRoot s.parents y) = nodeClass function g0 y :=
      fun y => rangeRoot_closed (fun z => nodeClass function g0 z = nodeClass function g0 y)
        s.parents (fun z hz => (h.link z).trans hz) y rfl
    have hab := h.moves move a b hm
    have hcls0 : nodeClass function g0 left = nodeClass function g0 right := by
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hroot, hroot]; exact hab.symm
      · rw [hroot, hroot]; exact hab
    obtain ⟨e1, e2, _, e4⟩ := combineNodes_fields context function left right
      { s with workMoves := s.workMoves.erase move }
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [e1, nodeClass_combineGraph function left right x _ (by rw [h.cls, h.cls]; exact hcls0) hpre]
      exact h.cls x
    · intro x
      rw [e2, step_set]
      split
      · next hx => obtain ⟨rfl, _⟩ := hx; exact hcls0
      · exact h.link x
    · rw [e4]; exact h.moves

theorem classInv_colorWorklists (context : AllocationContext) (function : XFunction)
    (g0 : Interference) (s : ColoringState) (hinv : WorkInv s) (h : ClassInv function g0 s) :
    ClassInv function g0 (colorWorklists context function s hinv) :=
  colorWorklists_preserves context function (ClassInv function g0)
    (fun _ _ h => h.frame (removeNode_frame _ _ _ _))
    (fun move _ h => classInv_coalesceMove context h move)
    (fun _ _ h => h.frame (freezeMoves_frame _ _ _ _)) s hinv h

/-! ## The initial state -/

/-- What `initialMoves` sets up: the given graph, identity parent links, no merges, and moves
that start at a node with a preference entry and join same-class register nodes. -/
def InitMoves (function : XFunction) (graph : Interference) (s : ColoringState) : Prop :=
  s.graph = graph ∧ s.parents = (List.range function.variables.size).toArray ∧ s.coalesced = 0 ∧
    ∀ (m a b : Nat), s.moves[m]? = some (a, b) →
      a < graph.preferences.size ∧ registerNode function a = true ∧
        registerNode function b = true ∧ nodeClass function graph a = nodeClass function graph b

theorem initialMoves_spec (context : AllocationContext) (function : XFunction)
    (graph : Interference) : InitMoves function graph (initialMoves context function graph) := by
  have key : ∀ (X : ColoringState) (d : Array Nat), InitMoves function graph X →
      InitMoves function graph { X with degrees := d } := fun X d h => h
  unfold initialMoves
  simp only [Id.run_bind]
  refine key _ _ ?_
  refine forIn_id_inv (InitMoves function graph) _ _ ?_ _ ⟨rfl, rfl, rfl, fun m a b h => by simp at h⟩
  intro left hleft s hs
  refine ⟨_, rfl, ?_⟩
  refine forIn_id_inv (InitMoves function graph) _ _ ?_ _ hs
  intro right hright s hs
  split
  · next hc =>
    repeat' split
    all_goals first
      | exact ⟨_, rfl, hs⟩
      | skip
    all_goals
      refine ⟨_, rfl, hs.1, hs.2.1, hs.2.2.1, ?_⟩
      intro m a b hm
      simp only [Array.getElem?_push] at hm
      split at hm
      · cases hm
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        refine ⟨?_, hc.1.1.2, hc.1.2, hc.1.1.1.2⟩
        cases hp : graph.preferences[left]? with
        | none => rw [hp] at hright; simp at hright
        | some _ => exact (Array.getElem?_eq_some_iff.mp hp).1
      · exact hs.2.2.2 m a b hm
  · exact ⟨_, rfl, hs⟩

theorem initialColoring_frame (context : AllocationContext) (function : XFunction)
    (graph : Interference) :
    Frame (initialMoves context function graph) (initialColoring context function graph) := by
  unfold initialColoring
  exact Frame.trans ⟨rfl, rfl, rfl, rfl⟩ (refreshNodes_frame _ _ _ _)

theorem classInv_initial (context : AllocationContext) (function : XFunction)
    (graph : Interference) : ClassInv function graph (initialColoring context function graph) := by
  obtain ⟨h1, h2, _, h4⟩ := initialMoves_spec context function graph
  refine ClassInv.frame ?_ (initialColoring_frame context function graph)
  exact ⟨fun x => by rw [h1], fun x => by rw [h2, step_range], fun m a b hm => (h4 m a b hm).2.2.2⟩

/-- **Step 1.** Coalescing never changes a node's class: initial moves join same-class nodes,
so the `stackOnly` flag `combineGraph` ORs into a merged node never moves it to another class. -/
theorem nodeClass_findColoring_state (context : AllocationContext) (function : XFunction)
    (graph : Interference) (x : Nat) :
    nodeClass function (colorWorklists context function (initialColoring context function graph)
      (initialColoring_work context function graph)).graph x = nodeClass function graph x :=
  (classInv_colorWorklists context function graph _ _ (classInv_initial context function graph)).cls x

/-! ## Roots after a merge -/

/-- `k` steps towards the representative. -/
def iter (parents : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter parents k (step parents x)

theorem iter_succ' (parents : Array Nat) : ∀ k x, iter parents (k + 1) x = step parents (iter parents k x)
  | 0, _ => rfl
  | k + 1, x => by
      show iter parents (k + 1) (step parents x) = _
      rw [iter_succ' parents k (step parents x)]; rfl

theorem iter_add (parents : Array Nat) : ∀ a b x, iter parents (a + b) x = iter parents b (iter parents a x)
  | 0, b, x => by simp [iter]
  | a + 1, b, x => by
      rw [Nat.add_right_comm]
      show iter parents (a + b) (step parents x) = _
      rw [iter_add parents a b]; rfl

theorem iter_fix {parents : Array Nat} {r : Nat} (h : step parents r = r) : ∀ k, iter parents k r = r
  | 0 => rfl
  | k + 1 => by show iter parents k (step parents r) = r; rw [h]; exact iter_fix h k

theorem rangeRoot_reach (parents : Array Nat) (x : Nat) : ∃ k, rangeRoot parents x = iter parents k x :=
  rangeRoot_closed (fun y => ∃ k, y = iter parents k x) parents
    (fun _ ⟨k, hk⟩ => ⟨k + 1, by rw [iter_succ', hk]⟩) x ⟨0, rfl⟩

/-- Two roots reachable from the same node are equal. -/
theorem root_eq_of_reach {parents : Array Nat} {x r r' a b : Nat} (hr : step parents r = r)
    (hr' : step parents r' = r') (ha : r = iter parents a x) (hb : r' = iter parents b x) : r = r' := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hb, iter_add, ← ha, iter_fix hr]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ha, iter_add, ← hb, iter_fix hr']

theorem Forest.step_root {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    (x : Nat) : step parents (rangeRoot parents x) = rangeRoot parents x :=
  Classical.not_not.mp (hF.root x)

/-- In a forest, a reachable root is the representative. -/
theorem Forest.rangeRoot_eq {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    {x r k : Nat} (hr : step parents r = r) (hk : r = iter parents k x) : rangeRoot parents x = r := by
  obtain ⟨j, hj⟩ := rangeRoot_reach parents x
  exact root_eq_of_reach (hF.step_root x) hr hj hk

/-- A representative is its own representative. -/
theorem Forest.rangeRoot_idem {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    (x : Nat) : rangeRoot parents (rangeRoot parents x) = rangeRoot parents x :=
  hF.rangeRoot_eq (hF.step_root x) (k := 0) rfl

/-- Linking root `right` under root `left` sends exactly the range of `right` to `left`. -/
theorem Forest.rangeRoot_set {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    {left right : Nat} (hl : ¬ Nonroot parents left) (hr : ¬ Nonroot parents right) (hne : left ≠ right)
    (hln : left < n) (x : Nat) :
    rangeRoot (parents.set! right left) x =
      if rangeRoot parents x = right ∧ right < parents.size then left else rangeRoot parents x := by
  have hl' : step parents left = left := Classical.not_not.mp hl
  have hr' : step parents right = right := Classical.not_not.mp hr
  let target : Nat → Nat := fun r => if r = right ∧ right < parents.size then left else r
  have key : ∀ k x, step parents (iter parents k x) = iter parents k x →
      ∃ j, iter (parents.set! right left) j x = target (iter parents k x) := by
    intro k
    induction k with
    | zero =>
        intro x _
        by_cases hx : x = right ∧ right < parents.size
        · refine ⟨1, ?_⟩
          show iter (parents.set! right left) 0 (step (parents.set! right left) x) = _
          simp only [target, iter, step_set, hx, and_self, ite_true]
        · exact ⟨0, by simp only [target, iter, hx, ite_false]⟩
    | succ k ih =>
        intro x hfix
        by_cases hx : x = right
        · subst hx
          have e : iter parents (k + 1) x = iter parents k x := by
            show iter parents k (step parents x) = _; rw [hr']
          rw [e] at hfix ⊢
          exact ih x hfix
        · obtain ⟨j, hj⟩ := ih (step parents x) hfix
          refine ⟨j + 1, ?_⟩
          show iter (parents.set! right left) j (step (parents.set! right left) x) = _
          rw [step_set, ite_eq_right (fun h => hx h.1)]
          exact hj
  obtain ⟨k, hk⟩ := rangeRoot_reach parents x
  have hfix : step parents (iter parents k x) = iter parents k x := hk ▸ hF.step_root x
  obtain ⟨j, hj⟩ := key k x hfix
  rw [← hk] at hj
  have hF' := hF.set hl hne hln
  refine hF'.rangeRoot_eq ?_ hj.symm
  show step _ (target (rangeRoot parents x)) = target (rangeRoot parents x)
  simp only [target]
  split
  · rw [step_set, ite_eq_right (fun h => hne h.1)]; exact hl'
  · next h => rw [step_set, ite_eq_right h]; exact hk ▸ hfix


/-! ## Active nodes and the select stack -/

theorem refreshNodes_stack (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState) :
    (refreshNodes context function indices s).stack = s.stack := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices s; rw [h]

theorem MovesOnly.stack {s s' : ColoringState} (h : MovesOnly s s') : s'.stack = s.stack := by
  obtain ⟨_, _, rfl, _⟩ := h; rfl

theorem removeNode_stack (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : (removeNode context function index s).stack = index :: s.stack := by
  unfold removeNode
  rw [refreshNodes_stack, MovesOnly.stack (enableMoves_spec _ _)]

theorem freezeMoves_stack (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : (freezeMoves context function index s).stack = s.stack := by
  unfold freezeMoves
  rw [refreshNodes_stack, MovesOnly.stack (freezeMoves_shape index s)]

theorem combineNodes_stack (context : AllocationContext) (function : XFunction) (left right : Nat)
    (s : ColoringState) : (combineNodes context function left right s).stack = s.stack := by
  unfold combineNodes
  dsimp only
  rw [refreshNodes_stack]; simp only [refreshDegrees]
  rw [MovesOnly.stack (enableMoves_spec _ _)]

/-- A move either leaves the graph, links, merge count and move table alone, or merges two distinct
representatives `left` and `right`, where `right` is not precolored and not adjacent to `left`,
and `left` is the precolored end if either end is. -/
theorem coalesceMove_merge (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) :
    Frame s (coalesceMove context function move s) ∨
    ∃ a b left right, s.moves[move]? = some (a, b) ∧
      ((left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a ∧
          precolored function (rangeRoot s.parents b) = true) ∨
        (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b ∧
          precolored function (rangeRoot s.parents b) = false)) ∧
      left ≠ right ∧ precolored function right = false ∧
      (s.graph.adjacency[left]?.getD {}).contains right = false ∧
      coalesceMove context function move s =
        combineNodes context function left right { s with workMoves := s.workMoves.erase move } := by
  have hframe : Frame s { s with workMoves := s.workMoves.erase move } := ⟨rfl, rfl, rfl, rfl⟩
  unfold coalesceMove
  dsimp only
  cases hm : s.moves[move]? with
  | none =>
      left
      rw [show ((none : Option (Nat × Nat)).getD (0, 0)) = (0, 0) from rfl]
      generalize hp : (if precolored function (rangeRoot s.parents (0, 0).snd) = true then
        (rangeRoot s.parents (0, 0).snd, rangeRoot s.parents (0, 0).fst) else
        (rangeRoot s.parents (0, 0).fst, rangeRoot s.parents (0, 0).snd)) = pr
      obtain ⟨left, right⟩ := pr
      have hlr : left = right := by split at hp <;> cases hp <;> rfl
      subst hlr
      dsimp only
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact hframe.trans (refreshNodes_frame _ _ _ _)
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [Option.getD_some]
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨left, right⟩ := pr
      have hcase : (left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a ∧
          precolored function (rangeRoot s.parents b) = true) ∨
          (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b ∧
          precolored function (rangeRoot s.parents b) = false) := by
        split at hp
        · next h => cases hp; exact .inl ⟨rfl, rfl, h⟩
        · next h => cases hp; exact .inr ⟨rfl, rfl, by simpa using h⟩
      dsimp only
      split
      · exact .inl (hframe.trans (refreshNodes_frame _ _ _ _))
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
          exact .inr ⟨a, b, left, right, rfl, hcase, hc.1.1, hc.1.2, hc.2, rfl⟩
        · exact .inl (hframe.trans ⟨rfl, rfl, rfl, rfl⟩)

theorem coalesceMove_stack (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) : (coalesceMove context function move s).stack = s.stack := by
  obtain ⟨_, _, _, h | h | h⟩ := CompCert4Lean.Allocator.Complete.coalesceMove_cases context function move s <;>
    simp only [h, refreshNodes_stack, combineNodes_stack]

theorem coalesceMove_active (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) (x : Nat) (h : (coalesceMove context function move s).active.contains x = true) :
    s.active.contains x = true := by
  obtain ⟨_, _, _, h' | h' | h'⟩ := CompCert4Lean.Allocator.Complete.coalesceMove_cases context function move s <;> rw [h'] at h
  · rwa [refreshNodes_active] at h
  · rw [combineNodes_active, Std.TreeSet.contains_erase] at h
    simp only [Bool.and_eq_true] at h; exact h.2
  · exact h

/-- `colorWorklists_preserves`, where a removed node is known to be active. -/
theorem colorWorklists_preserves_active (context : AllocationContext) (function : XFunction)
    (I : ColoringState → Prop)
    (hremove : ∀ index s, s.active.contains index = true → I s → I (removeNode context function index s))
    (hcoalesce : ∀ move s, I s → I (coalesceMove context function move s))
    (hfreeze : ∀ index s, I s → I (freezeMoves context function index s)) :
    ∀ (s : ColoringState) (hinv : WorkInv s), I s → I (colorWorklists context function s hinv) := by
  intro s hinv
  induction s, hinv using colorWorklists.induct context function with
  | case1 s hinv first hs ih =>
      intro h; rw [colorWorklists]
      split
      · next index hidx =>
        rw [hs] at hidx; cases hidx
        exact ih (hremove _ _ (hinv first (by simp [Std.TreeSet.contains_min? hs])) h)
      · next hidx => rw [hs] at hidx; cases hidx
  | case2 s hinv hs first hw ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next move hm => rw [hw] at hm; cases hm; exact ih (hcoalesce _ _ h)
        · next hm => rw [hw] at hm; cases hm
  | case3 s hinv hs hw first hf ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next index hi => rw [hf] at hi; cases hi; exact ih (hfreeze _ _ h)
          · next hi => rw [hf] at hi; cases hi
  | case4 s hinv hs hw hf first hsp index ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next index' hi =>
              rw [hsp] at hi; cases hi
              have hmem := foldl_select_mem s.spill (fun candidate best => cheaperSpill context function s candidate best)
                first (Std.TreeSet.contains_min? hsp)
              refine ih (hremove _ _ ?_ (hfreeze _ _ h))
              rw [freezeMoves_active]
              have hmem' : s.spill.contains index = true := hmem
              exact hinv _ (by simp [hmem'])
            · next hi => rw [hsp] at hi; cases hi
  | case5 s hinv hs hw hf hsp =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next hi => rw [hsp] at hi; cases hi
            · exact h

/-- Precolored nodes are never active, never stacked, and stay their own representatives. -/
structure Free (function : XFunction) (s : ColoringState) : Prop where
  active : ∀ x, s.active.contains x = true → precolored function x = false
  stack : ∀ x ∈ s.stack, precolored function x = false
  root : ∀ x, precolored function x = true → step s.parents x = x

theorem Free.frame {function : XFunction} {s s' : ColoringState} (h : Free function s)
    (hf : Frame s s') (ha : ∀ x, s'.active.contains x = true → s.active.contains x = true)
    (hs : s'.stack = s.stack) : Free function s' :=
  ⟨fun x hx => h.active x (ha x hx), fun x hx => h.stack x (hs ▸ hx), fun x hx => hf.2.1 ▸ h.root x hx⟩

theorem colorWorklists_free (context : AllocationContext) (function : XFunction) :
    ∀ (s : ColoringState) (hinv : WorkInv s), Free function s →
      Free function (colorWorklists context function s hinv) := by
  apply colorWorklists_preserves_active
  · intro index s hact h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [removeNode_active, Std.TreeSet.contains_erase] at hx
      simp only [Bool.and_eq_true] at hx; exact h.active x hx.2
    · rw [removeNode_stack, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.active x hact
      · exact h.stack x hx
    · rw [(removeNode_frame context function index s).2.1]; exact h.root x hx
  · intro move s h
    have ha := coalesceMove_active context function move s
    have hs := coalesceMove_stack context function move s
    rcases coalesceMove_merge context function move s with hf | ⟨_, _, left, right, _, _, _, hright, _, he⟩
    · exact h.frame hf ha hs
    · refine ⟨fun x hx => h.active x (ha x hx), fun x hx => h.stack x (hs ▸ hx), fun x hx => ?_⟩
      rw [he, (combineNodes_fields context function left right _).2.1, step_set]
      have : x ≠ right := fun e => by rw [e, hright] at hx; cases hx
      rw [ite_eq_right (fun e => this e.1)]
      exact h.root x hx
  · intro index s h
    exact h.frame (freezeMoves_frame context function index s)
      (fun x hx => by rwa [freezeMoves_active] at hx) (freezeMoves_stack context function index s)

theorem initialMoves_free (context : AllocationContext) (function : XFunction)
    (graph : Interference) : Free function (initialMoves context function graph) := by
  let A : IndexSet := graph.present.foldl (fun result index =>
    if precolored function index then result else result.insert index) {}
  have hA : ∀ x, A.contains x = true → precolored function x = false := by
    intro x hx
    simp only [A] at hx
    rw [Std.TreeSet.foldl_eq_foldl_toList] at hx
    generalize graph.present.toList = l at hx
    suffices ∀ (l : List Nat) (B : IndexSet), (∀ x, B.contains x = true → precolored function x = false) →
        ∀ x, (l.foldl (fun result index =>
          if precolored function index then result else result.insert index) B).contains x = true →
          precolored function x = false from this l {} (fun _ h => by simp at h) x hx
    intro l
    induction l with
    | nil => intro B hB; exact hB
    | cons y l ih =>
        intro B hB
        apply ih
        intro z hz
        dsimp only at hz
        split at hz
        · exact hB z hz
        · next hy =>
          rw [Std.TreeSet.contains_insert] at hz
          simp only [Bool.or_eq_true, beq_iff_eq] at hz
          rcases hz with hz | hz
          · rw [← Std.LawfulEqOrd.compare_eq_iff_eq.mp hz]; simpa using hy
          · exact hB z hz
  let P : ColoringState → Prop := fun X =>
    X.active = A ∧ X.stack = [] ∧ X.parents = (List.range function.variables.size).toArray
  have key : ∀ (X : ColoringState) (d : Array Nat), P X → P { X with degrees := d } := fun X d h => h
  have hP : P (initialMoves context function graph) := by
    unfold initialMoves
    simp only [Id.run_bind]
    refine key _ _ ?_
    refine forIn_id_inv P _ _ ?_ _ ⟨rfl, rfl, rfl⟩
    intro left _ s hs
    refine ⟨_, rfl, ?_⟩
    refine forIn_id_inv P _ _ ?_ _ hs
    intro right _ s hs
    split
    · repeat' split
      all_goals first
        | exact ⟨_, rfl, hs⟩
        | exact ⟨_, rfl, hs.1, hs.2.1, hs.2.2⟩
    · exact ⟨_, rfl, hs⟩
  refine ⟨fun x hx => hA x (hP.1 ▸ hx), fun x hx => ?_, fun x _ => by rw [hP.2.2, step_range]⟩
  rw [hP.2.1] at hx; cases hx

theorem initialColoring_free (context : AllocationContext) (function : XFunction)
    (graph : Interference) : Free function (initialColoring context function graph) := by
  have h := initialMoves_free context function graph
  unfold initialColoring
  refine h.frame ?_ (fun x hx => by rwa [refreshNodes_active] at hx) (refreshNodes_stack _ _ _ _)
  exact (refreshNodes_frame _ _ _ _)

/-! ## Step 2: the degree cache

For active nodes `degree` is `uncachedDegree`. This holds provided adjacency is symmetric
between active nodes, irreflexive, and active nodes lie within the adjacency array (`DegInv`).
Out-of-range nodes are exact for free: `set!` never grows `degrees`, so `degree` falls back
to `uncachedDegree` there. -/

/-- The adjacency set of `a`, empty outside the array. -/
abbrev adj (g : Interference) (a : Nat) : IndexSet := g.adjacency[a]?.getD {}

theorem getD_modify (xs : Array IndexSet) (i y : Nat) (f : IndexSet → IndexSet) :
    (xs.modify i f)[y]?.getD {} = if i = y ∧ y < xs.size then f (xs[y]?.getD {}) else xs[y]?.getD {} := by
  rw [Array.getElem?_modify]
  by_cases h : i = y
  · subst h
    by_cases hy : i < xs.size
    · simp [hy, Array.getElem?_eq_getElem hy]
    · simp [hy, Array.getElem?_eq_none (Nat.le_of_not_lt hy)]
  · simp [h]

theorem getD_set (xs : Array IndexSet) (i y : Nat) (v : IndexSet) :
    (xs.set! i v)[y]?.getD {} = if i = y ∧ y < xs.size then v else xs[y]?.getD {} := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i = y
  · subst h
    by_cases hy : i < xs.size <;> simp [hy]
  · simp [h]

theorem graphEdge_size (l n : Nat) (g : Interference) :
    (graphEdge l n g).adjacency.size = g.adjacency.size := by
  unfold graphEdge graphTouch
  split
  · rfl
  · dsimp only; split <;> simp

theorem graphEdge_adj (l n : Nat) (g : Interference) (hne : l ≠ n) (y : Nat) :
    adj (graphEdge l n g) y =
      if y = l ∧ l < g.adjacency.size then (adj g l).insert n
      else if y = n ∧ n < g.adjacency.size then (adj g n).insert l else adj g y := by
  unfold graphEdge graphTouch adj
  have hb : (l == n) = false := by simpa using hne
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  split
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [getD_modify, getD_modify, Array.size_modify]
    by_cases h1 : y = l
    · subst h1; simp [hs.1, Ne.symm hne]
    · by_cases h2 : y = n
      · subst h2; simp [hs.2, hne, h1]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  · next hs =>
    rw [getD_set, getD_set, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    by_cases h1 : y = l
    · subst h1; by_cases hl : y < g.adjacency.size <;> simp [hl, Ne.symm hne, hne]
    · by_cases h2 : y = n
      · subst h2; by_cases hn : y < g.adjacency.size <;> simp [hn, hne, h1]
      · simp [Ne.symm h1, Ne.symm h2, h1, h2]

theorem graphPreference_adjacency (l n : Nat) (g : Interference) :
    (graphPreference l n g).adjacency = g.adjacency := by
  unfold graphPreference graphTouch
  split <;> rfl


theorem forIn_id_prefix {α σ : Type} (I : List α → σ → Prop) (body : α → σ → Id (ForInStep σ)) :
    ∀ (l done : List α) (init : σ), I done init →
      (∀ x ∈ l, ∀ d s, I d s → ∃ s', body x s = pure (.yield s') ∧ I (d ++ [x]) s') →
      I (done ++ l) (Id.run (forIn l init body)) := by
  intro l
  induction l with
  | nil => intro done init h _; simpa using h
  | cons x rest ih =>
      intro done init h hb
      obtain ⟨s', hs', hi⟩ := hb x (by simp) done init h
      rw [List.forIn_cons, hs']
      have := ih (done ++ [x]) s' hi (fun y hy => hb y (by simp [hy]))
      simpa using this

theorem contains_ins (S : IndexSet) (a z : Nat) : (S.insert a).contains z = (z == a || S.contains z) := by
  rw [Measures.contains_insert]; congr 1; grind

theorem contains_del (S : IndexSet) (a z : Nat) : (S.erase a).contains z = (z != a && S.contains z) := by
  rw [Std.TreeSet.contains_erase]; congr 1; grind

/-- The first loop of `combineGraph` after processing the neighbours `P` of `right`. -/
def CombineAt (g : Interference) (left right : Nat) (P : List Nat) (cur : Interference) : Prop :=
  cur.adjacency.size = g.adjacency.size ∧ ∀ y z, y < g.adjacency.size →
    (adj cur y).contains z =
      if y = left then (adj g left).contains z || (decide (z ∈ P) && z != left)
      else if y ∈ P then ((adj g y).contains z && z != right) || z == left
      else (adj g y).contains z

theorem combineAt_step (g : Interference) (left right : Nat) (hlr : left ≠ right)
    (hrr : (adj g right).contains right = false) (hrl : (adj g left).contains right = false)
    (x : Nat) (hx : (adj g right).contains x = true) (d : List Nat)
    (hrd : right ∉ d) (cur : Interference)
    (h : CombineAt g left right d cur) :
    CombineAt g left right (d ++ [x])
      (if (x != left) = true then
        graphEdge left x { cur with adjacency := cur.adjacency.modify x (·.erase right) }
       else { cur with adjacency := cur.adjacency.modify x (·.erase right) }) := by
  obtain ⟨hsz, hc⟩ := h
  have hxr : x ≠ right := by intro e; subst e; rw [hrr] at hx; cases hx
  have hc1 : ∀ y z, y < g.adjacency.size →
      (adj { cur with adjacency := cur.adjacency.modify x (·.erase right) } y).contains z =
        if x = y then (z != right && (adj cur y).contains z) else (adj cur y).contains z := by
    intro y z hy
    simp only [adj]
    rw [getD_modify]
    by_cases e : x = y
    · subst e; rw [if_pos ⟨rfl, by rw [hsz]; exact hy⟩, if_pos rfl, contains_del]
    · rw [if_neg (fun h => e h.1), if_neg e]
  split
  · next hxl =>
    have hxl : x ≠ left := by simpa using hxl
    refine ⟨by rw [graphEdge_size, Array.size_modify, hsz], fun y z hy => ?_⟩
    rw [graphEdge_adj _ _ _ (Ne.symm hxl)]
    simp only [Array.size_modify, hsz]
    by_cases e1 : y = left
    · subst e1
      simp only [hy, and_self, ↓reduceIte, contains_ins]
      rw [hc1 _ _ hy, if_neg hxl, hc _ _ hy, if_pos rfl]
      by_cases ez : z = x
      · subst ez; simp [hxl]
      · simp [ez]
    · by_cases e2 : y = x
      · subst e2
        have hyl : (y < g.adjacency.size) = True := by simp [hy]
        simp only [e1, false_and, ↓reduceIte, hy, and_self, contains_ins]
        rw [hc1 _ _ hy, if_pos rfl, hc _ _ hy, if_neg e1]
        clear hc hc1
        have hdx : (y ∈ d ++ [y]) = True := by simp
        simp only [hdx, ↓reduceIte]
        generalize (adj g y).contains z = b
        by_cases hm : y ∈ d <;> simp only [hm, ↓reduceIte] <;> grind
      · simp only [e1, false_and, ↓reduceIte, e2]
        rw [hc1 _ _ hy, if_neg (Ne.symm e2), hc _ _ hy, if_neg e1]
        simp [e2]
  · next hxl =>
    have hxl : x = left := by simpa using hxl
    subst hxl
    refine ⟨by simp [hsz], fun y z hy => ?_⟩
    rw [hc1 _ _ hy, hc _ _ hy]
    by_cases e1 : y = x
    · subst e1
      simp only [↓reduceIte]
      clear hc hc1
      by_cases ezr : z = right
      · subst ezr; simp [hrl, hrd]
      · grind
    · simp [e1, Ne.symm e1]


theorem mem_toList_contains (S : IndexSet) (z : Nat) : z ∈ S.toList ↔ S.contains z = true := by
  rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains]

/-- How a merge changes adjacency, for nodes inside the array: `left` gains the neighbours of
`right`, each of those trades `right` for `left`, and nothing else changes. -/
theorem combineGraph_adj (left right : Nat) (g : Interference) (hlr : left ≠ right)
    (hrr : (adj g right).contains right = false) (hrl : (adj g left).contains right = false) :
    (combineGraph left right g).adjacency.size = g.adjacency.size ∧
      ∀ y z, y < g.adjacency.size →
        (adj (combineGraph left right g) y).contains z =
          if y = left then (adj g left).contains z || ((adj g right).contains z && z != left)
          else if (adj g right).contains y then ((adj g y).contains z && z != right) || z == left
          else (adj g y).contains z := by
  have hloop2 : ∀ (l : List Nat) (g : Interference)
      (body : Nat → Interference → Id (ForInStep Interference)),
      (∀ x g, ∃ g', body x g = pure (.yield g') ∧ g'.adjacency = g.adjacency) →
      (Id.run (forIn l g body)).adjacency = g.adjacency := by
    intro l
    induction l with
    | nil => intro g body _; rfl
    | cons x rest ih =>
        intro g body hb
        obtain ⟨g', hg', hc⟩ := hb x g
        rw [List.forIn_cons, hg']
        exact (ih g' body hb).trans hc
  have h1 := forIn_id_prefix (fun d cur => right ∉ d ∧ CombineAt g left right d cur)
    (fun neighbor (r : Interference) =>
      (if (neighbor != left) = true then
        pure (ForInStep.yield (graphEdge left neighbor
          { r with adjacency := r.adjacency.modify neighbor (·.erase right) }))
       else pure (ForInStep.yield { r with adjacency := r.adjacency.modify neighbor (·.erase right) }) :
        Id (ForInStep Interference)))
    (adj g right).toList [] g
    ⟨by simp, rfl, fun y z _ => by
      split
      · next h => subst h; simp
      · simp⟩
    (fun x hx d cur hc => by
      have hx' := (mem_toList_contains _ _).mp hx
      have hxr : x ≠ right := by intro e; subst e; rw [hrr] at hx'; cases hx'
      have step := combineAt_step g left right hlr hrr hrl x hx' d hc.1 cur hc.2
      have hn : right ∉ d ++ [x] := by simp [hc.1, Ne.symm hxr]
      split
      · next h => exact ⟨_, rfl, hn, by rw [if_pos h] at step; exact step⟩
      · next h => exact ⟨_, rfl, hn, by rw [if_neg h] at step; exact step⟩)
  simp only [List.nil_append] at h1
  obtain ⟨_, hsz, hc⟩ := h1
  unfold combineGraph
  simp only [Id.run_bind]
  erw [hloop2]
  · refine ⟨hsz, fun y z hy => ?_⟩
    erw [hc y z hy]
    simp only [mem_toList_contains, decide_eq_true_eq]
    rfl
  · intro x g'
    split
    · exact ⟨_, rfl, by rw [graphPreference_adjacency]⟩
    · exact ⟨_, rfl, rfl⟩


/-! ### Counting neighbours -/

theorem nodup_toList (S : IndexSet) : S.toList.Nodup :=
  Std.TreeSet.distinct_toList.imp fun h e => h (Nat.compare_eq_eq.mpr e)

theorem countP_congr_sets (p q : Nat → Bool) (S T : IndexSet)
    (hm : ∀ z, S.contains z = T.contains z) (hp : ∀ z, T.contains z = true → p z = q z) :
    S.toList.countP p = T.toList.countP q := by
  have hperm : S.toList.Perm T.toList :=
    (List.perm_ext_iff_of_nodup (nodup_toList S) (nodup_toList T)).mpr fun z => by
      rw [mem_toList_contains, mem_toList_contains, hm]
  rw [hperm.countP_eq]
  exact List.countP_congr fun z hz => by
    rw [hp z ((mem_toList_contains _ _).mp hz)]

theorem countP_remove (p : Nat → Bool) (S T : IndexSet) (a : Nat)
    (hm : ∀ z, T.contains z = (S.contains z && z != a)) :
    S.toList.countP p = T.toList.countP p + (if S.contains a && p a then 1 else 0) := by
  by_cases ha : S.contains a = true
  · have hperm : S.toList.Perm (a :: T.toList) := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList S) ?_).mpr fun z => ?_
      · refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_toList T⟩
        have := (mem_toList_contains _ _).mp h; rw [hm] at this; simp at this
      · rw [List.mem_cons, mem_toList_contains, mem_toList_contains, hm]
        by_cases e : z = a
        · subst e; simp [ha]
        · simp [e]
    rw [hperm.countP_eq, List.countP_cons, ha]
    cases p a <;> simp
  · have hb : S.contains a = false := Bool.eq_false_iff.mpr ha
    rw [hb]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine countP_congr_sets p p S T (fun z => ?_) (fun _ _ => rfl)
    rw [hm]
    by_cases e : z = a
    · subst e; simp [hb]
    · simp [e]

theorem foldl_count (p : Nat → Bool) (l : List Nat) (n : Nat) :
    l.foldl (fun count other => if p other then count + 1 else count) n = n + l.countP p := by
  induction l generalizing n with
  | nil => rfl
  | cons x rest ih =>
      rw [List.foldl_cons, ih, List.countP_cons]
      cases p x <;> simp <;> omega

/-- `countsNeighbor`, read through the active set rather than its cache. -/
def Counts (context : AllocationContext) (function : XFunction) (g : Interference) (active : IndexSet)
    (classId z : Nat) : Bool :=
  match (variableInfo function z).fixed with
  | some (.R register) => machineClass register == classId && !context.reserved.any (regEqual register)
  | some (.S ..) => false
  | none => active.contains z && nodeClass function g z == classId

theorem countsNeighbor_eq (function : XFunction) (s : ColoringState) (c z : Nat) :
    countsNeighbor context function s c z = Counts context function s.graph s.active c z := by
  unfold countsNeighbor Counts nodeClass
  rw [IndexSetCache.contains_eq]
  rcases h : (variableInfo function z).fixed with _ | ⟨r | ⟨_, _, _⟩⟩ <;> simp [h]

theorem uncached_eq (function : XFunction) (s : ColoringState) (x : Nat) :
    uncachedDegree context function s x =
      (adj s.graph x).toList.countP
        (Counts context function s.graph s.active (nodeClass function s.graph x)) := by
  unfold uncachedDegree
  rw [Std.TreeSet.foldl_eq_foldl_toList, foldl_count, Nat.zero_add]
  exact List.countP_congr fun z _ => by rw [countsNeighbor_eq]


theorem contains_filterSet (S init : IndexSet) (p : Nat → Bool) (z : Nat) :
    (S.foldl (fun result value => if p value then result.insert value else result) init).contains z =
      (init.contains z || (S.contains z && p z)) := by
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hm : ∀ (l : List Nat) (init : IndexSet),
      (l.foldl (fun result value => if p value then result.insert value else result) init).contains z =
        (init.contains z || (decide (z ∈ l) && p z)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x rest ih =>
        intro init
        rw [List.foldl_cons, ih]
        split
        · next hp =>
          rw [contains_ins]
          by_cases e : z = x
          · subst e; simp [hp]
          · have : (z == x) = false := by simpa using e
            simp [e, this]
        · next hp =>
          by_cases e : z = x
          · subst e; simp [hp]
          · simp [e]
  rw [hm]
  congr 2
  simp only [mem_toList_contains]
  cases S.contains z <;> rfl

/-- Writing `F n` at each `n ∈ L`, in any order. -/
theorem fold_set_fun (L : List Nat) (F : Nat → Nat) (d : Array Nat) (x : Nat) :
    ((L.map fun n => (n, F n)).foldl (fun d p => d.set! p.1 p.2) d)[x]? =
      if x ∈ L ∧ x < d.size then some (F x) else d[x]? := by
  induction L generalizing d with
  | nil => simp
  | cons n rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases e : x = n
      · subst e; by_cases hx : x < d.size <;> simp [hx]
      · by_cases hx : x ∈ rest <;> simp [hx, e, Ne.symm e]

/-- Decrementing each `n ∈ L` once, for a duplicate-free `L`. -/
theorem fold_dec (L : List Nat) (hL : L.Nodup) (d : Array Nat) (x : Nat) :
    (L.foldl (fun d n => d.set! n ((d[n]?.getD 0) - 1)) d)[x]? =
      if x ∈ L then d[x]?.map (· - 1) else d[x]? := by
  induction L generalizing d with
  | nil => simp
  | cons n rest ih =>
      obtain ⟨hn, hrest⟩ := List.nodup_cons.mp hL
      rw [List.foldl_cons, ih hrest, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases e : x = n
      · subst e
        by_cases hx : x < d.size
        · simp [hn, hx]
        · simp [hn, hx]
      · by_cases hx : x ∈ rest <;> simp [hx, e, Ne.symm e]


/-! ### The invariant -/

/-- The degree-cache invariant: classes are stable (step 1), active nodes are unfixed and inside
the adjacency array, adjacency is irreflexive and symmetric between active nodes, and the cache
is exact on active nodes. -/
structure DegInv (context : AllocationContext) (function : XFunction) (g0 : Interference) (s : ColoringState) : Prop where
  cls : ClassInv function g0 s
  lt : ∀ x, s.active.contains x = true → x < s.graph.adjacency.size
  unfixed : ∀ x, s.active.contains x = true → precolored function x = false
  irr : ∀ x, (adj s.graph x).contains x = false
  sym : ∀ a b, s.active.contains a = true → s.active.contains b = true →
    (adj s.graph a).contains b = true → (adj s.graph b).contains a = true
  exact : ∀ x, s.active.contains x = true → degree context function s x = uncachedDegree context function s x

/-- `s'` agrees with `s` on everything the degree invariant reads. -/
def Keep (s s' : ColoringState) : Prop :=
  Frame s s' ∧ s'.active = s.active ∧ s'.degrees = s.degrees

theorem Keep.trans {a b c : ColoringState} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem uncached_congr (function : XFunction) {s s' : ColoringState} (hg : s'.graph = s.graph)
    (ha : s'.active = s.active) (x : Nat) :
    uncachedDegree context function s' x = uncachedDegree context function s x := by
  rw [uncached_eq, uncached_eq, hg, ha]

theorem DegInv.keep {function : XFunction} {g0 : Interference} {s s' : ColoringState}
    (h : DegInv context function g0 s) (hk : Keep s s') : DegInv context function g0 s' := by
  obtain ⟨hf, ha, hd⟩ := hk
  have hg := hf.1
  refine ⟨h.cls.frame hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hg]; rw [ha] at hx; exact h.lt x hx
  · intro x hx; rw [ha] at hx; exact h.unfixed x hx
  · intro x; rw [hg]; exact h.irr x
  · intro a b ha' hb' hab; rw [ha] at ha' hb'; rw [hg] at hab ⊢; exact h.sym a b ha' hb' hab
  · intro x hx
    rw [ha] at hx
    have e : degree context function s' x = degree context function s x := by
      unfold degree; rw [hd, uncached_congr function hg ha]
    rw [e, h.exact x hx, uncached_congr function hg ha]

theorem refreshNodes_keep (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState) : Keep s (refreshNodes context function indices s) := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices s
  rw [h]; exact ⟨Frame.refl _, rfl, rfl⟩

theorem MovesOnly.keep {s s' : ColoringState} (h : MovesOnly s s') : Keep s s' := by
  obtain ⟨_, _, rfl, _⟩ := h; exact ⟨Frame.refl _, rfl, rfl⟩

theorem freezeMoves_keep (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : Keep s (freezeMoves context function index s) := by
  unfold freezeMoves
  exact (MovesOnly.keep (freezeFold_spec _ _)).trans (refreshNodes_keep _ _ _ _)

/-- `Counts` after removing `index` from the active set. -/
theorem counts_erase (function : XFunction) (g : Interference) (active : IndexSet) (index c z : Nat)
    (hi : precolored function index = false) :
    Counts context function g (active.erase index) c z = (Counts context function g active c z && z != index) := by
  unfold Counts
  rcases h : (variableInfo function z).fixed with _ | ⟨r | ⟨_, _, _⟩⟩
  · simp only [contains_del]; cases active.contains z <;> cases (z != index) <;> simp
  · have : z ≠ index := by
      intro e; subst e; unfold precolored at hi; rw [h] at hi; simp at hi
    simp [this]
  · simp

/-- Counting over `S` with a predicate that excludes `a`. -/
theorem countP_drop (p : Nat → Bool) (S : IndexSet) (a : Nat) :
    S.toList.countP (fun z => p z && z != a) + (if S.contains a && p a then 1 else 0) =
      S.toList.countP p := by
  have hm : ∀ z, (S.erase a).contains z = (S.contains z && z != a) := fun z => by
    rw [contains_del]; cases S.contains z <;> simp
  rw [countP_remove p S (S.erase a) a hm,
    countP_remove (fun z => p z && z != a) S (S.erase a) a hm]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  congr 1
  refine countP_congr_sets _ _ _ _ (fun _ => rfl) fun z hz => ?_
  rw [contains_del] at hz
  simp only [Bool.and_eq_true] at hz
  rw [hz.1]; simp


theorem removeNode_fields (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) :
    let s' := removeNode context function index s
    s'.graph = s.graph ∧ s'.active = s.active.erase index ∧
      s'.degrees = (adjacent context function s index).toList.foldl
        (fun d n => d.set! n ((d[n]?.getD 0) - 1)) s.degrees := by
  unfold removeNode
  dsimp only
  have k := (MovesOnly.keep (enableMoves_spec ((adjacent context function s index).insert index)
      { s with
        active := s.active.erase index
        activeCache := IndexSetCache.erase s.active s.activeCache index
        stack := index :: s.stack
        degrees := (adjacent context function s index).foldl (fun degrees neighbor =>
          degrees.set! neighbor ((degrees[neighbor]?.getD 0) - 1)) s.degrees })).trans
    (refreshNodes_keep context function ((adjacent context function s index).insert index) _)
  refine ⟨k.1.1, k.2.1, ?_⟩
  rw [k.2.2, Std.TreeSet.foldl_eq_foldl_toList]

theorem adjacent_contains (function : XFunction) (s : ColoringState) (index x : Nat) :
    (adjacent context function s index).contains x =
      ((adj s.graph index).contains x &&
        Counts context function s.graph s.active (nodeClass function s.graph index) x) := by
  unfold adjacent
  rw [contains_filterSet]
  simp [countsNeighbor_eq]

theorem counts_active (function : XFunction) (g : Interference) (active : IndexSet) (c z : Nat)
    (hz : precolored function z = false) :
    Counts context function g active c z = (active.contains z && nodeClass function g z == c) := by
  unfold Counts
  have : (variableInfo function z).fixed = none := by unfold precolored at hz; simpa using hz
  rw [this]

theorem degInv_removeNode (context : AllocationContext) {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : DegInv context function g0 s) (index : Nat) (hi : s.active.contains index = true) :
    DegInv context function g0 (removeNode context function index s) := by
  obtain ⟨hg, ha, hd⟩ := removeNode_fields context function index s
  have hif := h.unfixed index hi
  have hsub : ∀ x, (removeNode context function index s).active.contains x = true →
      s.active.contains x = true ∧ x ≠ index := by
    intro x hx; rw [ha, contains_del] at hx; simp only [Bool.and_eq_true, bne_iff_ne] at hx
    exact ⟨hx.2, hx.1⟩
  refine ⟨h.cls.frame (removeNode_frame _ _ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hg]; exact h.lt x (hsub x hx).1
  · intro x hx; exact h.unfixed x (hsub x hx).1
  · intro x; rw [hg]; exact h.irr x
  · intro a b ha' hb' hab; rw [hg] at hab ⊢; exact h.sym a b (hsub a ha').1 (hsub b hb').1 hab
  · intro x hx
    obtain ⟨hxa, hxi⟩ := hsub x hx
    have hxf := h.unfixed x hxa
    -- the true degree drops by one exactly when `index` was a counted neighbour of `x`
    have hu : uncachedDegree context function (removeNode context function index s) x +
        (if (adj s.graph x).contains index &&
          Counts context function s.graph s.active (nodeClass function s.graph x) index then 1 else 0) =
        uncachedDegree context function s x := by
      rw [uncached_eq, uncached_eq, hg, ha,
        ← countP_drop (Counts context function s.graph s.active (nodeClass function s.graph x)) _ index]
      have e1 : ∀ z, Counts context function s.graph (s.active.erase index) (nodeClass function s.graph x) z =
          (Counts context function s.graph s.active (nodeClass function s.graph x) z && z != index) :=
        fun z => counts_erase _ _ _ _ _ _ hif
      have e2 : (adj s.graph x).toList.countP
          (Counts context function s.graph (s.active.erase index) (nodeClass function s.graph x)) =
          (adj s.graph x).toList.countP
            (fun z => Counts context function s.graph s.active (nodeClass function s.graph x) z && z != index) :=
        List.countP_congr fun z _ => by rw [e1]
      rw [e2]
    have hiff : (adjacent context function s index).contains x =
        ((adj s.graph x).contains index &&
          Counts context function s.graph s.active (nodeClass function s.graph x) index) := by
      rw [adjacent_contains, counts_active _ _ _ _ _ hxf, counts_active _ _ _ _ _ hif, hxa, hi]
      cases e1 : (adj s.graph index).contains x <;> cases e2 : (adj s.graph x).contains index
      · rfl
      · rw [h.sym x index hxa hi e2] at e1; cases e1
      · rw [h.sym index x hi hxa e1] at e2; cases e2
      · simp only [Bool.true_and]
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
    have hex := h.exact x hxa
    unfold degree at hex ⊢
    rw [hd, fold_dec _ (nodup_toList _)]
    simp only [mem_toList_contains, hiff]
    by_cases hc : ((adj s.graph x).contains index &&
        Counts context function s.graph s.active (nodeClass function s.graph x) index) = true
    · rw [if_pos hc]
      rw [hc] at hu
      cases hdx : s.degrees[x]? with
      | none => simp
      | some v =>
        rw [hdx] at hex; simp only at hex; simp only [↓reduceIte] at hu; simp only [Option.map_some]
        omega
    · rw [if_neg hc]
      rw [Bool.eq_false_iff.mpr hc] at hu
      cases hdx : s.degrees[x]? with
      | none => simp
      | some v =>
        rw [hdx] at hex; simp only at hex; simp only [Bool.false_eq_true, ↓reduceIte] at hu
        simp only; omega


theorem fold_set_gen (step : Array Nat → Nat × Nat → Array Nat)
    (hstep : ∀ d i v, step d (i, v) = d.set! i v) (L : List Nat) (F : Nat → Nat) (d : Array Nat)
    (x : Nat) :
    ((L.map fun n => (n, F n)).foldl step d)[x]? =
      if x ∈ L ∧ x < d.size then some (F x) else d[x]? := by
  have : (L.map fun n => (n, F n)).foldl step d =
      (L.map fun n => (n, F n)).foldl (fun d p => d.set! p.1 p.2) d := by
    congr 1; funext d p; obtain ⟨i, v⟩ := p; exact hstep d i v
  rw [this, fold_set_fun]

theorem fold_set_size (step : Array Nat → Nat × Nat → Array Nat)
    (hstep : ∀ d i v, step d (i, v) = d.set! i v) (L : List (Nat × Nat)) (d : Array Nat) :
    (L.foldl step d).size = d.size := by
  induction L generalizing d with
  | nil => rfl
  | cons p rest ih => obtain ⟨i, v⟩ := p; rw [List.foldl_cons, ih, hstep]; simp

theorem foldl_push_filter (N : IndexSet) (P : Nat → Bool) (G : Nat → Nat × Nat)
    (body : Array (Nat × Nat) → Nat → Array (Nat × Nat))
    (hbody : ∀ c n, body c n = if P n then c else c.push (G n)) :
    (N.foldl body #[]).toList = (N.toList.filter fun n => !P n).map G := by
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  suffices ∀ (l : List Nat) (c : Array (Nat × Nat)),
      (l.foldl body c).toList = c.toList ++ (l.filter fun n => !P n).map G by
    simpa using this N.toList #[]
  intro l
  induction l with
  | nil => intro c; simp
  | cons n rest ih =>
      intro c
      rw [List.foldl_cons, ih, hbody]
      by_cases hp : P n = true
      · simp [hp]
      · simp [hp]

theorem combineNodes_active (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) :
    (combineNodes context function left right s).active = s.active.erase right := by
  unfold combineNodes
  dsimp only
  obtain ⟨wm, am, hE, _⟩ := enableMoves_spec ((s.graph.adjacency[right]?.getD ∅).insert left)
    { s with
      graph := combineGraph left right s.graph
      parents := s.parents.set! right left
      active := s.active.erase right
      activeCache := IndexSetCache.erase s.active s.activeCache right
      nodeMoves := s.nodeMoves.set! left
        (setUnion (s.nodeMoves[left]?.getD ∅) (s.nodeMoves[right]?.getD ∅))
      coalesced := s.coalesced + 1 }
  rw [hE, (refreshNodes_keep _ _ _ _).2.1]
  rfl

/-- What a merge does to the degree cache. -/
theorem combineNodes_degrees (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) (x : Nat) :
    let g' := combineGraph left right s.graph
    let act' := s.active.erase right
    (combineNodes context function left right s).degrees[x]? =
      if x ∈ (setOfList [left, right]).toList ∧ x < s.degrees.size then
        some (uncachedDegree context function (combineNodes context function left right s) x)
      else if x ∈ ((adj s.graph right).toList.filter fun n => !(n == left || n == right)) ∧
          x < s.degrees.size then
        some ((degree context function s x -
            (if Counts context function s.graph s.active (nodeClass function s.graph x) right then 1 else 0) -
            (if (adj s.graph x).contains left &&
              Counts context function s.graph s.active (nodeClass function s.graph x) left then 1 else 0)) +
          (if Counts context function g' act' (nodeClass function g' x) left then 1 else 0))
      else s.degrees[x]? := by
  intro g' act'
  have hU : ∀ y, uncachedDegree context function (combineNodes context function left right s) y =
      (adj g' y).toList.countP (Counts context function g' act' (nodeClass function g' y)) := by
    intro y
    rw [uncached_eq, (combineNodes_fields context function left right s).1,
      combineNodes_active]
  rw [hU]
  unfold combineNodes
  dsimp only
  obtain ⟨wm, am, hE, _⟩ := enableMoves_spec ((s.graph.adjacency[right]?.getD ∅).insert left)
    { s with
      graph := combineGraph left right s.graph
      parents := s.parents.set! right left
      active := s.active.erase right
      activeCache := IndexSetCache.erase s.active s.activeCache right
      nodeMoves := s.nodeMoves.set! left
        (setUnion (s.nodeMoves[left]?.getD ∅) (s.nodeMoves[right]?.getD ∅))
      coalesced := s.coalesced + 1 }
  rw [hE]
  rw [(refreshNodes_keep _ _ _ _).2.2]
  unfold refreshDegrees
  dsimp only
  simp only [uncached_eq, countsNeighbor_eq]
  rw [fold_set_gen _ (fun _ _ _ => rfl), ← Array.foldl_toList, fold_set_size _ (fun _ _ _ => rfl),
    Array.toList_map, foldl_push_filter _ (fun n => n == left || n == right)
      (fun n => (n, (degree context function s n -
          (if Counts context function s.graph s.active (nodeClass function s.graph n) right then 1 else 0)) -
          (if (adj s.graph n).contains left &&
            Counts context function s.graph s.active (nodeClass function s.graph n) left then 1 else 0)))
      _ (fun _ _ => rfl), List.map_map]
  simp only [Function.comp_def]
  rw [fold_set_gen _ (fun _ _ _ => rfl)]


theorem counts_graph (function : XFunction) {g g' : Interference} (active : IndexSet) (c z : Nat)
    (h : nodeClass function g' z = nodeClass function g z) :
    Counts context function g' active c z = Counts context function g active c z := by
  unfold Counts; rw [h]

theorem adj_out (g : Interference) (y : Nat) (hy : ¬ y < g.adjacency.size) : adj g y = ∅ := by
  unfold adj; rw [Array.getElem?_eq_none (Nat.le_of_not_lt hy)]; rfl

theorem degInv_combineNodes (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s) (left right : Nat)
    (hlr : left ≠ right) (hpre : precolored function right = false)
    (hrl : (adj s.graph left).contains right = false)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    (hci : ClassInv function g0 (combineNodes context function left right s)) :
    DegInv context function g0 (combineNodes context function left right s) := by
  have hg := (combineNodes_fields context function left right s).1
  have ha := combineNodes_active context function left right s
  obtain ⟨hsize, hform⟩ := combineGraph_adj left right s.graph hlr (h.irr right) hrl
  have hnc : ∀ z, nodeClass function (combineGraph left right s.graph) z =
      nodeClass function s.graph z := fun z => nodeClass_combineGraph function left right z _ hcls hpre
  have hC : ∀ c z, Counts context function (combineGraph left right s.graph) (s.active.erase right) c z =
      (Counts context function s.graph s.active c z && z != right) := fun c z => by
    rw [counts_graph _ _ _ _ (hnc z), counts_erase _ _ _ _ _ _ hpre]
  have hsub : ∀ x, (combineNodes context function left right s).active.contains x = true →
      s.active.contains x = true ∧ x ≠ right := by
    intro x hx; rw [ha, contains_del] at hx; simp only [Bool.and_eq_true, bne_iff_ne] at hx
    exact ⟨hx.2, hx.1⟩
  -- a counted `right` is active, hence a symmetric neighbour
  have hR : ∀ x, s.active.contains x = true → ∀ c,
      Counts context function s.graph s.active c right = true →
      (adj s.graph right).contains x = true → (adj s.graph x).contains right = true := by
    intro x hx c hc hxr
    rw [counts_active _ _ _ _ _ hpre] at hc
    simp only [Bool.and_eq_true] at hc
    exact h.sym right x hc.1 hx hxr
  refine ⟨hci, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [hg, hsize]; exact h.lt x (hsub x hx).1
  · intro x hx; exact h.unfixed x (hsub x hx).1
  · intro x
    rw [hg]
    by_cases hx : x < s.graph.adjacency.size
    · rw [hform x x hx]
      have := h.irr x
      split
      · next e => subst e; simp [this]
      · next e => split <;> simp [this, e]
    · rw [adj_out _ _ (by rw [hsize]; exact hx)]; rfl
  · intro a b ha' hb' hab
    obtain ⟨haa, har⟩ := hsub a ha'
    obtain ⟨hba, hbr⟩ := hsub b hb'
    rw [hg] at hab ⊢
    rw [hform a b (h.lt a haa)] at hab
    rw [hform b a (h.lt b hba)]
    have s1 := h.sym a b haa hba
    have s2 := h.sym b a hba haa
    have i1 := h.irr a
    have i2 := h.irr b
    have il := h.irr left
    by_cases hal : a = left
    · subst hal
      by_cases hbl : b = a
      · subst hbl; simp_all
      · simp only [hbl, ↓reduceIte, if_pos rfl] at hab ⊢
        by_cases hbN : (adj s.graph right).contains b = true
        · simp [hbN]
        · simp only [hbN, Bool.false_and, Bool.or_false] at hab
          simp [hbN, s1 hab]
    · simp only [hal, ↓reduceIte] at hab
      by_cases hbl : b = left
      · subst hbl
        simp only [↓reduceIte]
        by_cases haN : (adj s.graph right).contains a = true
        · simp [haN, hal]
        · simp only [haN, Bool.false_eq_true, ↓reduceIte] at hab
          simp [s1 hab]
      · simp only [hbl, ↓reduceIte]
        by_cases haN : (adj s.graph right).contains a = true
        · simp only [haN, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
            beq_iff_eq] at hab
          rcases hab with ⟨hab, _⟩ | e
          · have := s1 hab
            by_cases hbN : (adj s.graph right).contains b = true <;> simp [hbN, this, har]
          · exact absurd e hbl
        · simp only [haN, Bool.false_eq_true, ↓reduceIte] at hab
          have := s1 hab
          by_cases hbN : (adj s.graph right).contains b = true <;> simp [hbN, this, har]
  · intro x hx
    obtain ⟨hxa, hxr⟩ := hsub x hx
    have hxlt := h.lt x hxa
    have hex := h.exact x hxa
    have hU : uncachedDegree context function (combineNodes context function left right s) x =
        (adj (combineGraph left right s.graph) x).toList.countP
          (fun z => Counts context function s.graph s.active (nodeClass function s.graph x) z && z != right) := by
      rw [uncached_eq, hg, ha, hnc]
      exact List.countP_congr fun z _ => by rw [hC]
    have hd := combineNodes_degrees context function left right s x
    simp only at hd
    by_cases c1 : x ∈ (setOfList [left, right]).toList ∧ x < s.degrees.size
    · rw [if_pos c1] at hd; unfold degree; rw [hd]
    · rw [if_neg c1] at hd
      by_cases c2 : x ∈ ((adj s.graph right).toList.filter fun n => !(n == left || n == right)) ∧
          x < s.degrees.size
      · rw [if_pos c2] at hd
        unfold degree; rw [hd]; simp only
        have hxN : (adj s.graph right).contains x = true := by
          have := (List.mem_filter.mp c2.1).1; exact (mem_toList_contains _ _).mp this
        have hxl : x ≠ left := by
          have := (List.mem_filter.mp c2.1).2; intro e; subst e; simp at this
        rw [hU]
        -- count the new neighbourhood of `x`: the old one, minus `right` and `left`, plus `left`
        let C := Counts context function s.graph s.active (nodeClass function s.graph x)
        have hA1 := countP_remove C (adj s.graph x) ((adj s.graph x).erase right) right
          (fun z => by rw [contains_del]; cases (adj s.graph x).contains z <;> simp)
        have hA2 := countP_remove C ((adj s.graph x).erase right)
          (((adj s.graph x).erase right).erase left) left
          (fun z => by rw [contains_del]; cases ((adj s.graph x).erase right).contains z <;> simp)
        have hB := countP_remove (fun z => C z && z != right) (adj (combineGraph left right s.graph) x)
          ((adj (combineGraph left right s.graph) x).erase left) left
          (fun z => by rw [contains_del]; cases (adj (combineGraph left right s.graph) x).contains z <;> simp)
        have hBC : ((adj (combineGraph left right s.graph) x).erase left).toList.countP
            (fun z => C z && z != right) =
            (((adj s.graph x).erase right).erase left).toList.countP C := by
          refine countP_congr_sets _ _ _ _ (fun z => ?_) (fun z hz => ?_)
          · rw [contains_del, contains_del, contains_del, hform x z hxlt, if_neg hxl, if_pos hxN]
            by_cases e1 : z = left
            · subst e1; simp
            · by_cases e2 : z = right
              · subst e2; simp [e1]
              · grind
          · rw [contains_del, contains_del] at hz
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
            simp [hz.2.1]
        have hBl : (adj (combineGraph left right s.graph) x).contains left = true := by
          rw [hform x left hxlt, if_neg hxl, if_pos hxN]; simp
        have hA1l : ((adj s.graph x).erase right).contains left = (adj s.graph x).contains left := by
          rw [contains_del]; simp [hlr]
        have hRr : ((adj s.graph x).contains right && C right) = C right := by
          cases hcr : C right
          · simp
          · simp [hR x hxa _ hcr hxN]
        have hex' : degree context function s x = (adj s.graph x).toList.countP C := by
          rw [h.exact x hxa, uncached_eq]
        rw [hBl, Bool.true_and, hBC] at hB
        rw [hA1l] at hA2
        rw [hRr] at hA1
        rw [hnc, hC, hB, hex', hA1, hA2]
        have hl' : (left != right) = true := by simpa using hlr
        rw [hl', Bool.and_true]
        generalize ((((adj s.graph x).erase right).erase left)).toList.countP C = n
        simp only [C]
        rcases Bool.eq_false_or_eq_true (Counts context function s.graph s.active
            (nodeClass function s.graph x) right) with e1 | e1 <;>
        rcases Bool.eq_false_or_eq_true (Counts context function s.graph s.active
            (nodeClass function s.graph x) left) with e2 | e2 <;>
        rcases Bool.eq_false_or_eq_true ((adj s.graph x).contains left) with e3 | e3 <;>
        simp [e1, e2, e3]
      · rw [if_neg c2] at hd
        unfold degree
        rw [hd]
        cases hdx : s.degrees[x]? with
        | none => rfl
        | some v =>
          simp only
          have hxs : x < s.degrees.size := (Array.getElem?_eq_some_iff.mp hdx).1
          have hxlr : x ≠ left ∧ x ≠ right := by
            refine ⟨fun e => c1 ⟨?_, hxs⟩, hxr⟩
            rw [mem_toList_contains, e]; simp [setOfList]
          have hxN : (adj s.graph right).contains x = false := by
            cases e : (adj s.graph right).contains x
            · rfl
            · refine absurd ⟨?_, hxs⟩ c2
              refine List.mem_filter.mpr ⟨(mem_toList_contains _ _).mpr e, ?_⟩
              simp [hxlr.1, hxlr.2]
          unfold degree at hex
          rw [hdx] at hex
          simp only at hex
          rw [hex, hU, uncached_eq]
          refine countP_congr_sets _ _ _ _ (fun z => ?_) (fun z hz => ?_)
          · rw [hform x z hxlt, if_neg hxlr.1, hxN]; rfl
          · have hz' : (adj s.graph x).contains z = true := by
              rw [hform x z hxlt, if_neg hxlr.1, hxN] at hz; exact hz
            by_cases e : z = right
            · rw [e] at hz' ⊢
              cases hcr : Counts context function s.graph s.active (nodeClass function s.graph x) right
              · simp
              · exfalso
                rw [counts_active _ _ _ _ _ hpre] at hcr
                simp only [Bool.and_eq_true] at hcr
                have := h.sym x right hxa hcr.1 hz'
                rw [hxN] at this; cases this
            · simp [e]


/-- `coalesceMove_cases`, also tracking the active set and degrees, and the merge guard. -/
theorem coalesceMove_cases_keep (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) :
    Keep s (coalesceMove context function move s) ∨
      ∃ a b left right, s.moves[move]? = some (a, b) ∧
        ((left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a) ∨
          (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b)) ∧
        left ≠ right ∧ precolored function right = false ∧
        (adj s.graph left).contains right = false ∧
        coalesceMove context function move s =
          combineNodes context function left right { s with workMoves := s.workMoves.erase move } := by
  have k0 : Keep s { s with workMoves := s.workMoves.erase move } := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  unfold coalesceMove
  dsimp only
  cases hm : s.moves[move]? with
  | none =>
      left
      rw [show ((none : Option (Nat × Nat)).getD (0, 0)) = (0, 0) from rfl]
      generalize hp : (if precolored function (rangeRoot s.parents (0, 0).snd) = true then
        (rangeRoot s.parents (0, 0).snd, rangeRoot s.parents (0, 0).fst) else
        (rangeRoot s.parents (0, 0).fst, rangeRoot s.parents (0, 0).snd)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : l = r := by split at hp <;> cases hp <;> rfl
      subst hlr
      dsimp only
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact k0.trans (refreshNodes_keep _ _ _ _)
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [Option.getD_some]
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : (l = rangeRoot s.parents b ∧ r = rangeRoot s.parents a) ∨
          (l = rangeRoot s.parents a ∧ r = rangeRoot s.parents b) := by
        split at hp
        · cases hp; exact .inl ⟨rfl, rfl⟩
        · cases hp; exact .inr ⟨rfl, rfl⟩
      dsimp only
      split
      · exact .inl (k0.trans (refreshNodes_keep _ _ _ _))
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact .inr ⟨a, b, l, r, rfl, hlr, hc.1.1, Bool.eq_false_iff.mpr hc.1.2,
            Bool.eq_false_iff.mpr hc.2, rfl⟩
        · exact .inl ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem degInv_coalesceMove (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s) (move : Nat) :
    DegInv context function g0 (coalesceMove context function move s) := by
  have hci := classInv_coalesceMove context h.cls move
  rcases coalesceMove_cases_keep context function move s with
    hk | ⟨a, b, left, right, hm, hlr, hne, hpre, hrl, he⟩
  · exact h.keep hk
  · rw [he] at hci ⊢
    have h1 : DegInv context function g0 { s with workMoves := s.workMoves.erase move } :=
      h.keep ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have hroot : ∀ y, nodeClass function g0 (rangeRoot s.parents y) = nodeClass function g0 y :=
      fun y => rangeRoot_closed (fun z => nodeClass function g0 z = nodeClass function g0 y)
        s.parents (fun z hz => (h.cls.link z).trans hz) y rfl
    have hab := h.cls.moves move a b hm
    have hcls : nodeClass function s.graph left = nodeClass function s.graph right := by
      rw [h.cls.cls, h.cls.cls]
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hroot, hroot]; exact hab.symm
      · rw [hroot, hroot]; exact hab
    exact degInv_combineNodes context h1 left right hne hpre hrl hcls hci


theorem degInv_colorWorklists (context : AllocationContext) (function : XFunction)
    (g0 : Interference) (s : ColoringState) (hinv : WorkInv s) (h : DegInv context function g0 s) :
    DegInv context function g0 (colorWorklists context function s hinv) :=
  colorWorklists_preserves_active context function (DegInv context function g0)
    (fun index _ ha h => degInv_removeNode context h index ha)
    (fun move _ h => degInv_coalesceMove context h move)
    (fun _ _ h => h.keep (freezeMoves_keep _ _ _ _)) s hinv h


/-! ### The initial state -/

/-- What the degree invariant needs of the interference graph: symmetric, irreflexive adjacency
and present nodes inside the adjacency array. -/
structure GraphOK (g : Interference) : Prop where
  sym : ∀ a b, (adj g a).contains b = true → (adj g b).contains a = true
  irr : ∀ a, (adj g a).contains a = false
  present : ∀ a, g.present.contains a = true → a < g.adjacency.size

theorem initialMoves_degrees (context : AllocationContext) (function : XFunction)
    (graph : Interference) :
    let s := initialMoves context function graph
    s.graph = graph ∧
      s.active = graph.present.foldl (fun (result : IndexSet) index =>
        if precolored function index then result else result.insert index) ({} : IndexSet) ∧
      ∀ x, s.degrees[x]? =
        if x < function.variables.size then some (uncachedDegree context function s x) else none := by
  intro s
  let A := graph.present.foldl (fun (result : IndexSet) index =>
    if precolored function index then result else result.insert index) ({} : IndexSet)
  have key : ∀ X : ColoringState, X.graph = graph ∧ X.active = A →
      let R := { X with degrees :=
        (List.range function.variables.size).toArray.map (uncachedDegree context function X) }
      R.graph = graph ∧ R.active = A ∧ ∀ x, R.degrees[x]? =
        if x < function.variables.size then some (uncachedDegree context function R x) else none := by
    intro X hX R
    refine ⟨hX.1, hX.2, fun x => ?_⟩
    simp only [R, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range]
    by_cases hx : x < function.variables.size
    · simp only [hx, ↓reduceIte, decide_true, Option.map_some, Option.some.injEq,
        List.getElem?_range]
      exact (uncached_congr function rfl rfl x).symm
    · simp [hx]
  unfold s initialMoves
  simp only [Id.run_bind]
  refine key _ ?_
  refine forIn_id_inv (fun X : ColoringState => X.graph = graph ∧ X.active = A) _ _ ?_ _ ⟨rfl, rfl⟩
  intro left _ st hs
  refine ⟨_, rfl, ?_⟩
  refine forIn_id_inv (fun X : ColoringState => X.graph = graph ∧ X.active = A) _ _ ?_ _ hs
  intro right _ st hs
  repeat' split
  all_goals exact ⟨_, rfl, hs⟩

theorem degInv_initial (context : AllocationContext) (function : XFunction) (graph : Interference)
    (hg : GraphOK graph) :
    DegInv context function graph (initialColoring context function graph) := by
  obtain ⟨hgr, hact, hdeg⟩ := initialMoves_degrees context function graph
  obtain ⟨h1, h2, _, h4⟩ := initialMoves_spec context function graph
  have hA : ∀ x, (initialMoves context function graph).active.contains x = true →
      graph.present.contains x = true ∧ precolored function x = false := by
    intro x hx
    have e : (graph.present.foldl (fun (result : IndexSet) index =>
        if precolored function index then result else result.insert index) ({} : IndexSet)) =
        graph.present.foldl (fun (result : IndexSet) index =>
          if !precolored function index then result.insert index else result) ({} : IndexSet) := by
      congr 1; funext r i; cases precolored function i <;> rfl
    rw [hact, e, contains_filterSet] at hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · simp at hx
    · exact hx
  have h0 : DegInv context function graph (initialMoves context function graph) := by
    refine ⟨⟨fun x => by rw [h1], fun x => by rw [h2, step_range],
      fun m a b hm => (h4 m a b hm).2.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hgr]; exact hg.present x (hA x hx).1
    · intro x hx; exact (hA x hx).2
    · intro x; rw [hgr]; exact hg.irr x
    · intro a b _ _ hab; rw [hgr] at hab ⊢; exact hg.sym a b hab
    · intro x _
      unfold degree
      rw [hdeg x]
      by_cases hx : x < function.variables.size
      · rw [if_pos hx]
      · rw [if_neg hx]
  refine h0.keep ?_
  unfold initialColoring
  exact (show Keep _ _ from ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩).trans (refreshNodes_keep _ _ _ _)


/-! ### `buildInterference` builds a well-formed graph

`GOK n g`: an `n`-node adjacency array whose entries are all below `n`, symmetric and
irreflexive, with every present node below `n`. Each graph builder keeps it when every index
it touches is below `n`. -/

structure GOK (n : Nat) (g : Interference) : Prop where
  size : g.adjacency.size = n
  bnd : ∀ a b, (adj g a).contains b = true → b < n
  sym : ∀ a b, (adj g a).contains b = true → (adj g b).contains a = true
  irr : ∀ a, (adj g a).contains a = false
  present : ∀ a, g.present.contains a = true → a < n
  psize : g.preferences.size = n
  csize : g.costs.size = n
  ppres : ∀ (l r : Nat), (g.preferences[l]?.getD {}).contains r = true → g.present.contains r = true
  apres : ∀ a b, (adj g a).contains b = true → g.present.contains b = true

theorem GOK.graphOK {n : Nat} {g : Interference} (h : GOK n g) : GraphOK g :=
  ⟨h.sym, h.irr, fun a ha => h.size ▸ h.present a ha⟩

theorem GOK.touch {n i : Nat} {g : Interference} (h : GOK n g) (hi : i < n) :
    GOK n (graphTouch i g) := by
  refine ⟨h.size, h.bnd, h.sym, h.irr, fun a ha => ?_, h.psize, h.csize, fun l r hr => ?_,
    fun a b hab => ?_⟩
  · unfold graphTouch at ha; rw [contains_ins] at ha
    by_cases e : a = i
    · rw [e]; exact hi
    · simp [e] at ha; exact h.present a ha
  · unfold graphTouch; rw [contains_ins, h.ppres l r hr]; simp
  · unfold graphTouch; rw [contains_ins, h.apres a b hab]; simp

theorem GOK.adjacency {n : Nat} {g g' : Interference} (h : GOK n g) (ha : g'.adjacency = g.adjacency)
    (hp : ∀ a, g'.present.contains a = true → g.present.contains a = true ∨ a < n)
    (hmono : ∀ a, g.present.contains a = true → g'.present.contains a = true)
    (hpp : g'.preferences = g.preferences) (hcs : g'.costs.size = g.costs.size) : GOK n g' := by
  have e : ∀ y, adj g' y = adj g y := fun y => by unfold adj; rw [ha]
  refine ⟨ha ▸ h.size, fun a b => by rw [e]; exact h.bnd a b, fun a b => by rw [e, e]; exact h.sym a b,
    fun a => by rw [e]; exact h.irr a, fun a hx => ?_, by rw [hpp]; exact h.psize,
    by rw [hcs]; exact h.csize, fun l r hr => hmono r (h.ppres l r (by rw [← hpp]; exact hr)),
    fun a b hab => hmono b (h.apres a b (by rw [← e]; exact hab))⟩
  rcases hp a hx with hx | hx
  · exact h.present a hx
  · exact hx

theorem GOK.edgeCore {n a b : Nat} {g : Interference} (h : GOK n g) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (g' : Interference)
    (hadj : ∀ y, adj g' y =
      if y = a ∧ a < g.adjacency.size then (adj g a).insert b
      else if y = b ∧ b < g.adjacency.size then (adj g b).insert a else adj g y)
    (hsz : g'.adjacency.size = g.adjacency.size)
    (hp : ∀ x, g'.present.contains x = true → g.present.contains x = true ∨ x < n)
    (hmono : ∀ x, g.present.contains x = true → g'.present.contains x = true)
    (hpa : g'.present.contains a = true) (hpb : g'.present.contains b = true)
    (hpp : g'.preferences = g.preferences) (hcs : g'.costs.size = g.costs.size) : GOK n g' := by
  have hs := h.size
  have ha' : a < g.adjacency.size := hs ▸ ha
  have hb' : b < g.adjacency.size := hs ▸ hb
  have hm : ∀ y z, (adj g' y).contains z =
      if y = a then (z == b || (adj g a).contains z)
      else if y = b then (z == a || (adj g b).contains z) else (adj g y).contains z := by
    intro y z
    rw [hadj y]
    by_cases e1 : y = a
    · subst e1; rw [if_pos ⟨rfl, ha'⟩, if_pos rfl, contains_ins]
    · by_cases e2 : y = b
      · subst e2
        rw [if_neg (fun h => e1 h.1), if_pos ⟨rfl, hb'⟩, if_neg e1, if_pos rfl, contains_ins]
      · rw [if_neg (fun h => e1 h.1), if_neg (fun h => e2 h.1), if_neg e1, if_neg e2]
  refine ⟨hsz.trans hs, fun x y hxy => ?_, fun x y hxy => ?_, fun x => ?_, fun x hx => ?_,
    by rw [hpp]; exact h.psize, by rw [hcs]; exact h.csize,
    fun l r hr => hmono r (h.ppres l r (by rw [← hpp]; exact hr)), fun x y hxy => ?_⟩
  · rw [hm] at hxy
    have := h.bnd x y
    have := h.bnd
    split at hxy
    · cases e : (y == b) <;> simp_all
    · split at hxy
      · cases e : (y == a) <;> simp_all
      · exact h.bnd x y hxy
  · rw [hm] at hxy ⊢
    have s1 := h.sym x y
    have s2 := h.sym y x
    by_cases e1 : x = a <;> by_cases e2 : x = b <;> by_cases e3 : y = a <;> by_cases e4 : y = b <;>
      simp_all
  · rw [hm]
    have := h.irr x
    by_cases e1 : x = a
    · subst e1; simp [hab, this]
    · by_cases e2 : x = b
      · subst e2; simp [e1, Ne.symm hab, this]
      · simp [e1, e2, this]
  · rcases hp x hx with hx | hx
    · exact h.present x hx
    · exact hx
  · rw [hm] at hxy
    by_cases e1 : x = a
    · rw [if_pos e1] at hxy
      by_cases e3 : y = b
      · rw [e3]; exact hpb
      · have e4 : (y == b) = false := by simpa using e3
        rw [e4, Bool.false_or] at hxy; exact hmono y (h.apres a y hxy)
    · rw [if_neg e1] at hxy
      by_cases e2 : x = b
      · rw [if_pos e2] at hxy
        by_cases e3 : y = a
        · rw [e3]; exact hpa
        · have e4 : (y == a) = false := by simpa using e3
          rw [e4, Bool.false_or] at hxy; exact hmono y (h.apres b y hxy)
      · rw [if_neg e2] at hxy; exact hmono y (h.apres x y hxy)


theorem graphEdgeFromTouched_adjacency (l r : Nat) (g : Interference) :
    (graphEdgeFromTouched l r g).adjacency = (graphEdge l r g).adjacency := by
  unfold graphEdgeFromTouched graphEdge graphTouch
  split <;> rfl

theorem graphEdge_present (l r : Nat) (g : Interference) (x : Nat)
    (hx : (graphEdge l r g).present.contains x = true) :
    g.present.contains x = true ∨ x = l ∨ x = r := by
  unfold graphEdge graphTouch at hx
  have : ((g.present.insert l).insert r).contains x = true := by
    split at hx
    · exact hx
    · dsimp only at hx; exact hx
  rw [contains_ins, contains_ins] at this
  by_cases e1 : x = l
  · exact .inr (.inl e1)
  · by_cases e2 : x = r
    · exact .inr (.inr e2)
    · simp [e1, e2] at this; exact .inl this

theorem graphEdgeFromTouched_present (l r : Nat) (g : Interference) (x : Nat)
    (hx : (graphEdgeFromTouched l r g).present.contains x = true) :
    g.present.contains x = true ∨ x = r := by
  unfold graphEdgeFromTouched graphTouch at hx
  have : (g.present.insert r).contains x = true := by
    split at hx
    · exact hx
    · dsimp only at hx; exact hx
  rw [contains_ins] at this
  by_cases e2 : x = r
  · exact .inr e2
  · simp [e2] at this; exact .inl this

theorem graphEdge_mono (l r : Nat) (g : Interference) (x : Nat) :
    (graphEdge l r g).present.contains x = ((x == r) || (x == l) || g.present.contains x) := by
  unfold graphEdge graphTouch
  split
  · simp only [contains_ins, Bool.or_assoc]
  · dsimp only; simp only [contains_ins, Bool.or_assoc]

theorem graphEdgeFromTouched_mono (l r : Nat) (g : Interference) (x : Nat) :
    (graphEdgeFromTouched l r g).present.contains x = ((x == r) || g.present.contains x) := by
  unfold graphEdgeFromTouched graphTouch
  split
  · simp only [contains_ins]
  · dsimp only; simp only [contains_ins]

theorem graphEdge_prefs (l r : Nat) (g : Interference) :
    (graphEdge l r g).preferences = g.preferences ∧ (graphEdge l r g).costs = g.costs := by
  unfold graphEdge graphTouch; split <;> exact ⟨rfl, rfl⟩

theorem graphEdgeFromTouched_prefs (l r : Nat) (g : Interference) :
    (graphEdgeFromTouched l r g).preferences = g.preferences ∧
      (graphEdgeFromTouched l r g).costs = g.costs := by
  unfold graphEdgeFromTouched graphTouch; split <;> exact ⟨rfl, rfl⟩

theorem GOK.edge {n a b : Nat} {g : Interference} (h : GOK n g) (ha : a < n) (hb : b < n) :
    GOK n (graphEdge a b g) := by
  have hp : ∀ x, (graphEdge a b g).present.contains x = true → g.present.contains x = true ∨ x < n :=
    fun x hx => by
      rcases graphEdge_present a b g x hx with h | h | h
      · exact .inl h
      · exact .inr (h ▸ ha)
      · exact .inr (h ▸ hb)
  have hmono : ∀ x, g.present.contains x = true → (graphEdge a b g).present.contains x = true :=
    fun x hx => by rw [graphEdge_mono]; simp [hx]
  obtain ⟨hpp, hcs⟩ := graphEdge_prefs a b g
  by_cases hab : a = b
  · subst hab
    refine h.adjacency ?_ hp hmono hpp (by rw [hcs])
    unfold graphEdge graphTouch; simp
  · exact h.edgeCore ha hb hab _ (graphEdge_adj a b g hab) (graphEdge_size a b g) hp hmono
      (by rw [graphEdge_mono]; simp) (by rw [graphEdge_mono]; simp) hpp (by rw [hcs])

theorem GOK.edgeT {n a b : Nat} {g : Interference} (h : GOK n g) (ha : a < n) (hb : b < n)
    (hat : g.present.contains a = true) : GOK n (graphEdgeFromTouched a b g) := by
  have hp : ∀ x, (graphEdgeFromTouched a b g).present.contains x = true →
      g.present.contains x = true ∨ x < n := fun x hx => by
    rcases graphEdgeFromTouched_present a b g x hx with h' | h'
    · exact .inl h'
    · exact .inr (h' ▸ hb)
  have hmono : ∀ x, g.present.contains x = true →
      (graphEdgeFromTouched a b g).present.contains x = true :=
    fun x hx => by rw [graphEdgeFromTouched_mono]; simp [hx]
  obtain ⟨hpp, hcs⟩ := graphEdgeFromTouched_prefs a b g
  by_cases hab : a = b
  · subst hab
    refine h.adjacency ?_ hp hmono hpp (by rw [hcs])
    unfold graphEdgeFromTouched graphTouch; simp
  · have hadj : ∀ y, adj (graphEdgeFromTouched a b g) y = adj (graphEdge a b g) y := fun y => by
      unfold adj; rw [graphEdgeFromTouched_adjacency]
    refine h.edgeCore ha hb hab _ (fun y => by rw [hadj]; exact graphEdge_adj a b g hab y)
      (by rw [graphEdgeFromTouched_adjacency]; exact graphEdge_size a b g) hp hmono (hmono a hat)
      (by rw [graphEdgeFromTouched_mono]; simp) hpp (by rw [hcs])


/-- Every element of `S` is below `n`. -/
def Below (n : Nat) (S : IndexSet) : Prop := ∀ x, S.contains x = true → x < n

theorem below_erase {n : Nat} {S : IndexSet} (h : Below n S) (a : Nat) : Below n (S.erase a) :=
  fun x hx => h x (contains_erase _ _ _ hx)

theorem below_setRemove {n : Nat} {S : IndexSet} (h : Below n S) (l : List Nat) :
    Below n (setRemove l S) := fun x hx => h x (contains_setRemove _ _ _ hx)

theorem below_addUses {n : Nat} {S : IndexSet} (h : Below n S) (l : List Nat)
    (hl : ∀ x ∈ l, x < n) : Below n (addUses l S) := fun x hx => by
  rcases contains_addUses _ _ _ hx with hx | hx
  · exact hl x hx
  · exact h x hx

theorem below_setOfList {n : Nat} (l : List Nat) (hl : ∀ x ∈ l, x < n) : Below n (setOfList l) :=
  fun x hx => hl x (contains_setOfList _ _ hx)

theorem below_insert {n : Nat} {S : IndexSet} (h : Below n S) (a : Nat) (ha : a < n) :
    Below n (S.insert a) := fun x hx => by
  rw [contains_ins] at hx
  by_cases e : x = a
  · exact e ▸ ha
  · simp [e] at hx; exact h x hx

theorem foldl_inv {α β : Type} (P : β → Prop) (F : β → α → β) (l : List α)
    (h : ∀ x ∈ l, ∀ g, P g → P (F g x)) : ∀ g, P g → P (l.foldl F g) := by
  induction l with
  | nil => intro g hg; exact hg
  | cons x rest ih =>
      intro g hg
      exact ih (fun y hy => h y (by simp [hy])) _ (h x (by simp) g hg)

theorem GOK.live {n i : Nat} {live : IndexSet} {g : Interference} (h : GOK n g) (hi : i < n)
    (hl : Below n live) : GOK n (graphLive i live g) := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  refine (foldl_inv (fun g => GOK n g ∧ g.present.contains i = true) _ _
    (fun x hx g hg => ⟨hg.1.edgeT hi (hl x ((mem_toList_contains _ _).mp hx)) hg.2, ?_⟩) _
    ⟨h.touch hi, by unfold graphTouch; rw [contains_ins]; simp⟩).1
  rw [graphEdgeFromTouched_mono, hg.2]; simp

theorem GOK.destroyed {n : Nat} {live : IndexSet} {g : Interference} (h : GOK n g)
    (hm : ∀ m : mreg, machineIndex m < n) (rs : List mreg) (hl : Below n live) :
    GOK n (graphDestroyed rs live g) := by
  unfold graphDestroyed
  exact foldl_inv (GOK n) _ _ (fun m _ g hg => hg.live (hm m) hl) _ h

theorem GOK.pairwise {n : Nat} {g : Interference} (h : GOK n g) (l : List Nat)
    (hl : ∀ x ∈ l, x < n) : GOK n (graphPairwise l g) := by
  unfold graphPairwise
  exact foldl_inv (GOK n) _ _ (fun x hx g hg => hg.live (hl x hx) (below_setOfList l hl)) _ h

theorem GOK.pref {n a b : Nat} {g : Interference} (h : GOK n g) (ha : a < n) (hb : b < n) :
    GOK n (graphPreference a b g) := by
  have hpres : ∀ x, (graphPreference a b g).present.contains x =
      ((x == b) || (x == a) || g.present.contains x) := by
    intro x
    unfold graphPreference graphTouch
    split
    · simp only [contains_ins, Bool.or_assoc]
    · dsimp only; simp only [contains_ins, Bool.or_assoc]
  have hprefs : ∀ (l r : Nat), ((graphPreference a b g).preferences[l]?.getD {}).contains r = true →
      (g.preferences[l]?.getD {}).contains r = true ∨ r = a ∨ r = b := by
    intro l r hr
    unfold graphPreference graphTouch at hr
    split at hr
    · exact .inl hr
    · dsimp only at hr
      rw [getD_modify, getD_modify] at hr
      simp only [Array.size_modify] at hr
      split at hr
      · rw [contains_ins] at hr
        split at hr
        · rw [contains_ins] at hr
          simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | rfl | hr
          · first | exact .inr (.inr rfl) | exact .inr (.inl rfl)
          · first | exact .inr (.inl rfl) | exact .inr (.inr rfl)
          · exact .inl hr
        · simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | hr
          · first | exact .inr (.inl rfl) | exact .inr (.inr rfl)
          · exact .inl hr
      · split at hr
        · rw [contains_ins] at hr
          simp only [Bool.or_eq_true, beq_iff_eq] at hr
          rcases hr with rfl | hr
          · first | exact .inr (.inr rfl) | exact .inr (.inl rfl)
          · exact .inl hr
        · exact .inl hr
  have hpsize : (graphPreference a b g).preferences.size = g.preferences.size := by
    unfold graphPreference graphTouch; split
    · rfl
    · simp
  have hcs : (graphPreference a b g).costs = g.costs := by
    unfold graphPreference graphTouch; split <;> rfl
  have e : ∀ y, adj (graphPreference a b g) y = adj g y := fun y => by
    unfold adj; rw [graphPreference_adjacency]
  refine ⟨by rw [graphPreference_adjacency]; exact h.size, fun x y => by rw [e]; exact h.bnd x y,
    fun x y => by rw [e, e]; exact h.sym x y, fun x => by rw [e]; exact h.irr x, fun x hx => ?_,
    by rw [hpsize]; exact h.psize, by rw [hcs]; exact h.csize, fun l r hr => ?_,
    fun x y hxy => ?_⟩
  · rw [hpres] at hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with (rfl | rfl) | hx
    · exact hb
    · exact ha
    · exact h.present x hx
  · rw [hpres]
    rcases hprefs l r hr with hr | rfl | rfl
    · simp [h.ppres l r hr]
    · simp
    · simp
  · rw [e] at hxy; rw [hpres, h.apres x y hxy]; simp

theorem GOK.charged {n : Nat} {g : Interference} (h : GOK n g) (l : List Nat) (hl : ∀ x ∈ l, x < n)
    (amount accesses : Nat) (unspillable stackOnly : Bool) :
    GOK n (charge l amount accesses unspillable stackOnly g) := by
  unfold CompCert4Lean.Allocator.Complete.charge
  refine foldl_inv (GOK n) _ _ (fun x hx g hg => ?_) _ h
  refine hg.adjacency rfl (fun y hy => ?_) (fun y hy => by simp only; rw [contains_ins, hy]; simp)
    rfl (by simp)
  simp only at hy
  rw [contains_ins] at hy
  by_cases e : y = x
  · exact .inr (e ▸ hl x hx)
  · simp [e] at hy; exact .inl hy

/-- Every variable index an instruction mentions. -/
def insIndices : XInstruction → List Nat
  | .move s d | .reload s d | .spill s d => [s, d]
  | .parmove sources destinations integerTemp floatTemp =>
      integerTemp :: floatTemp :: (sources ++ destinations)
  | .op _ arguments result | .load _ _ arguments result | .store _ _ arguments result =>
      result :: arguments
  | .call _ target arguments results => targetUses target ++ arguments ++ results
  | .tailcall _ target arguments => targetUses target ++ arguments
  | .builtin _ arguments result => params_of_builtin_args arguments ++ params_of_builtin_res result
  | .branch _ => []
  | .cond _ arguments _ _ => arguments
  | .jumptable argument _ => [argument]
  | .ret arguments => arguments

theorem GOK.costs {n : Nat} {g : Interference} (h : GOK n g) (f : XFunction) (ins : XInstruction)
    (hi : ∀ x ∈ insIndices ins, x < n) : GOK n (instructionCosts f ins g) := by
  cases ins <;> simp only [instructionCosts, insIndices] at hi ⊢
  all_goals (repeat' split) <;>
    (repeat' first
      | apply GOK.charged
      | exact h
      | exact fun x hx => hi x (by
          (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢); grind))


theorem GOK.forIn {n : Nat} {α : Type} {g : Interference} (h : GOK n g) (l : List α)
    (F : α → Interference → Interference) (hF : ∀ x ∈ l, ∀ g, GOK n g → GOK n (F x g)) :
    GOK n (Id.run (forIn l g fun x s => pure (ForInStep.yield (F x s)))) :=
  forIn_id_inv (GOK n) l _ (fun x hx s hs => ⟨_, rfl, hF x hx s hs⟩) g h

theorem GOK.interference {n : Nat} {g : Interference} (h : GOK n g) (cfg : Config.CompilerConfig)
    (f : XFunction) (ins : XInstruction) (live : IndexSet) (hm : ∀ m : mreg, machineIndex m < n)
    (hi : ∀ x ∈ insIndices ins, x < n) (hl : Below n live) :
    GOK n (instructionInterference cfg f ins live g) := by
  have h0 := h.costs f ins hi
  unfold instructionInterference
  generalize instructionCosts f ins g = g0 at h0
  cases ins <;> simp only [insIndices] at hi <;> simp only [Id.run_bind, Id.run_pure]
  all_goals (repeat' split) <;> (try simp only [Id.run_pure])
  all_goals
    repeat' first
      | exact h0
      | exact hl
      | exact hm _
      | (refine hi _ ?_; (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil]); grind)
      | apply GOK.live
      | apply GOK.destroyed
      | apply GOK.pairwise
      | apply GOK.pref
      | apply GOK.forIn
      | exact hg
      | exact hm
      | (show Below _ _; apply below_erase)
      | (show Below _ _; apply below_setRemove)
      | (show Below _ _; apply below_addUses)
      | (show Below _ _; apply below_setOfList)
      | (refine hi _ ?_; simp [params_of_builtin_args, params_of_builtin_arg, params_of_builtin_res]; done)
      | (refine hi _ ?_; have := List.of_mem_zip ‹_ ∈ List.zip _ _›; simp [this]; done)
      | intro x hx g hg
      | exact fun x hx => hi x (by
          (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢); grind)
  all_goals done


theorem below_liveBefore {n : Nat} (f : XFunction) (ins : XInstruction) {live : IndexSet}
    (hl : Below n live) (hi : ∀ x ∈ insIndices ins, x < n) : Below n (liveBefore f ins live) := by
  cases ins <;> simp only [insIndices] at hi <;> simp only [liveBefore]
  all_goals (repeat' split)
  all_goals
    repeat' first
      | exact hl
      | (refine hi _ ?_; (try simp only [List.mem_cons, List.mem_append, List.not_mem_nil]); grind)
      | (refine hi _ ?_; simp [params_of_builtin_args, params_of_builtin_res, targetUses]; done)
      | (refine hi _ ?_; simp_all [targetUses]; done)
      | (show Below _ _; apply below_insert)
      | (show Below _ _; apply below_erase)
      | (show Below _ _; apply below_setRemove)
      | (show Below _ _; apply below_addUses)
      | (show Below _ _; apply below_setOfList)
      | intro x hx
  all_goals done

/-- The index bounds `buildInterference` needs: machine registers, operands, and live sets at
block exits and function entry are all below the variable count. -/
structure IndexBounds (f : XFunction) (L : Liveness) : Prop where
  machine : ∀ m : mreg, machineIndex m < f.variables.size
  operands : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ ins ∈ b.instructions, ∀ x ∈ insIndices ins,
    x < f.variables.size
  after : ∀ i : Nat, Below f.variables.size (L.after[i]?.getD ({} : IndexSet))
  entry : Below f.variables.size (L.before[f.entry]?.getD ({} : IndexSet))

theorem GOK.block {n : Nat} (cfg : Config.CompilerConfig) (f : XFunction)
    (hm : ∀ m : mreg, machineIndex m < n) (l : List XInstruction)
    (hl : ∀ ins ∈ l, ∀ x ∈ insIndices ins, x < n) (init : IndexSet × Interference)
    (h1 : Below n init.1) (h2 : GOK n init.2) :
    let r := l.foldr (fun instruction (live, graph) =>
      (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) init
    Below n r.1 ∧ GOK n r.2 := by
  induction l with
  | nil => exact ⟨h1, h2⟩
  | cons ins rest ih =>
      obtain ⟨ih1, ih2⟩ := ih (fun i hi => hl i (by simp [hi]))
      have hi := hl ins (by simp)
      exact ⟨below_liveBefore f ins ih1 hi, ih2.interference cfg f ins _ hm hi ih1⟩

theorem buildInterference_gok (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (hb : IndexBounds f L) : GOK f.variables.size (buildInterference cfg f L) := by
  unfold buildInterference
  simp only [Id.run_bind]
  refine GOK.destroyed ?_ hb.machine _ hb.entry
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_inv (GOK f.variables.size) _ _ (fun i _ g hg => ?_) _
    ⟨by simp, ?_, ?_, ?_, ?_, by simp, by simp, ?_, ?_⟩
  · split
    · next block hblock =>
      exact ⟨_, rfl, (GOK.block cfg f hb.machine block.instructions (hb.operands i block hblock)
        _ (hb.after i) hg).2⟩
    · exact ⟨_, rfl, hg⟩
  · intro a b h; simp only [adj, Array.getElem?_replicate] at h; split at h <;> simp at h
  · intro a b h; simp only [adj, Array.getElem?_replicate] at h; split at h <;> simp at h
  · intro a; simp only [adj, Array.getElem?_replicate]; split <;> simp
  · intro a h; simp at h
  · intro l r h; simp only [Array.getElem?_replicate] at h; split at h <;> simp at h
  · intro a b h; simp only [adj, Array.getElem?_replicate] at h; split at h <;> simp at h


/-- **Step 2.** Throughout the worklist phase, the degree cache is exact on active nodes. -/
theorem degInv_findColoring_state (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hg : GraphOK graph) :
    DegInv context function graph (colorWorklists context function (initialColoring context function graph)
      (initialColoring_work context function graph)) :=
  degInv_colorWorklists context function graph _ _ (degInv_initial context function graph hg)

/-- Step 2 for the graph the allocator builds, given in-range indices. -/
theorem degree_exact (cfg : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (L : Liveness) (hb : IndexBounds function L) :
    let graph := buildInterference cfg function L
    let s := colorWorklists context function (initialColoring context function graph)
      (initialColoring_work context function graph)
    ∀ x, s.active.contains x = true → degree context function s x = uncachedDegree context function s x :=
  (degInv_findColoring_state context function _ (buildInterference_gok cfg function L hb).graphOK).exact

/-! ## Step 3: worklist membership -/

/-- At an active node, the worklists agree with its degree: it is on some list, on the simplify
list only below capacity, and on the spill list only at or above capacity. -/
def MemAt (context : AllocationContext) (function : XFunction) (s : ColoringState) (x : Nat) :
    Prop :=
  s.active.contains x = true →
    (s.simplify.contains x || s.freeze.contains x || s.spill.contains x) = true ∧
    (s.simplify.contains x = true → degree context function s x < nodeCapacity context function s x) ∧
    (s.spill.contains x = true → nodeCapacity context function s x ≤ degree context function s x)

def MemInv (context : AllocationContext) (function : XFunction) (s : ColoringState) : Prop :=
  ∀ x, MemAt context function s x

theorem degree_lists (function : XFunction) (s : ColoringState) (a b c : IndexSet) (x : Nat) :
    degree context function { s with simplify := a, freeze := b, spill := c } x = degree context function s x := rfl

theorem capacity_lists (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (a b c : IndexSet) (x : Nat) :
    nodeCapacity context function { s with simplify := a, freeze := b, spill := c } x =
      nodeCapacity context function s x := rfl

theorem classify_mem_self (context : AllocationContext) (function : XFunction)
    (index : Nat) (s : ColoringState) :
    MemAt context function (classify context function index s) index := by
  unfold classify MemAt
  rw [IndexSetCache.contains_eq]
  by_cases ha : s.active.contains index = true
  · rw [if_neg (by simp [ha])]
    by_cases hd : degree context function s index >= nodeCapacity context function s index
    · rw [if_pos hd, degree_lists, capacity_lists]
      intro _; simp only [contains_ins, contains_del]; simp; exact hd
    · rw [if_neg hd]
      split <;> (rw [degree_lists, capacity_lists]; intro _; simp only [contains_ins, contains_del]
                 simp <;> omega)
  · rw [if_pos (by simp [Bool.eq_false_iff.mpr ha])]; intro h; exact absurd h ha

theorem classify_mem_other (context : AllocationContext) (function : XFunction)
    (index q : Nat) (s : ColoringState) (hne : index ≠ q) (hat : MemAt context function s q) :
    MemAt context function (classify context function index s) q := by
  have hq : q ≠ index := Ne.symm hne
  unfold classify MemAt at *
  split
  · rw [degree_lists, capacity_lists]; simpa [contains_ins, contains_del, hq, hne] using hat
  · split
    · rw [degree_lists, capacity_lists]; simpa [contains_ins, contains_del, hq, hne] using hat
    · split <;> (rw [degree_lists, capacity_lists]; simpa [contains_ins, contains_del, hq, hne] using hat)

theorem refreshNodes_mem (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState)
    (houter : ∀ q, indices.contains q = false → MemAt context function s q) :
    MemInv context function (refreshNodes context function indices s) := by
  unfold refreshNodes
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hmem : ∀ q, q ∉ indices.toList → MemAt context function s q := by
    intro q h
    apply houter
    rw [Bool.eq_false_iff]
    intro hc
    exact h ((mem_toList_contains _ _).mpr hc)
  clear houter
  generalize indices.toList = values at hmem
  induction values generalizing s with
  | nil => intro q; exact hmem q (by simp)
  | cons head tail ih =>
      apply ih
      intro q hq
      by_cases hh : head = q
      · subst hh; exact classify_mem_self context function head s
      · exact classify_mem_other context function head q s hh
          (hmem q (by simp [Ne.symm hh, hq]))

/-- `t` has the worklists of `s`. -/
def Lists (s t : ColoringState) : Prop :=
  t.simplify = s.simplify ∧ t.freeze = s.freeze ∧ t.spill = s.spill

theorem MovesOnly.lists {s s' : ColoringState} (h : MovesOnly s s') : Lists s s' := by
  obtain ⟨_, _, rfl, _⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem Keep.deg {function : XFunction} {s s' : ColoringState} (hk : Keep s s') (x : Nat) :
    degree context function s' x = degree context function s x := by
  unfold CompCert4Lean.Allocator.Complete.degree
  rw [hk.2.2, uncached_congr function hk.1.1 hk.2.1]

theorem capacity_graph (context : AllocationContext) (function : XFunction) {s s' : ColoringState}
    (x : Nat) (h : nodeClass function s'.graph x = nodeClass function s.graph x) :
    nodeCapacity context function s' x = nodeCapacity context function s x := by
  unfold nodeCapacity; rw [h]

theorem Keep.cap (context : AllocationContext) (function : XFunction) {s s' : ColoringState}
    (hk : Keep s s') (x : Nat) :
    nodeCapacity context function s' x = nodeCapacity context function s x :=
  capacity_graph context function x (by rw [hk.1.1])

/-- Refreshing `S` restores membership, provided nodes outside `S` keep their worklists, active
status, degree and capacity. -/
theorem memInv_refresh (context : AllocationContext) (function : XFunction) {s t : ColoringState}
    (S : IndexSet) (h : MemInv context function s) (hl : Lists s t)
    (hout : ∀ q, S.contains q = false → t.active.contains q = true →
      s.active.contains q = true ∧ degree context function t q = degree context function s q ∧
        nodeCapacity context function t q = nodeCapacity context function s q) :
    MemInv context function (refreshNodes context function S t) := by
  refine refreshNodes_mem context function S t fun q hq ha => ?_
  obtain ⟨ha', hd, hc⟩ := hout q hq ha
  obtain ⟨h1, h2, h3⟩ := hl
  have := h q ha'
  rw [h1, h2, h3, hd, hc]; exact this

theorem memInv_keep (context : AllocationContext) (function : XFunction) {s t : ColoringState}
    (h : MemInv context function s) (hk : Keep s t) (hl : Lists s t) : MemInv context function t := by
  intro q ha
  rw [hk.2.1] at ha
  obtain ⟨h1, h2, h3⟩ := hl
  have := h q ha
  rw [h1, h2, h3, hk.deg, hk.cap]; exact this

theorem memInv_freezeMoves (context : AllocationContext) (function : XFunction) (index : Nat)
    {s : ColoringState} (h : MemInv context function s) :
    MemInv context function (freezeMoves context function index s) := by
  unfold freezeMoves
  dsimp only
  have hm := freezeFold_spec (pendingMoves s index).toList (s, {index})
  have hk := MovesOnly.keep hm
  exact memInv_refresh context function _ h (MovesOnly.lists hm) fun q _ ha => by
    rw [hk.2.1] at ha; exact ⟨ha, hk.deg q, hk.cap context function q⟩

theorem removeNode_refresh (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) :
    ∃ t, removeNode context function index s =
      refreshNodes context function ((adjacent context function s index).insert index) t ∧ Lists s t := by
  unfold removeNode
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · exact (MovesOnly.lists (enableMoves_spec _ _)).1
  · exact (MovesOnly.lists (enableMoves_spec _ _)).2.1
  · exact (MovesOnly.lists (enableMoves_spec _ _)).2.2

/-- Removing `index` leaves the true degree of a node outside its counted neighbours. -/
theorem removeNode_uncached (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s) (index : Nat)
    (hi : s.active.contains index = true) (x : Nat) (hxa : s.active.contains x = true)
    (hxn : (adjacent context function s index).contains x = false) :
    uncachedDegree context function (removeNode context function index s) x = uncachedDegree context function s x := by
  obtain ⟨hg, ha, _⟩ := removeNode_fields context function index s
  have hif := h.unfixed index hi
  have hxf := h.unfixed x hxa
  have hu : uncachedDegree context function (removeNode context function index s) x +
      (if (adj s.graph x).contains index &&
        Counts context function s.graph s.active (nodeClass function s.graph x) index then 1 else 0) =
      uncachedDegree context function s x := by
    rw [uncached_eq, uncached_eq, hg, ha,
      ← countP_drop (Counts context function s.graph s.active (nodeClass function s.graph x)) _ index]
    have e1 : ∀ z, Counts context function s.graph (s.active.erase index) (nodeClass function s.graph x) z =
        (Counts context function s.graph s.active (nodeClass function s.graph x) z && z != index) :=
      fun z => counts_erase _ _ _ _ _ _ hif
    have e2 : (adj s.graph x).toList.countP
        (Counts context function s.graph (s.active.erase index) (nodeClass function s.graph x)) =
        (adj s.graph x).toList.countP
          (fun z => Counts context function s.graph s.active (nodeClass function s.graph x) z && z != index) :=
      List.countP_congr fun z _ => by rw [e1]
    rw [e2]
  have hiff : (adjacent context function s index).contains x =
      ((adj s.graph x).contains index &&
        Counts context function s.graph s.active (nodeClass function s.graph x) index) := by
    rw [adjacent_contains, counts_active _ _ _ _ _ hxf, counts_active _ _ _ _ _ hif, hxa, hi]
    cases e1 : (adj s.graph index).contains x <;> cases e2 : (adj s.graph x).contains index
    · rfl
    · rw [h.sym x index hxa hi e2] at e1; cases e1
    · rw [h.sym index x hi hxa e1] at e2; cases e2
    · simp only [Bool.true_and]
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm
  rw [← hiff, hxn] at hu
  simpa using hu

theorem memInv_removeNode (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s)
    (hm : MemInv context function s) (index : Nat) (hi : s.active.contains index = true) :
    MemInv context function (removeNode context function index s) := by
  have hD := degInv_removeNode context h index hi
  obtain ⟨hg, ha, _⟩ := removeNode_fields context function index s
  obtain ⟨t, he, hl⟩ := removeNode_refresh context function index s
  have hk : Keep t (removeNode context function index s) := he ▸ refreshNodes_keep _ _ _ _
  rw [he]
  refine memInv_refresh context function _ hm hl fun q hq hqa => ?_
  rw [contains_ins] at hq
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hq
  have hqa' : (removeNode context function index s).active.contains q = true := by
    rw [hk.2.1]; exact hqa
  have hsa : s.active.contains q = true := by
    have := hqa'
    rw [ha, contains_del] at this; simp only [Bool.and_eq_true] at this; exact this.2
  refine ⟨hsa, ?_, ?_⟩
  · rw [← hk.deg, hD.exact q hqa', removeNode_uncached context h index hi q hsa hq.2, h.exact q hsa]
  · rw [← hk.cap context function q]; exact capacity_graph context function q (by rw [hg])

theorem combineNodes_refresh (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) :
    ∃ t, combineNodes context function left right s =
      refreshNodes context function (((adj s.graph right).insert left).insert right) t ∧
        Lists s t := by
  unfold combineNodes
  dsimp only
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · exact (MovesOnly.lists (enableMoves_spec _ _)).1
  · exact (MovesOnly.lists (enableMoves_spec _ _)).2.1
  · exact (MovesOnly.lists (enableMoves_spec _ _)).2.2

/-- A merge leaves the true degree of an active node away from both endpoints and the
neighbours of `right`. -/
theorem combineNodes_uncached (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s) (left right : Nat)
    (hlr : left ≠ right) (hpre : precolored function right = false)
    (hrl : (adj s.graph left).contains right = false)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    (x : Nat) (hxa : s.active.contains x = true) (hxl : x ≠ left)
    (hxN : (adj s.graph right).contains x = false) :
    uncachedDegree context function (combineNodes context function left right s) x =
      uncachedDegree context function s x := by
  have hg := (combineNodes_fields context function left right s).1
  have ha := combineNodes_active context function left right s
  obtain ⟨_, hform⟩ := combineGraph_adj left right s.graph hlr (h.irr right) hrl
  have hnc : ∀ z, nodeClass function (combineGraph left right s.graph) z =
      nodeClass function s.graph z := fun z => nodeClass_combineGraph function left right z _ hcls hpre
  have hC : ∀ c z, Counts context function (combineGraph left right s.graph) (s.active.erase right) c z =
      (Counts context function s.graph s.active c z && z != right) := fun c z => by
    rw [counts_graph _ _ _ _ (hnc z), counts_erase _ _ _ _ _ _ hpre]
  have hxlt := h.lt x hxa
  have hU : uncachedDegree context function (combineNodes context function left right s) x =
      (adj (combineGraph left right s.graph) x).toList.countP
        (fun z => Counts context function s.graph s.active (nodeClass function s.graph x) z && z != right) := by
    rw [uncached_eq, hg, ha, hnc]
    exact List.countP_congr fun z _ => by rw [hC]
  rw [hU, uncached_eq]
  refine (countP_congr_sets _ _ _ _ (fun z => ?_) (fun z hz => ?_)).symm
  · rw [hform x z hxlt, if_neg hxl, hxN]; rfl
  · have hz' : (adj s.graph x).contains z = true := by
      rw [hform x z hxlt, if_neg hxl, hxN] at hz; exact hz
    by_cases e : z = right
    · rw [e] at hz' ⊢
      cases hcr : Counts context function s.graph s.active (nodeClass function s.graph x) right
      · simp
      · exfalso
        rw [counts_active _ _ _ _ _ hpre] at hcr
        simp only [Bool.and_eq_true] at hcr
        have := h.sym x right hxa hcr.1 hz'
        rw [hxN] at this; cases this
    · simp [e]

theorem memInv_combineNodes (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s)
    (hm : MemInv context function s) (left right : Nat)
    (hlr : left ≠ right) (hpre : precolored function right = false)
    (hrl : (adj s.graph left).contains right = false)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    (hci : ClassInv function g0 (combineNodes context function left right s)) :
    MemInv context function (combineNodes context function left right s) := by
  have hD := degInv_combineNodes context h left right hlr hpre hrl hcls hci
  have ha := combineNodes_active context function left right s
  obtain ⟨t, he, hl⟩ := combineNodes_refresh context function left right s
  have hk : Keep t (combineNodes context function left right s) := he ▸ refreshNodes_keep _ _ _ _
  rw [he]
  refine memInv_refresh context function _ hm hl fun q hq hqa => ?_
  rw [contains_ins, contains_ins] at hq
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hq
  obtain ⟨hqr, hql, hqN⟩ := hq
  have hqa' : (combineNodes context function left right s).active.contains q = true := by
    rw [hk.2.1]; exact hqa
  have hsa : s.active.contains q = true := by
    have := hqa'
    rw [ha, contains_del] at this; simp only [Bool.and_eq_true] at this; exact this.2
  refine ⟨hsa, ?_, ?_⟩
  · rw [← hk.deg, hD.exact q hqa',
      combineNodes_uncached context h left right hlr hpre hrl hcls q hsa hql hqN, h.exact q hsa]
  · rw [← hk.cap context function q]
    exact capacity_graph context function q (by rw [hci.cls, h.cls.cls])

/-- `coalesceMove_cases_keep`, also tracking the worklists. -/
theorem coalesceMove_cases_lists (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) :
    (∃ S t, Keep s t ∧ Lists s t ∧ coalesceMove context function move s = refreshNodes context function S t) ∨
    (Keep s (coalesceMove context function move s) ∧ Lists s (coalesceMove context function move s)) ∨
      ∃ a b left right, s.moves[move]? = some (a, b) ∧
        ((left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a) ∨
          (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b)) ∧
        left ≠ right ∧ precolored function right = false ∧
        (adj s.graph left).contains right = false ∧
        coalesceMove context function move s =
          combineNodes context function left right { s with workMoves := s.workMoves.erase move } := by
  have k0 : Keep s { s with workMoves := s.workMoves.erase move } := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have l0 : Lists s { s with workMoves := s.workMoves.erase move } := ⟨rfl, rfl, rfl⟩
  unfold coalesceMove
  dsimp only
  cases hm : s.moves[move]? with
  | none =>
      left
      rw [show ((none : Option (Nat × Nat)).getD (0, 0)) = (0, 0) from rfl]
      generalize hp : (if precolored function (rangeRoot s.parents (0, 0).snd) = true then
        (rangeRoot s.parents (0, 0).snd, rangeRoot s.parents (0, 0).fst) else
        (rangeRoot s.parents (0, 0).fst, rangeRoot s.parents (0, 0).snd)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : l = r := by split at hp <;> cases hp <;> rfl
      subst hlr
      dsimp only
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact ⟨_, _, k0, l0, rfl⟩
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [Option.getD_some]
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨l, r⟩ := pr
      have hlr : (l = rangeRoot s.parents b ∧ r = rangeRoot s.parents a) ∨
          (l = rangeRoot s.parents a ∧ r = rangeRoot s.parents b) := by
        split at hp
        · cases hp; exact .inl ⟨rfl, rfl⟩
        · cases hp; exact .inr ⟨rfl, rfl⟩
      dsimp only
      split
      · exact .inl ⟨_, _, k0, l0, rfl⟩
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact .inr (.inr ⟨a, b, l, r, rfl, hlr, hc.1.1, Bool.eq_false_iff.mpr hc.1.2,
            Bool.eq_false_iff.mpr hc.2, rfl⟩)
        · exact .inr (.inl ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩)

theorem memInv_coalesceMove (context : AllocationContext) {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : DegInv context function g0 s)
    (hm : MemInv context function s) (move : Nat) :
    MemInv context function (coalesceMove context function move s) := by
  have hci := classInv_coalesceMove context h.cls move
  rcases coalesceMove_cases_lists context function move s with
    ⟨S, t, hk, hl, he⟩ | ⟨hk, hl⟩ | ⟨a, b, left, right, hmv, hlr, hne, hpre, hrl, he⟩
  · rw [he]
    exact memInv_refresh context function S hm hl fun q _ ha => by
      rw [hk.2.1] at ha; exact ⟨ha, hk.deg q, hk.cap context function q⟩
  · exact memInv_keep context function hm hk hl
  · rw [he] at hci ⊢
    have k1 : Keep s { s with workMoves := s.workMoves.erase move } := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    have h1 : DegInv context function g0 { s with workMoves := s.workMoves.erase move } := h.keep k1
    have hm1 := memInv_keep context function hm k1 ⟨rfl, rfl, rfl⟩
    have hroot : ∀ y, nodeClass function g0 (rangeRoot s.parents y) = nodeClass function g0 y :=
      fun y => rangeRoot_closed (fun z => nodeClass function g0 z = nodeClass function g0 y)
        s.parents (fun z hz => (h.cls.link z).trans hz) y rfl
    have hab := h.cls.moves move a b hmv
    have hcls : nodeClass function s.graph left = nodeClass function s.graph right := by
      rw [h.cls.cls, h.cls.cls]
      rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hroot, hroot]; exact hab.symm
      · rw [hroot, hroot]; exact hab
    exact memInv_combineNodes context h1 hm1 left right hne hpre hrl hcls hci

theorem memInv_colorWorklists (context : AllocationContext) (function : XFunction)
    (g0 : Interference) (s : ColoringState) (hinv : WorkInv s) (h : DegInv context function g0 s)
    (hm : MemInv context function s) :
    MemInv context function (colorWorklists context function s hinv) :=
  (colorWorklists_preserves_active context function
    (fun s => DegInv context function g0 s ∧ MemInv context function s)
    (fun index _ ha h => ⟨degInv_removeNode context h.1 index ha, memInv_removeNode context h.1 h.2 index ha⟩)
    (fun move _ h => ⟨degInv_coalesceMove context h.1 move, memInv_coalesceMove context h.1 h.2 move⟩)
    (fun _ _ h => ⟨h.1.keep (freezeMoves_keep _ _ _ _), memInv_freezeMoves context function _ h.2⟩)
    s hinv ⟨h, hm⟩).2

theorem memInv_initial (context : AllocationContext) (function : XFunction) (graph : Interference) :
    MemInv context function (initialColoring context function graph) := by
  unfold initialColoring
  exact refreshNodes_mem _ _ _ _ fun q hq ha => Bool.noConfusion (hq.symm.trans ha)

/-- **Step 3.** Throughout the worklist phase, every active node is on a worklist, simplify
nodes are below capacity and spill nodes at or above it. -/
theorem memInv_findColoring_state (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hg : GraphOK graph) :
    MemInv context function (colorWorklists context function (initialColoring context function graph)
      (initialColoring_work context function graph)) :=
  memInv_colorWorklists context function graph _ _ (degInv_initial context function graph hg)
    (memInv_initial context function graph)

end CompCert4Lean.Allocator.Complete.ColoringInvariants
