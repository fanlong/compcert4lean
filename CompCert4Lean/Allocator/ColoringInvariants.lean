import CompCert4Lean.Allocator.Coloring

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
-/

namespace CompCert4Lean.Allocator.ColoringInvariants

open CompCert4Lean.Allocator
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
  obtain ⟨_, _, _, h | h | h⟩ := CompCert4Lean.Allocator.coalesceMove_cases context function move s <;>
    simp only [h, refreshNodes_stack, combineNodes_stack]

theorem coalesceMove_active (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) (x : Nat) (h : (coalesceMove context function move s).active.contains x = true) :
    s.active.contains x = true := by
  obtain ⟨_, _, _, h' | h' | h'⟩ := CompCert4Lean.Allocator.coalesceMove_cases context function move s <;> rw [h'] at h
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
              have hmem := foldl_select_mem s.spill (fun candidate best => cheaperSpill function s candidate best)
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

end CompCert4Lean.Allocator.ColoringInvariants
