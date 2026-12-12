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

end CompCert4Lean.Allocator.ColoringInvariants
