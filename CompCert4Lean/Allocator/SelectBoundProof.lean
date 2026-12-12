import CompCert4Lean.Allocator.ProvenanceProof

/-!
# The select stack satisfies `selectBound`

Design steps 4–7 of `ColorabilityProof.lean`: every unspillable node on the select stack has
fewer blocking candidates than registers, provided the spill branch of `colorWorklists` only
ever picks a spillable node (step 8 of the design, the spill-step sketch).

The invariant `SInv` tracks, for each node `u` on the stack with the nodes `pre` pushed after
it, the candidates `candA` that may still block `u`: representatives of its neighbours that are
pushed after it or still active, of `u`'s class, or machine registers of its pool. When `u` is
pushed from the simplify list these inject into its counted neighbours, so they number at most
`degree u < capacity`. A merge maps candidates through `right ↦ left`, and a removal turns an
active candidate into one pushed after `u`; neither adds one. At the end no node is active and
`candA` is `candidates`.
-/

namespace CompCert4Lean.Allocator.SelectBoundProof

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Colorability
open CompCert4Lean.Allocator.ColoringInvariants CompCert4Lean.Allocator.Provenance
open Common.AST Backend.Locations X86.Machregs

/-! ## Counting -/

theorem nodup_eraseDups (l : List Nat) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    match l with
    | [] => simp
    | a :: as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨?_, ih _ ?_ _ rfl⟩
      · rw [List.mem_eraseDups]; simp
      · subst h
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simp)

/-- A duplicate-free list whose elements are images of elements of `L` is no longer than `L`. -/
theorem length_le_of_cover (f : Nat → Nat) :
    ∀ (L L' : List Nat), L'.Nodup → (∀ y ∈ L', ∃ x ∈ L, f x = y) → L'.length ≤ L.length
  | [], L', _, h => by
      cases L' with
      | nil => simp
      | cons y _ => obtain ⟨x, hx, _⟩ := h y (by simp); cases hx
  | x :: L, L', hnd, h => by
      have ih := length_le_of_cover f L (L'.erase (f x)) (hnd.erase _) fun y hy => by
        rw [hnd.mem_erase_iff] at hy
        obtain ⟨x', hx', e⟩ := h y hy.2
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact absurd e.symm hy.1
        · exact ⟨x', hx', e⟩
      simp only [List.length_cons]
      have h2 : L'.length ≤ (L'.erase (f x)).length + 1 := by
        rw [List.length_erase]; split <;> simp_all; omega
      omega

/-! ## Running the worklist phase -/

/-- The node the spill branch picks. -/
def spillChoice (function : XFunction) (s : ColoringState) (first : Nat) : Nat :=
  s.spill.foldl (fun best candidate =>
    if cheaperSpill function s candidate best then candidate else best) first

/-- The spill branch is taken at `s`, starting from `first`. -/
def SpillBranch (s : ColoringState) (first : Nat) : Prop :=
  s.simplify.min? = none ∧ s.workMoves.min? = none ∧ s.freeze.min? = none ∧ s.spill.min? = some first

/-- `colorWorklists_preserves`, where each step knows the branch that takes it. -/
theorem colorWorklists_preserves_branch (context : AllocationContext) (function : XFunction)
    (I : ColoringState → Prop)
    (hsimplify : ∀ index s, s.simplify.min? = some index → I s → I (removeNode context function index s))
    (hcoalesce : ∀ move s, s.simplify.min? = none → s.workMoves.min? = some move → I s →
      I (coalesceMove context function move s))
    (hfreeze : ∀ index s, I s → I (freezeMoves context function index s))
    (hspill : ∀ first s, SpillBranch s first → I s →
      I (removeNode context function (spillChoice function s first)
        (freezeMoves context function (spillChoice function s first) s))) :
    ∀ (s : ColoringState) (hinv : WorkInv s), I s → I (colorWorklists context function s hinv) := by
  intro s hinv
  induction s, hinv using colorWorklists.induct context function with
  | case1 s hinv first hs ih =>
      intro h; rw [colorWorklists]
      split
      · next index hidx => rw [hs] at hidx; cases hidx; exact ih (hsimplify _ _ hs h)
      · next hidx => rw [hs] at hidx; cases hidx
  | case2 s hinv hs first hw ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next move hm => rw [hw] at hm; cases hm; exact ih (hcoalesce _ _ hs hw h)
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
              exact ih (hspill first s ⟨hs, hw, hf, hsp⟩ h)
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

/-- When the worklist phase stops, the worklists are empty. -/
theorem colorWorklists_done (context : AllocationContext) (function : XFunction) :
    ∀ (s : ColoringState) (hinv : WorkInv s),
      let r := colorWorklists context function s hinv
      r.simplify.min? = none ∧ r.freeze.min? = none ∧ r.spill.min? = none := by
  intro s hinv
  induction s, hinv using colorWorklists.induct context function with
  | case1 s hinv first hs ih =>
      rw [colorWorklists]
      split
      · next index hidx => rw [hs] at hidx; cases hidx; exact ih
      · next hidx => rw [hs] at hidx; cases hidx
  | case2 s hinv hs first hw ih =>
      rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next move hm => rw [hw] at hm; cases hm; exact ih
        · next hm => rw [hw] at hm; cases hm
  | case3 s hinv hs hw first hf ih =>
      rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next index hi => rw [hf] at hi; cases hi; exact ih
          · next hi => rw [hf] at hi; cases hi
  | case4 s hinv hs hw hf first hsp index ih =>
      rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next index' hi => rw [hsp] at hi; cases hi; exact ih
            · next hi => rw [hsp] at hi; cases hi
  | case5 s hinv hs hw hf hsp =>
      rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next hi => rw [hsp] at hi; cases hi
            · exact ⟨hs, hf, hsp⟩

theorem not_contains_of_min_none (S : IndexSet) (h : S.min? = none) (x : Nat) :
    S.contains x = false := by
  rw [Std.TreeSet.min?_eq_none_iff] at h
  cases hc : S.contains x
  · rfl
  · have := Std.TreeSet.isEmpty_eq_false_of_contains hc; rw [h] at this; cases this

/-- When the worklist phase stops, no node is active. -/
theorem colorWorklists_inactive (context : AllocationContext) (function : XFunction)
    (s : ColoringState) (hinv : WorkInv s)
    (hm : MemInv context function (colorWorklists context function s hinv)) (x : Nat) :
    (colorWorklists context function s hinv).active.contains x = false := by
  obtain ⟨h1, h2, h3⟩ := colorWorklists_done context function s hinv
  cases ha : (colorWorklists context function s hinv).active.contains x
  · rfl
  · have := (hm x ha).1
    rw [not_contains_of_min_none _ h1, not_contains_of_min_none _ h2,
      not_contains_of_min_none _ h3] at this
    cases this

/-! ## Pending moves -/

/-- A move still awaiting a decision. -/
abbrev pending (s : ColoringState) (m : Nat) : Bool := s.workMoves.contains m || s.activeMoves.contains m

abbrev nm (s : ColoringState) (x : Nat) : IndexSet := s.nodeMoves[x]?.getD {}

theorem hasPendingMoves_iff (s : ColoringState) (x : Nat) :
    hasPendingMoves s x = true ↔ ∃ m, (nm s x).contains m = true ∧ pending s m = true := by
  unfold hasPendingMoves
  rw [any_toList, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hp⟩; exact ⟨m, (mem_toList_contains _ _).mp hm, hp⟩
  · rintro ⟨m, hm, hp⟩; exact ⟨m, (mem_toList_contains _ _).mpr hm, hp⟩

/-- `s'` differs from `s` only in its move worklists, and has no new pending moves. -/
def Shrink (s s' : ColoringState) : Prop :=
  ∃ w a, s' = { s with workMoves := w, activeMoves := a } ∧ ∀ m, pending s' m = true → pending s m = true

theorem Shrink.refl (s : ColoringState) : Shrink s s := ⟨_, _, rfl, fun _ h => h⟩

theorem Shrink.trans {a b c : ColoringState} (h1 : Shrink a b) (h2 : Shrink b c) : Shrink a c := by
  obtain ⟨w, x, rfl, p1⟩ := h1
  obtain ⟨w', x', rfl, p2⟩ := h2
  exact ⟨w', x', rfl, fun m h => p1 m (p2 m h)⟩

theorem Shrink.movesOnly {s s' : ColoringState} (h : Shrink s s') : Keep s s' ∧ Lists s s' ∧
    s'.stack = s.stack ∧ s'.nodeMoves = s.nodeMoves := by
  obtain ⟨_, _, rfl, _⟩ := h; exact ⟨⟨Frame.refl _, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Moving a pending move from the active list to the work list. -/
theorem shrink_enable {s x : ColoringState} (m : Nat) (hx : Shrink s x) (hm : pending s m = true) :
    Shrink s { x with activeMoves := x.activeMoves.erase m, workMoves := x.workMoves.insert m } := by
  obtain ⟨w, a, rfl, p⟩ := hx
  refine ⟨_, _, rfl, fun m' h => ?_⟩
  simp only [pending, contains_ins, contains_del, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | ⟨_, h⟩
  · exact hm
  · exact p m' (by simp [h])
  · exact p m' (by simp [h])

theorem enableMoves_shrink (indices : IndexSet) (s : ColoringState) :
    Shrink s (enableMoves indices s) := by
  unfold enableMoves
  split
  · exact Shrink.refl s
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  refine foldl_inv (Shrink s) _ _ (fun index _ cur hcur => ?_) s (Shrink.refl s)
  dsimp only
  split
  · rw [Std.TreeSet.foldl_eq_foldl_toList]
    have hsub : ∀ m ∈ cur.activeMoves.toList, pending s m = true := fun m hm => by
      obtain ⟨_, _, rfl, p⟩ := hcur
      exact p m (by simp [(mem_toList_contains _ _).mp hm])
    refine foldl_inv (Shrink s) _ _ (fun m hm x hx => ?_) cur hcur
    split
    · exact shrink_enable m hx (hsub m hm)
    · exact hx
  · rw [Std.TreeSet.foldl_eq_foldl_toList]
    refine foldl_inv (Shrink s) _ _ (fun m _ x hx => ?_) cur hcur
    split
    · next hc =>
      obtain ⟨_, _, rfl, p⟩ := hx
      exact shrink_enable m ⟨_, _, rfl, p⟩ (p m (by simp [hc]))
    · exact hx

theorem freezeFold_shrink (l : List Nat) (acc : ColoringState × IndexSet) :
    Shrink acc.1 (l.foldl freezeMove acc).1 ∧ ∀ m ∈ l, pending (l.foldl freezeMove acc).1 m = false := by
  induction l generalizing acc with
  | nil => exact ⟨Shrink.refl _, fun _ h => by cases h⟩
  | cons move rest ih =>
      have h1 : Shrink acc.1 (freezeMove acc move).1 := by
        refine ⟨_, _, rfl, fun m h => ?_⟩
        simp only [freezeMove, pending, contains_del, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have h0 : pending (freezeMove acc move).1 move = false := by
        simp [freezeMove, pending, contains_del]
      obtain ⟨ih1, ih2⟩ := ih (freezeMove acc move)
      refine ⟨h1.trans ih1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · show pending (rest.foldl freezeMove (freezeMove acc m)).1 m = false
        cases hp : pending (rest.foldl freezeMove (freezeMove acc m)).1 m
        · rfl
        · obtain ⟨_, _, _, p⟩ := ih1; rw [p m hp] at h0; cases h0
      · exact ih2 m hm

theorem hasPendingMoves_mono {s s' : ColoringState} (x : Nat)
    (hp : ∀ m, pending s' m = true → pending s m = true) (hn : nm s' x = nm s x)
    (h : hasPendingMoves s' x = true) : hasPendingMoves s x = true := by
  rw [hasPendingMoves_iff] at h ⊢
  obtain ⟨m, hm, hpm⟩ := h
  exact ⟨m, hn ▸ hm, hp m hpm⟩

/-! ## Simplify nodes have no pending moves -/

def NoMovesAt (s : ColoringState) (x : Nat) : Prop :=
  s.simplify.contains x = true → hasPendingMoves s x = false

theorem hasPending_lists (s : ColoringState) (a b c : IndexSet) (x : Nat) :
    hasPendingMoves { s with simplify := a, freeze := b, spill := c } x = hasPendingMoves s x := rfl

theorem classify_noMoves_self (context : AllocationContext) (function : XFunction)
    (index : Nat) (s : ColoringState) : NoMovesAt (classify context function index s) index := by
  unfold classify NoMovesAt
  split
  · simp [contains_del]
  · split
    · simp [contains_del]
    · split
      · simp [contains_del]
      · next h => intro _; rw [hasPending_lists]; simpa using h

theorem classify_noMoves_other (context : AllocationContext) (function : XFunction)
    (index q : Nat) (s : ColoringState) (hne : index ≠ q) (hat : NoMovesAt s q) :
    NoMovesAt (classify context function index s) q := by
  have hq : q ≠ index := Ne.symm hne
  unfold classify NoMovesAt at *
  split
  · rw [hasPending_lists]; simpa [contains_del, hq, hne] using hat
  · split
    · rw [hasPending_lists]; simpa [contains_del, hq, hne] using hat
    · split <;> (rw [hasPending_lists]; simpa [contains_ins, contains_del, hq, hne] using hat)

theorem refreshNodes_noMoves (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState)
    (houter : ∀ q, indices.contains q = false → NoMovesAt s q) :
    ∀ q, NoMovesAt (refreshNodes context function indices s) q := by
  unfold refreshNodes
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hmem : ∀ q, q ∉ indices.toList → NoMovesAt s q := by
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
      · subst hh; exact classify_noMoves_self context function head s
      · exact classify_noMoves_other context function head q s hh
          (hmem q (by simp [Ne.symm hh, hq]))

theorem noMoves_refresh (context : AllocationContext) (function : XFunction) {s t : ColoringState}
    (S : IndexSet) (h : ∀ x, NoMovesAt s x) (hl : Lists s t)
    (hp : ∀ m, pending t m = true → pending s m = true)
    (hn : ∀ q, S.contains q = false → nm t q = nm s q) :
    ∀ q, NoMovesAt (refreshNodes context function S t) q := by
  refine refreshNodes_noMoves context function S t fun q hq hs => ?_
  rw [hl.1] at hs
  cases hc : hasPendingMoves t q
  · rfl
  · have := hasPendingMoves_mono q hp (hn q hq) hc
    rw [h q hs] at this; cases this

/-! ## The candidates of a stacked node -/

/-- `x` is a machine register of the pool of class `c`. -/
def fixedPool (context : AllocationContext) (function : XFunction) (c x : Nat) : Bool :=
  match (variableInfo function x).fixed with
  | some (.R r) => (selectPool context c).any (regEqual r)
  | _ => false

/-- `blocks`, where nodes still active also count as coloured later. -/
def blocksA (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (pre : List Nat) (c x : Nat) : Bool :=
  ((pre.contains x || s.active.contains x) && nodeClass function s.graph x == c) ||
    fixedPool context function c x

/-- `candidates`, counting active nodes as coloured later. -/
def candA (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (pre : List Nat) (u : Nat) : List Nat :=
  (((adj s.graph u).toList.map (rangeRoot s.parents)).eraseDups).filter
    (blocksA context function s pre (nodeClass function s.graph u))

abbrev unsp (s : ColoringState) (u : Nat) : Bool := (s.graph.costs[u]?.getD {}).unspillable

def SelAt (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (pre : List Nat) (u : Nat) : Prop :=
  unsp s u = true → nodeClass function s.graph u ≠ 2 ∧
    (candA context function s pre u).length < (selectPool context (nodeClass function s.graph u)).length

def Live (s : ColoringState) (a : Nat) : Prop := s.active.contains a = true ∨ a ∈ s.stack

def Act (function : XFunction) (s : ColoringState) (y : Nat) : Prop :=
  s.active.contains y = true ∨ precolored function y = true

/-- The invariant of the worklist phase behind `selectBound`. -/
structure SInv (context : AllocationContext) (function : XFunction) (g0 : Interference)
    (s : ColoringState) : Prop where
  work : WorkInv s
  deg : DegInv function g0 s
  mem : MemInv context function s
  win : WInv function g0 s
  free : Free function s
  asz : s.graph.adjacency.size = function.variables.size
  noMoves : ∀ x, NoMovesAt s x
  live : ∀ m a b, pending s m = true → s.moves[m]? = some (a, b) →
    Act function s (rangeRoot s.parents a) ∧ Act function s (rangeRoot s.parents b)
  node : ∀ m a b, pending s m = true → s.moves[m]? = some (a, b) →
    (nm s (rangeRoot s.parents a)).contains m = true ∧ (nm s (rangeRoot s.parents b)).contains m = true
  off : ∀ u ∈ s.stack, s.active.contains u = false
  stackLt : ∀ u ∈ s.stack, u < s.graph.adjacency.size
  adjRoot : ∀ x, s.active.contains x = true → ∀ w, (adj s.graph x).contains w = true →
    step s.parents w = w
  symL : ∀ a b, Live s a → Live s b → (adj s.graph a).contains b = true →
    (adj s.graph b).contains a = true
  sel : ∀ pre u post, s.stack = pre ++ u :: post → SelAt context function s pre u

theorem candA_congr (context : AllocationContext) (function : XFunction) {s t : ColoringState}
    (hg : t.graph = s.graph) (hp : t.parents = s.parents) (ha : t.active = s.active)
    (pre : List Nat) (u : Nat) : candA context function t pre u = candA context function s pre u := by
  unfold candA blocksA; rw [hg, hp, ha]

theorem SelAt.congr {context : AllocationContext} {function : XFunction} {s t : ColoringState}
    {pre : List Nat} {u : Nat} (h : SelAt context function s pre u)
    (hg : t.graph = s.graph) (hp : t.parents = s.parents) (ha : t.active = s.active) :
    SelAt context function t pre u := by
  intro hu
  rw [candA_congr context function hg hp ha, hg]
  exact h (by simpa [unsp, hg] using hu)

/-- A state that keeps everything but its move worklists (with no new pending moves), and whose
worklists are those of `s` or refreshed from them, keeps the invariant. -/
theorem SInv.update {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s t r : ColoringState} (h : SInv context function g0 s) (hk : Keep s t) (hl : Lists s t)
    (hs : t.stack = s.stack) (hn : t.nodeMoves = s.nodeMoves)
    (hp : ∀ m, pending t m = true → pending s m = true)
    (hr : r = t ∨ ∃ S, r = refreshNodes context function S t) : SInv context function g0 r := by
  have hkr : Keep t r := by
    rcases hr with rfl | ⟨S, rfl⟩
    · exact ⟨Frame.refl _, rfl, rfl⟩
    · exact refreshNodes_keep _ _ _ _
  have hk' := hk.trans hkr
  have hsr : r.stack = s.stack := by
    rcases hr with rfl | ⟨S, rfl⟩
    · exact hs
    · rw [refreshNodes_stack]; exact hs
  have hnr : r.nodeMoves = s.nodeMoves := by
    rcases hr with rfl | ⟨S, rfl⟩
    · exact hn
    · obtain ⟨_, _, _, e⟩ := refreshNodes_shape context function S t; rw [e]; exact hn
  have hpr : ∀ m, pending r m = true → pending s m = true := by
    rcases hr with rfl | ⟨S, rfl⟩
    · exact hp
    · intro m hm
      simp only [pending, refreshNodes_workMoves, refreshNodes_activeMoves] at hm
      exact hp m (by simpa [pending] using hm)
  obtain ⟨⟨hg, hpa, _, hmv⟩, ha, _⟩ := id hk'
  have hwt : WorkInv t := fun q => by
    have := h.work q; unfold WorkAt at this ⊢; rw [hl.1, hl.2.1, hl.2.2, hk.2.1]; exact this
  refine ⟨?_, h.deg.keep hk', ?_, h.win.frame hk'.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hr with rfl | ⟨S, rfl⟩
    · exact hwt
    · exact refreshNodes_work _ _ _ _ fun q _ => hwt q
  · rcases hr with rfl | ⟨S, rfl⟩
    · exact memInv_keep context function h.mem hk hl
    · exact memInv_refresh context function S h.mem hl fun q _ ha =>
        ⟨hk.2.1 ▸ ha, hk.deg q, hk.cap context function q⟩
  · exact h.free.frame hk'.1 (fun x hx => ha ▸ hx) hsr
  · rw [hg]; exact h.asz
  · rcases hr with rfl | ⟨S, rfl⟩
    · intro q hq
      rw [hl.1] at hq
      cases hc : hasPendingMoves r q
      · rfl
      · have := hasPendingMoves_mono q hp (by rw [nm, nm, hn]) hc
        rw [h.noMoves q hq] at this; cases this
    · exact noMoves_refresh context function S h.noMoves hl hp fun q _ => by rw [nm, nm, hn]
  · intro m a b hm hab
    rw [hmv] at hab; rw [hpa]
    obtain ⟨h1, h2⟩ := h.live m a b (hpr m hm) hab
    unfold Act at *; rw [ha]; exact ⟨h1, h2⟩
  · intro m a b hm hab
    rw [hmv] at hab; rw [hpa]
    unfold nm; rw [hnr]; exact h.node m a b (hpr m hm) hab
  · intro u hu; rw [hsr] at hu; rw [ha]; exact h.off u hu
  · intro u hu; rw [hsr] at hu; rw [hg]; exact h.stackLt u hu
  · intro x hx w hw; rw [ha] at hx; rw [hg] at hw; rw [hpa]; exact h.adjRoot x hx w hw
  · intro a b ha' hb' hab
    unfold Live at ha' hb'; rw [ha, hsr] at ha' hb'; rw [hg] at hab ⊢; exact h.symL a b ha' hb' hab
  · intro pre u post he
    rw [hsr] at he
    exact (h.sel pre u post he).congr hg hpa ha

/-! ## Pushing a node -/

theorem machineClass_of_pool {context : AllocationContext} {c : Nat} {r : mreg} (hc : c < 3)
    (h : r ∈ selectPool context c) : machineClass r = c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · have := mem_selectPool_zero h
    cases r <;> simp_all [integerPreferred, integerRemaining, machineClass]
  · have := mem_selectPool_one h
    cases r <;> simp_all [floatRegisters, machineClass]
  · simp [selectPool] at h

theorem fixedPool_spec {context : AllocationContext} {function : XFunction} {c x : Nat}
    (hc : c < 3) (h : fixedPool context function c x = true) :
    ∃ r, (variableInfo function x).fixed = some (.R r) ∧ machineClass r = c := by
  unfold fixedPool at h
  split at h
  · next r hr =>
    obtain ⟨r', hr', e⟩ := List.any_eq_true.mp h
    have e' := (regEqual_iff r r').mp e
    subst e'
    exact ⟨r, hr, machineClass_of_pool hc hr'⟩
  · cases h

theorem nodeClass_fixed {function : XFunction} {g : Interference} {x : Nat} {r : mreg}
    (h : (variableInfo function x).fixed = some (.R r)) : nodeClass function g x = machineClass r := by
  unfold nodeClass; rw [h]

theorem selectPool_ne_two {context : AllocationContext} {c : Nat}
    (h : 0 < (selectPool context c).length) : c ≠ 2 := by
  rintro rfl; simp [selectPool] at h

theorem nodup_candA (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (pre : List Nat) (u : Nat) : (candA context function s pre u).Nodup :=
  List.Nodup.sublist (List.filter_sublist) (nodup_eraseDups _)

theorem mem_candA {context : AllocationContext} {function : XFunction} {s : ColoringState}
    {pre : List Nat} {u c : Nat} (h : c ∈ candA context function s pre u) :
    ∃ w, (adj s.graph u).contains w = true ∧ rangeRoot s.parents w = c ∧
      blocksA context function s pre (nodeClass function s.graph u) c = true := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  rw [List.mem_eraseDups, List.mem_map] at h1
  obtain ⟨w, hw, rfl⟩ := h1
  exact ⟨w, (mem_toList_contains _ _).mp hw, rfl, h2⟩

theorem candA_mem {context : AllocationContext} {function : XFunction} {s : ColoringState}
    {pre : List Nat} {u w : Nat} (hw : (adj s.graph u).contains w = true)
    (hb : blocksA context function s pre (nodeClass function s.graph u) (rangeRoot s.parents w) = true) :
    rangeRoot s.parents w ∈ candA context function s pre u :=
  List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨w, (mem_toList_contains _ _).mpr hw, rfl⟩), hb⟩

/-- When `index` leaves the active set, its candidates are among its counted neighbours. -/
theorem push_count {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (index : Nat)
    (hi : s.active.contains index = true) :
    (candA context function (removeNode context function index s) [] index).length ≤
      uncachedDegree function s index := by
  obtain ⟨hg, ha, _⟩ := removeNode_fields context function index s
  have hp := (removeNode_frame context function index s).2.1
  rw [uncached_eq, List.countP_eq_length_filter]
  refine length_le_of_cover id _ _ (nodup_candA _ _ _ _ _) fun c hc => ⟨c, ?_, rfl⟩
  obtain ⟨w, hw, hwc, hb⟩ := mem_candA hc
  rw [hg] at hw hb; rw [hp] at hwc
  have hwr := h.adjRoot index hi w hw
  have : rangeRoot s.parents w = w := h.win.forest.rangeRoot_eq hwr (k := 0) rfl
  rw [this] at hwc; subst hwc
  refine List.mem_filter.mpr ⟨(mem_toList_contains _ _).mpr hw, ?_⟩
  have hlt := nodeClass_lt function s.graph index
  unfold blocksA at hb
  rw [hg, ha] at hb
  simp only [List.contains_nil, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, contains_del,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  unfold Counts
  rcases hb with ⟨⟨_, hact⟩, hcls⟩ | hfp
  · have e := h.free.active w hact
    have : (variableInfo function w).fixed = none := by unfold precolored at e; simpa using e
    rw [this]; simp [hact, hcls]
  · obtain ⟨r, hr, hmc⟩ := fixedPool_spec hlt hfp
    rw [hr]; simp [hmc]

/-- `removeNode` as a refresh of a state with the old worklists, node moves and no new pending
moves. -/
theorem enableMoves_facts (S : IndexSet) (X : ColoringState) :
    let t := enableMoves S X
    t.simplify = X.simplify ∧ t.freeze = X.freeze ∧ t.spill = X.spill ∧ t.nodeMoves = X.nodeMoves ∧
      t.graph = X.graph ∧ t.parents = X.parents ∧ t.active = X.active ∧ t.stack = X.stack ∧
      t.moves = X.moves ∧ (∀ m, pending t m = true → pending X m = true) := by
  obtain ⟨_, _, he, hp⟩ := enableMoves_shrink S X
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp⟩ <;> simp only [t] <;> rw [he]

theorem removeNode_refresh2 (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) :
    ∃ t, removeNode context function index s =
      refreshNodes context function ((adjacent function s index).insert index) t ∧ Lists s t ∧
      t.nodeMoves = s.nodeMoves ∧ (∀ m, pending t m = true → pending s m = true) := by
  unfold removeNode
  refine ⟨_, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (enableMoves_facts _ _).1
  · exact (enableMoves_facts _ _).2.1
  · exact (enableMoves_facts _ _).2.2.1
  · exact (enableMoves_facts _ _).2.2.2.1
  · exact (enableMoves_facts _ _).2.2.2.2.2.2.2.2.2

theorem stack_cons_split {index u : Nat} {stack pre post : List Nat}
    (h : index :: stack = pre ++ u :: post) :
    (pre = [] ∧ u = index ∧ post = stack) ∨ ∃ pre', pre = index :: pre' ∧ stack = pre' ++ u :: post := by
  cases pre with
  | nil => simp only [List.nil_append, List.cons.injEq] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      exact .inr ⟨pre', by rw [h.1], h.2⟩

/-- Removing an active node that no pending move reaches keeps the invariant, if it is below
capacity when unspillable. -/
theorem sInv_removeNode {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (index : Nat)
    (hi : s.active.contains index = true)
    (hno : ∀ m a b, pending s m = true → s.moves[m]? = some (a, b) →
      rangeRoot s.parents a ≠ index ∧ rangeRoot s.parents b ≠ index)
    (hdeg : unsp s index = true →
      degree function s index < nodeCapacity context function s index) :
    SInv context function g0 (removeNode context function index s) := by
  obtain ⟨hg, ha, _⟩ := removeNode_fields context function index s
  have hfr := removeNode_frame context function index s
  have hp := hfr.2.1
  have hmv := hfr.2.2.2
  have hst := removeNode_stack context function index s
  obtain ⟨t, he, hl, hn, hpt⟩ := removeNode_refresh2 context function index s
  have hnr : (removeNode context function index s).nodeMoves = s.nodeMoves := by
    rw [he]; obtain ⟨_, _, _, e⟩ := refreshNodes_shape context function _ t; rw [e]; exact hn
  have hpr : ∀ m, pending (removeNode context function index s) m = true → pending s m = true := by
    intro m hm
    rw [he] at hm
    simp only [pending, refreshNodes_workMoves, refreshNodes_activeMoves] at hm
    exact hpt m (by simpa [pending] using hm)
  have hsub : ∀ x, (removeNode context function index s).active.contains x = true →
      s.active.contains x = true ∧ x ≠ index := by
    intro x hx; rw [ha, contains_del] at hx; simp only [Bool.and_eq_true, bne_iff_ne] at hx
    exact ⟨hx.2, hx.1⟩
  have hlive : ∀ a, Live (removeNode context function index s) a → Live s a := by
    intro a hx
    rcases hx with hx | hx
    · exact .inl (hsub a hx).1
    · rw [hst, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inl hi
      · exact .inr hx
  refine ⟨removeNode_work _ _ _ _ h.work, degInv_removeNode context h.deg index hi,
    memInv_removeNode context h.deg h.mem index hi, h.win.frame hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine ⟨fun x hx => h.free.active x (hsub x hx).1, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hst, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.free.active x hi
      · exact h.free.stack x hx
    · rw [hp]; exact h.free.root x hx
  · rw [hg]; exact h.asz
  · rw [he]
    exact noMoves_refresh context function _ h.noMoves hl hpt fun q _ => by rw [nm, nm, hn]
  · intro m a b hm hab
    rw [hmv] at hab; rw [hp]
    have hm' := hpr m hm
    obtain ⟨h1, h2⟩ := h.live m a b hm' hab
    obtain ⟨n1, n2⟩ := hno m a b hm' hab
    unfold Act at *
    rw [ha, contains_del, contains_del]
    simpa [n1, n2] using And.intro h1 h2
  · intro m a b hm hab
    rw [hmv] at hab; rw [hp]
    unfold nm; rw [hnr]; exact h.node m a b (hpr m hm) hab
  · intro u hu
    rw [hst, List.mem_cons] at hu
    rw [ha, contains_del]
    rcases hu with rfl | hu
    · simp
    · simp [h.off u hu]
  · intro u hu
    rw [hst, List.mem_cons] at hu
    rw [hg]
    rcases hu with rfl | hu
    · exact h.deg.lt u hi
    · exact h.stackLt u hu
  · intro x hx w hw; rw [hg] at hw; rw [hp]; exact h.adjRoot x (hsub x hx).1 w hw
  · intro a b ha' hb' hab; rw [hg] at hab ⊢; exact h.symL a b (hlive a ha') (hlive b hb') hab
  · intro pre u post hsplit
    rw [hst] at hsplit
    rcases stack_cons_split hsplit with ⟨rfl, rfl, rfl⟩ | ⟨pre', rfl, hs'⟩
    · intro hu
      have hu' : unsp s u = true := by simpa [unsp, hg] using hu
      have hd := hdeg hu'
      rw [h.deg.exact u hi, nodeCapacity_eq] at hd
      rw [hg]
      refine ⟨selectPool_ne_two (c := nodeClass function s.graph u) (Nat.lt_of_le_of_lt (Nat.zero_le _) hd), ?_⟩
      exact Nat.lt_of_le_of_lt (push_count h u hi) hd
    · have hsel := h.sel pre' u post hs'
      intro hu
      have hu' : unsp s u = true := by simpa [unsp, hg] using hu
      obtain ⟨h1, h2⟩ := hsel hu'
      rw [hg]
      refine ⟨h1, ?_⟩
      have e : candA context function (removeNode context function index s) (index :: pre') u =
          candA context function s pre' u := by
        unfold candA blocksA
        rw [hg, hp, ha]
        congr 1
        funext x
        by_cases hx : x = index
        · subst hx; simp [hi]
        · have hx' : (x != index) = true := by simpa using hx
          simp only [contains_del, hx', Bool.true_and]; simp [hx]
      rw [e]; exact h2

/-! ## Freezing and the non-merging coalescing steps -/

theorem SInv.shrink {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s t r : ColoringState} (h : SInv context function g0 s) (ht : Shrink s t)
    (hr : r = t ∨ ∃ S, r = refreshNodes context function S t) : SInv context function g0 r := by
  obtain ⟨hk, hl, hs, hn⟩ := ht.movesOnly
  obtain ⟨_, _, _, hp⟩ := ht
  exact h.update hk hl hs hn hp hr

theorem freezeMoves_eq (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) :
    ∃ S, freezeMoves context function index s =
      refreshNodes context function S ((pendingMoves s index).toList.foldl freezeMove (s, {index})).1 :=
  ⟨_, rfl⟩

theorem sInv_freezeMoves {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (index : Nat) :
    SInv context function g0 (freezeMoves context function index s) :=
  h.shrink (freezeFold_shrink _ (s, {index})).1 (.inr (freezeMoves_eq context function index s))

/-- After `freezeMoves index`, no pending move reaches `index`. -/
theorem freezeMoves_clears {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) (index : Nat) :
    ∀ m a b, pending (freezeMoves context function index s) m = true →
      (freezeMoves context function index s).moves[m]? = some (a, b) →
      rangeRoot (freezeMoves context function index s).parents a ≠ index ∧
        rangeRoot (freezeMoves context function index s).parents b ≠ index := by
  obtain ⟨S, he⟩ := freezeMoves_eq context function index s
  obtain ⟨hsh, hcl⟩ := freezeFold_shrink (pendingMoves s index).toList (s, {index})
  obtain ⟨hk, _, _, _⟩ := hsh.movesOnly
  obtain ⟨_, _, _, hp⟩ := hsh
  intro m a b hm hab
  rw [he] at hm hab ⊢
  simp only [pending, refreshNodes_workMoves, refreshNodes_activeMoves] at hm
  have hmt : pending ((pendingMoves s index).toList.foldl freezeMove (s, {index})).1 m = true := by
    simpa [pending] using hm
  have hms := hp m hmt
  rw [(refreshNodes_frame _ _ _ _).2.2.2, hk.1.2.2.2] at hab
  rw [(refreshNodes_frame _ _ _ _).2.1, hk.1.2.1]
  have hmem : ∀ y, (nm s y).contains m = true → y ≠ index := by
    intro y hy e
    subst e
    have hc := contains_foldl_filter (s.nodeMoves[y]?.getD {}) {} (fun move => pending s move) m hy hms
    have : m ∈ (pendingMoves s y).toList := (mem_toList_contains _ _).mpr hc
    rw [hcl m this] at hmt; cases hmt
  obtain ⟨n1, n2⟩ := h.node m a b hms hab
  exact ⟨hmem _ n1, hmem _ n2⟩

/-- A simplify node is reached by no pending move. -/
theorem simplify_clear {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s) {index : Nat}
    (hs : s.simplify.contains index = true) :
    ∀ m a b, pending s m = true → s.moves[m]? = some (a, b) →
      rangeRoot s.parents a ≠ index ∧ rangeRoot s.parents b ≠ index := by
  have hno := h.noMoves index hs
  have hmem : ∀ m y, pending s m = true → (nm s y).contains m = true → y ≠ index := by
    intro m y hm hy e
    subst e
    have : hasPendingMoves s y = true := (hasPendingMoves_iff s y).mpr ⟨m, hy, hm⟩
    rw [hno] at this; cases this
  intro m a b hm hab
  obtain ⟨n1, n2⟩ := h.node m a b hm hab
  exact ⟨hmem m _ hm n1, hmem m _ hm n2⟩

/-- The outcomes of a coalescing step, with what the select invariant needs. -/
theorem coalesceMove_sel (context : AllocationContext) (function : XFunction) (move : Nat)
    (s : ColoringState) (hmove : s.workMoves.contains move = true) :
    (∃ t, Shrink s t ∧ (coalesceMove context function move s = t ∨
      ∃ S, coalesceMove context function move s = refreshNodes context function S t)) ∨
    ∃ a b left right, s.moves[move]? = some (a, b) ∧
      ((left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a ∧
          precolored function (rangeRoot s.parents b) = true) ∨
        (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b ∧
          precolored function (rangeRoot s.parents b) = false)) ∧
      left ≠ right ∧ precolored function right = false ∧
      (adj s.graph left).contains right = false ∧
      coalesceMove context function move s =
        combineNodes context function left right { s with workMoves := s.workMoves.erase move } := by
  have hs1 : Shrink s { s with workMoves := s.workMoves.erase move } :=
    ⟨_, _, rfl, fun m hm => by
      simp only [pending, contains_del, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ⟨_, hm⟩ | hm <;> simp [hm]⟩
  have hs2 : Shrink s
      { s with workMoves := s.workMoves.erase move, activeMoves := s.activeMoves.insert move } :=
    ⟨_, _, rfl, fun m hm => by
      simp only [pending, contains_del, contains_ins, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hm
      rcases hm with ⟨_, hm⟩ | rfl | hm
      · simp [hm]
      · simp [hmove]
      · simp [hm]⟩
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
      exact ⟨_, hs1, .inr ⟨_, rfl⟩⟩
  | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [Option.getD_some]
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨l, r⟩ := pr
      have hcase : (l = rangeRoot s.parents b ∧ r = rangeRoot s.parents a ∧
          precolored function (rangeRoot s.parents b) = true) ∨
          (l = rangeRoot s.parents a ∧ r = rangeRoot s.parents b ∧
          precolored function (rangeRoot s.parents b) = false) := by
        split at hp
        · next h => cases hp; exact .inl ⟨rfl, rfl, h⟩
        · next h => cases hp; exact .inr ⟨rfl, rfl, by simpa using h⟩
      dsimp only
      split
      · exact .inl ⟨_, hs1, .inr ⟨_, rfl⟩⟩
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
          exact .inr ⟨a, b, l, r, rfl, hcase, hc.1.1, hc.1.2, hc.2, rfl⟩
        · exact .inl ⟨_, hs2, .inl rfl⟩

/-! ## Merging -/

/-- A merge keeps adjacency symmetric on any set of nodes inside the array that avoids `right`. -/
theorem combineGraph_sym (g : Interference) (left right : Nat) (hlr : left ≠ right)
    (hirr : ∀ x, (adj g x).contains x = false) (hrl : (adj g left).contains right = false)
    (L : Nat → Prop) (hL : ∀ a, L a → a ≠ right ∧ a < g.adjacency.size)
    (hsym : ∀ a b, L a → L b → (adj g a).contains b = true → (adj g b).contains a = true) :
    ∀ a b, L a → L b → (adj (combineGraph left right g) a).contains b = true →
      (adj (combineGraph left right g) b).contains a = true := by
  obtain ⟨_, hform⟩ := combineGraph_adj left right g hlr (hirr right) hrl
  intro a b ha' hb' hab
  obtain ⟨har, hal'⟩ := hL a ha'
  obtain ⟨hbr, hbl'⟩ := hL b hb'
  rw [hform a b hal'] at hab
  rw [hform b a hbl']
  have s1 := hsym a b ha' hb'
  have i1 := hirr a
  have i2 := hirr b
  have il := hirr left
  by_cases hal : a = left
  · subst hal
    by_cases hbl : b = a
    · subst hbl; simp_all
    · simp only [hbl, ↓reduceIte, if_pos rfl] at hab ⊢
      by_cases hbN : (adj g right).contains b = true
      · simp [hbN]
      · simp only [hbN, Bool.false_and, Bool.or_false] at hab
        simp [hbN, s1 hab]
  · simp only [hal, ↓reduceIte] at hab
    by_cases hbl : b = left
    · subst hbl
      simp only [↓reduceIte]
      by_cases haN : (adj g right).contains a = true
      · simp [haN, hal]
      · simp only [haN, Bool.false_eq_true, ↓reduceIte] at hab
        simp [s1 hab]
    · simp only [hbl, ↓reduceIte]
      by_cases haN : (adj g right).contains a = true
      · simp only [haN, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hab
        rcases hab with ⟨hab, _⟩ | e
        · have := s1 hab
          by_cases hbN : (adj g right).contains b = true <;> simp [hbN, this, har]
        · exact absurd e hbl
      · simp only [haN, Bool.false_eq_true, ↓reduceIte] at hab
        have := s1 hab
        by_cases hbN : (adj g right).contains b = true <;> simp [hbN, this, har]

theorem refreshDegrees_facts (function : XFunction) (S : IndexSet) (X : ColoringState) :
    let t := refreshDegrees function S X
    t.simplify = X.simplify ∧ t.freeze = X.freeze ∧ t.spill = X.spill ∧ t.nodeMoves = X.nodeMoves ∧
      t.workMoves = X.workMoves ∧ t.activeMoves = X.activeMoves := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `combineNodes` as a refresh of a state with the old worklists, merged node moves and no new
pending moves. -/
theorem combineNodes_refresh2 (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) :
    ∃ t, combineNodes context function left right s =
      refreshNodes context function (((adj s.graph right).insert left).insert right) t ∧
        Lists s t ∧
        t.nodeMoves = s.nodeMoves.set! left (setUnion (nm s left) (nm s right)) ∧
        (∀ m, pending t m = true → pending s m = true) := by
  unfold combineNodes
  dsimp only
  refine ⟨_, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (enableMoves_facts _ _).1
  · exact (enableMoves_facts _ _).2.1
  · exact (enableMoves_facts _ _).2.2.1
  · exact (enableMoves_facts _ _).2.2.2.1
  · exact (enableMoves_facts _ _).2.2.2.2.2.2.2.2.2

theorem rangeRoot_self {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    {x : Nat} (hx : step parents x = x) : rangeRoot parents x = x :=
  hF.rangeRoot_eq hx (k := 0) rfl

/-- `right`, merged into `left`, blocks what `left` blocks after the merge. -/
theorem blocks_right {context : AllocationContext} {function : XFunction} {s : ColoringState}
    {pre : List Nat} {c left right : Nat} (hc : c < 3) (hra : s.active.contains right = true)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    {t : ColoringState} (htc : nodeClass function t.graph left = nodeClass function s.graph left)
    (hb : blocksA context function t pre c left = true) :
    blocksA context function s pre c right = true := by
  unfold blocksA at hb ⊢
  have : nodeClass function s.graph right = c := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨_, e⟩ | hfp
    · rw [← hcls, ← htc, e]
    · obtain ⟨r, hr, hm⟩ := fixedPool_spec hc hfp
      rw [← hcls, nodeClass_fixed hr, hm]
  simp [hra, this]

/-- A merge does not add candidates to a stacked node: they map onto old ones by
`right ↦ left`. -/
theorem merge_cand {context : AllocationContext} {function : XFunction} {s : ColoringState}
    {count left right u : Nat} (pre : List Nat)
    (hF : Forest function.variables.size s.parents count)
    (hl : step s.parents left = left) (hr : step s.parents right = right) (hne : left ≠ right)
    (hln : left < function.variables.size) (hrs : right < s.parents.size)
    (hpre : precolored function right = false) (hrr : (adj s.graph right).contains right = false)
    (hrl : (adj s.graph left).contains right = false)
    (hcls : nodeClass function s.graph left = nodeClass function s.graph right)
    (hra : s.active.contains right = true)
    (hul : u ≠ left) (hu : u < s.graph.adjacency.size)
    (hsym : (adj s.graph right).contains u = true → (adj s.graph u).contains right = true) :
    (candA context function (combineNodes context function left right s) pre u).length ≤
      (candA context function s pre u).length := by
  obtain ⟨hg, hp, _, _⟩ := combineNodes_fields context function left right s
  have ha := combineNodes_active context function left right s
  obtain ⟨_, hform⟩ := combineGraph_adj left right s.graph hne hrr hrl
  have hnc : ∀ z, nodeClass function (combineNodes context function left right s).graph z =
      nodeClass function s.graph z := fun z => by
    rw [hg]; exact nodeClass_combineGraph function left right z _ hcls hpre
  have hroot : ∀ w, rangeRoot (combineNodes context function left right s).parents w =
      if rangeRoot s.parents w = right then left else rangeRoot s.parents w := by
    intro w
    rw [hp, hF.rangeRoot_set (by unfold Nonroot; omega) (by unfold Nonroot; omega) hne hln]
    simp [hrs]
  have hlt := nodeClass_lt function s.graph u
  have hbl : ∀ y, y ≠ right →
      blocksA context function (combineNodes context function left right s) pre
        (nodeClass function s.graph u) y = true →
      blocksA context function s pre (nodeClass function s.graph u) y = true := by
    intro y _ hb
    unfold blocksA at hb ⊢
    rw [hnc, ha, contains_del] at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
    rcases hb with ⟨h1, h2⟩ | h3
    · exact .inl ⟨by rcases h1 with h | ⟨_, h⟩; exact .inl h; exact .inr h, h2⟩
    · exact .inr h3
  refine length_le_of_cover (fun y => if y = right then left else y) _ _
    (nodup_candA _ _ _ _ _) fun c hc => ?_
  obtain ⟨w, hw, hwc, hb⟩ := mem_candA hc
  rw [hnc] at hb
  rw [hroot] at hwc
  rw [hg, hform u w hu, if_neg hul] at hw
  -- the preimage when the representative is `right`
  have hright : ∀ w', (adj s.graph u).contains w' = true → rangeRoot s.parents w' = right →
      blocksA context function (combineNodes context function left right s) pre
        (nodeClass function s.graph u) left = true →
      ∃ x ∈ candA context function s pre u, (if x = right then left else x) = left := by
    intro w' hw' hwr hbl'
    refine ⟨right, ?_, by simp⟩
    rw [← hwr]
    refine candA_mem hw' ?_
    rw [hwr]
    exact blocks_right hlt hra hcls (hnc left) hbl'
  have caseA : (adj s.graph u).contains w = true →
      ∃ x ∈ candA context function s pre u, (if x = right then left else x) = c := by
    intro hw'
    by_cases hwr : rangeRoot s.parents w = right
    · rw [if_pos hwr] at hwc
      subst hwc
      exact hright w hw' hwr hb
    · rw [if_neg hwr] at hwc
      subst hwc
      exact ⟨rangeRoot s.parents w, candA_mem hw' (hbl _ hwr hb), by simp [hwr]⟩
  split at hw
  · next hun =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
    rcases hw with ⟨hw', _⟩ | rfl
    · exact caseA hw'
    · have hll : rangeRoot s.parents w = w := rangeRoot_self hF hl
      rw [hll, if_neg hne] at hwc
      subst hwc
      have hur := hsym hun
      have := candA_mem (pre := pre) (context := context) (function := function) hur
        (by rw [rangeRoot_self hF hr]; exact blocks_right hlt hra hcls (hnc w) hb)
      rw [rangeRoot_self hF hr] at this
      exact ⟨right, this, by simp⟩
  · exact caseA hw

end CompCert4Lean.Allocator.SelectBoundProof
