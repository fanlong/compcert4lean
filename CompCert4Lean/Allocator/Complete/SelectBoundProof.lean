import CompCert4Lean.Allocator.Complete.ProvenanceProof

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

namespace CompCert4Lean.Allocator.Complete.SelectBoundProof

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.Provenance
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
def spillChoice (context : AllocationContext) (function : XFunction) (s : ColoringState) (first : Nat) : Nat :=
  s.spill.foldl (fun best candidate =>
    if cheaperSpill context function s candidate best then candidate else best) first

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
      I (removeNode context function (spillChoice context function s first)
        (freezeMoves context function (spillChoice context function s first) s))) :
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
  deg : DegInv context function g0 s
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

theorem unreserved_of_pool {context : AllocationContext} {c : Nat} {r : mreg}
    (h : r ∈ selectPool context c) : context.reserved.any (regEqual r) = false := by
  unfold selectPool registerPool preferredRegisters remainingRegisters available at h
  split at h
  · simp at h
  · rcases List.mem_append.mp h with h | h <;> simpa using (List.mem_filter.mp h).2

theorem fixedPool_spec {context : AllocationContext} {function : XFunction} {c x : Nat}
    (hc : c < 3) (h : fixedPool context function c x = true) :
    ∃ r, (variableInfo function x).fixed = some (.R r) ∧ machineClass r = c ∧
      context.reserved.any (regEqual r) = false := by
  unfold fixedPool at h
  split at h
  · next r hr =>
    obtain ⟨r', hr', e⟩ := List.any_eq_true.mp h
    have e' := (regEqual_iff r r').mp e
    subst e'
    exact ⟨r, hr, machineClass_of_pool hc hr', unreserved_of_pool hr'⟩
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
      uncachedDegree context function s index := by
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
  · obtain ⟨r, hr, hmc, hres⟩ := fixedPool_spec hlt hfp
    rw [hr]; simp [hmc, hres]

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
      refreshNodes context function ((adjacent context function s index).insert index) t ∧ Lists s t ∧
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
      degree context function s index < nodeCapacity context function s index) :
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
      canCoalesce context function { s with workMoves := s.workMoves.erase move } left right = true ∧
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
        · next hcan =>
          simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hc
          exact .inr ⟨a, b, l, r, rfl, hcase, hc.1.1, hc.1.2, hc.2, hcan, rfl⟩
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
    let t := refreshDegrees context function S X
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
    · obtain ⟨r, hr, hm, _⟩ := fixedPool_spec hc hfp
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

theorem lt_of_getD_contains {xs : Array IndexSet} {i m : Nat}
    (h : (xs[i]?.getD {}).contains m = true) : i < xs.size := by
  rcases Nat.lt_or_ge i xs.size with hi | hi
  · exact hi
  · rw [Array.getElem?_eq_none hi] at h; simp at h

/-- A merging coalescing step keeps the invariant. -/
theorem sInv_merge {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s)
    (hsize : g0.costs.size = function.variables.size) {move : Nat}
    (hmin : s.workMoves.min? = some move) {a b left right : Nat}
    (hm : s.moves[move]? = some (a, b))
    (hcase : (left = rangeRoot s.parents b ∧ right = rangeRoot s.parents a ∧
          precolored function (rangeRoot s.parents b) = true) ∨
        (left = rangeRoot s.parents a ∧ right = rangeRoot s.parents b ∧
          precolored function (rangeRoot s.parents b) = false))
    (hne : left ≠ right) (hpre : precolored function right = false)
    (hrl : (adj s.graph left).contains right = false)
    (he : coalesceMove context function move s =
      combineNodes context function left right { s with workMoves := s.workMoves.erase move }) :
    SInv context function g0 (coalesceMove context function move s) := by
  have hmove := Std.TreeSet.contains_min? hmin
  have hpm : pending s move = true := by simp [pending, hmove]
  have hs1 : Shrink s { s with workMoves := s.workMoves.erase move } :=
    ⟨_, _, rfl, fun m hm => by
      simp only [pending, contains_del, Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with ⟨_, hm⟩ | hm <;> simp [hm]⟩
  have h1 := h.shrink hs1 (.inl rfl)
  have hci := classInv_coalesceMove context h.deg.cls move
  have hdeg := degInv_coalesceMove context h.deg move
  have hmem := memInv_coalesceMove context h.deg h.mem move
  have hwin := coalesceMove_inv context h.win hsize move
  have hwork := (coalesce_step context function s move hmin h.work).2
  rw [he] at hci hdeg hmem hwin hwork ⊢
  -- names for the merged state
  generalize hs1e : ({ s with workMoves := s.workMoves.erase move } : ColoringState) = s1 at h1 hci hdeg hmem hwin hwork ⊢
  have e1 : s1.graph = s.graph ∧ s1.parents = s.parents ∧ s1.active = s.active ∧
      s1.stack = s.stack ∧ s1.nodeMoves = s.nodeMoves ∧ s1.moves = s.moves := by
    subst hs1e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨eg, ep, ea, es, en, em⟩ := e1
  have hF := h1.win.forest
  -- facts about the merged pair
  obtain ⟨la, lb⟩ := h.live move a b hpm hm
  obtain ⟨na, nb⟩ := h.node move a b hpm hm
  have hroot : ∀ y, step s.parents (rangeRoot s.parents y) = rangeRoot s.parents y :=
    fun y => h.win.forest.step_root y
  have hLR : (Act function s left ∧ (nm s left).contains move = true ∧ step s.parents left = left) ∧
      (Act function s right ∧ step s.parents right = right) ∧ left < function.variables.size := by
    rcases hcase with ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨⟨lb, nb, hroot _⟩, ⟨la, hroot _⟩, precolored_lt hp⟩
    · exact ⟨⟨la, na, hroot _⟩, ⟨lb, hroot _⟩,
        rangeRoot_lt h.win.forest.bound (h.win.moves move a b hm).1⟩
  obtain ⟨⟨hla, hlm, hlr⟩, ⟨hra', hrr⟩, hln⟩ := hLR
  have hra : s.active.contains right = true := by
    rcases hra' with h' | h'
    · exact h'
    · rw [hpre] at h'; cases h'
  have hlr' : left < s.nodeMoves.size := lt_of_getD_contains hlm
  have hrs : right < s.parents.size := by
    rw [h.win.forest.size]
    have := h.deg.lt right hra; rw [h.asz] at this; exact this
  have hcls : nodeClass function s.graph left = nodeClass function s.graph right := by
    have hrt : ∀ y, nodeClass function g0 (rangeRoot s.parents y) = nodeClass function g0 y :=
      fun y => rangeRoot_closed (fun z => nodeClass function g0 z = nodeClass function g0 y)
        s.parents (fun z hz => (h.deg.cls.link z).trans hz) y rfl
    have hab := h.deg.cls.moves move a b hm
    rw [h.deg.cls.cls, h.deg.cls.cls]
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hrt, hrt]; exact hab.symm
    · rw [hrt, hrt]; exact hab
  have hrl1 : (adj s1.graph left).contains right = false := by rw [eg]; exact hrl
  have hcls1 : nodeClass function s1.graph left = nodeClass function s1.graph right := by
    rw [eg]; exact hcls
  have hla1 : Act function s1 left := by unfold Act; rw [ea]; exact hla
  have hra1 : s1.active.contains right = true := by rw [ea]; exact hra
  have hlN : left < s1.nodeMoves.size := by rw [en]; exact hlr'
  have hlr1 : step s1.parents left = left := by rw [ep]; exact hlr
  have hrr1 : step s1.parents right = right := by rw [ep]; exact hrr
  have hrs1 : right < s1.parents.size := by rw [ep]; exact hrs
  obtain ⟨hg, hp, _, hmv⟩ := combineNodes_fields context function left right s1
  have ha := combineNodes_active context function left right s1
  have hst := combineNodes_stack context function left right s1
  obtain ⟨t, hte, hl, htn, hpt⟩ := combineNodes_refresh2 context function left right s1
  have hnR : (combineNodes context function left right s1).nodeMoves = t.nodeMoves := by
    rw [hte]; obtain ⟨_, _, _, e⟩ := refreshNodes_shape context function _ t; rw [e]
  have hpR : ∀ m, pending (combineNodes context function left right s1) m = true →
      pending s1 m = true := by
    intro m hm
    rw [hte] at hm
    simp only [pending, refreshNodes_workMoves, refreshNodes_activeMoves] at hm
    exact hpt m (by simpa [pending] using hm)
  obtain ⟨hsz, hform⟩ := combineGraph_adj left right s1.graph hne (h1.deg.irr right) hrl1
  have hrootR : ∀ w, rangeRoot (combineNodes context function left right s1).parents w =
      if rangeRoot s1.parents w = right then left else rangeRoot s1.parents w := by
    intro w
    rw [hp, hF.rangeRoot_set (by unfold Nonroot; omega) (by unfold Nonroot; omega) hne hln]
    simp [hrs1]
  have hnc : ∀ z, nodeClass function (combineNodes context function left right s1).graph z =
      nodeClass function s1.graph z := fun z => by
    rw [hg]; exact nodeClass_combineGraph function left right z _ hcls1 hpre
  generalize hR : combineNodes context function left right s1 = R at hg hp hmv ha hst hte hnR hpR hrootR hnc hwork hdeg hmem hwin ⊢
  have hsubA : ∀ x, R.active.contains x = true → s1.active.contains x = true ∧ x ≠ right := by
    intro x hx; rw [ha, contains_del] at hx; simp only [Bool.and_eq_true, bne_iff_ne] at hx
    exact ⟨hx.2, hx.1⟩
  have hstk : ∀ u ∈ s1.stack, u ≠ left ∧ u ≠ right := by
    intro u hu
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      rcases hla1 with h' | h'
      · rw [h1.off u hu] at h'; cases h'
      · rw [h1.free.stack u hu] at h'; cases h'
    · subst e; rw [h1.off u hu] at hra1; cases hra1
  have hlive : ∀ x, Live R x → (Live s1 x ∧ x ≠ right) ∧ x < s1.graph.adjacency.size := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨h2, h3⟩ := hsubA x hx; exact ⟨⟨.inl h2, h3⟩, h1.deg.lt x h2⟩
    · rw [hst] at hx; exact ⟨⟨.inr hx, (hstk x hx).2⟩, h1.stackLt x hx⟩
  refine ⟨hwork, hdeg, hmem, hwin, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x hx => h1.free.active x (hsubA x hx).1, fun x hx => h1.free.stack x (hst ▸ hx),
      fun x hx => ?_⟩
    rw [hp, step_set, if_neg (fun e => by rw [e.1, hpre] at hx; cases hx)]
    exact h1.free.root x hx
  · rw [hg, hsz]; exact h1.asz
  · rw [hte]
    refine noMoves_refresh context function _ h1.noMoves hl hpt fun q hq => ?_
    rw [contains_ins, contains_ins] at hq
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hq
    rw [nm, nm, htn, getD_set, if_neg (fun e => hq.2.1 e.1.symm)]
  · intro m a' b' hm' hab'
    rw [hmv] at hab'
    obtain ⟨l1, l2⟩ := h1.live m a' b' (hpR m hm') hab'
    have actR : ∀ y, Act function s1 y → Act function R (if y = right then left else y) := by
      intro y hy
      by_cases hyr : y = right
      · rw [if_pos hyr]
        rcases hla1 with h' | h'
        · left; rw [ha, contains_del]; simp [h', hne]
        · exact .inr h'
      · rw [if_neg hyr]
        rcases hy with h' | h'
        · left; rw [ha, contains_del]; simp [h', hyr]
        · exact .inr h'
    rw [hrootR, hrootR]
    exact ⟨actR _ l1, actR _ l2⟩
  · intro m a' b' hm' hab'
    rw [hmv] at hab'
    obtain ⟨n1, n2⟩ := h1.node m a' b' (hpR m hm') hab'
    have nodeR : ∀ y, (nm s1 y).contains m = true →
        (nm R (if y = right then left else y)).contains m = true := by
      intro y hy
      rw [nm, hnR, htn, getD_set]
      by_cases hyr : y = right
      · subst hyr
        simp only [↓reduceIte, hlN, and_self, contains_setUnion]
        simp [hy]
      · rw [if_neg hyr]
        by_cases hyl : left = y
        · subst hyl
          simp only [hlN, and_self, ↓reduceIte, contains_setUnion]
          simp [hy]
        · rw [if_neg (fun e => hyl e.1)]; exact hy
    rw [hrootR, hrootR]
    exact ⟨nodeR _ n1, nodeR _ n2⟩
  · intro u hu
    rw [hst] at hu
    rw [ha, contains_del]; simp [h1.off u hu]
  · intro u hu
    rw [hst] at hu
    rw [hg, hsz]; exact h1.stackLt u hu
  · intro x hx w hw
    obtain ⟨hxa, _⟩ := hsubA x hx
    rw [hg, hform x w (h1.deg.lt x hxa)] at hw
    rw [hp, step_set]
    have fin : w ≠ right → step s1.parents w = w →
        (if w = right ∧ right < s1.parents.size then left else step s1.parents w) = w := by
      intro h2 h3; rw [if_neg (fun e => h2 e.1)]; exact h3
    by_cases hxl : x = left
    · subst hxl
      rw [if_pos rfl] at hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hw
      rcases hw with hw | ⟨hw, _⟩
      · exact fin (fun e => by rw [e, hrl1] at hw; cases hw) (h1.adjRoot x hxa w hw)
      · exact fin (fun e => by rw [e, h1.deg.irr right] at hw; cases hw) (h1.adjRoot right hra1 w hw)
    · rw [if_neg hxl] at hw
      split at hw
      · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw
        rcases hw with ⟨hw, hwr⟩ | rfl
        · exact fin hwr (h1.adjRoot x hxa w hw)
        · rw [if_neg (fun e => hne e.1)]; exact hlr1
      · next hxN =>
        refine fin (fun e => ?_) (h1.adjRoot x hxa w hw)
        subst e
        exact hxN (h1.deg.sym x w hxa hra1 hw)
  · intro x y hx hy hxy
    rw [hg] at hxy ⊢
    exact combineGraph_sym s1.graph left right hne h1.deg.irr hrl1 (Live R)
      (fun z hz => ⟨(hlive z hz).1.2, (hlive z hz).2⟩)
      (fun z w hz hw => h1.symL z w (hlive z hz).1.1 (hlive w hw).1.1) x y hx hy hxy
  · intro pre u post hsp
    rw [hst] at hsp
    have hus : u ∈ s1.stack := by rw [hsp]; simp
    obtain ⟨hul, hur⟩ := hstk u hus
    have hsel := h1.sel pre u post hsp
    intro hu
    have hu' : unsp s1 u = true := by
      have : R.graph.costs[u]? = s1.graph.costs[u]? := by
        rw [hg, combineGraph_costs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        simp [Ne.symm hul]
      simpa [unsp, this] using hu
    obtain ⟨c2, hlen⟩ := hsel hu'
    rw [hnc]
    refine ⟨c2, Nat.lt_of_le_of_lt ?_ hlen⟩
    subst hR
    exact merge_cand pre hF hlr1 hrr1 hne hln hrs1 hpre (h1.deg.irr right) hrl1 hcls1 hra1 hul
      (h1.stackLt u hus) (h1.symL right u (.inl hra1) (.inr hus))

/-! ## The whole worklist phase -/

theorem sInv_coalesceMove {context : AllocationContext} {function : XFunction} {g0 : Interference}
    {s : ColoringState} (h : SInv context function g0 s)
    (hsize : g0.costs.size = function.variables.size) {move : Nat}
    (hmin : s.workMoves.min? = some move) :
    SInv context function g0 (coalesceMove context function move s) := by
  rcases coalesceMove_sel context function move s (Std.TreeSet.contains_min? hmin) with
    ⟨t, ht, hr⟩ | ⟨a, b, l, r, hm, hcase, hne, hpre, hrl, _, he⟩
  · exact h.shrink ht hr
  · exact sInv_merge h hsize hmin hm hcase hne hpre hrl he

/-- Step 8 of the design, as a hypothesis: whenever the spill branch is taken from a state
satisfying the invariant, it picks a spillable node. -/
def SpillPicksSpillable (context : AllocationContext) (function : XFunction) (g0 : Interference) :
    Prop :=
  ∀ s first, SInv context function g0 s → SpillBranch s first →
    unsp s (spillChoice context function s first) = false

theorem sInv_simplifyStep {context : AllocationContext} {function : XFunction}
    {g0 : Interference} {index : Nat} {s : ColoringState} (hmin : s.simplify.min? = some index)
    (h : SInv context function g0 s) : SInv context function g0 (removeNode context function index s) := by
  have hs := Std.TreeSet.contains_min? hmin
  have hact := h.work index (by simp [hs])
  exact sInv_removeNode h index hact (simplify_clear h hs) fun _ => (h.mem index hact).2.1 hs

theorem sInv_spillStep' {context : AllocationContext} {function : XFunction}
    {g0 : Interference} {first : Nat}
    {s : ColoringState} (hb : SpillBranch s first) (h : SInv context function g0 s)
    (hpick : unsp s (spillChoice context function s first) = false) :
    SInv context function g0 (removeNode context function (spillChoice context function s first)
      (freezeMoves context function (spillChoice context function s first) s)) := by
  have hsp := foldl_select_mem s.spill (fun candidate best =>
    cheaperSpill context function s candidate best) first (Std.TreeSet.contains_min? hb.2.2.2)
  have hact : s.active.contains (spillChoice context function s first) = true :=
    h.work _ (by simp [spillChoice] at hsp ⊢; simp [hsp])
  have h2 := sInv_freezeMoves h (spillChoice context function s first)
  refine sInv_removeNode h2 _ (by rw [freezeMoves_active]; exact hact)
    (freezeMoves_clears h _) fun hu => ?_
  have hg := (freezeMoves_frame context function (spillChoice context function s first) s).1
  have : unsp s (spillChoice context function s first) = true := by simpa [unsp, hg] using hu
  rw [hpick] at this; cases this

theorem sInv_spillStep {context : AllocationContext} {function : XFunction}
    {g0 : Interference} (h7 : SpillPicksSpillable context function g0) {first : Nat}
    {s : ColoringState} (hb : SpillBranch s first) (h : SInv context function g0 s) :
    SInv context function g0 (removeNode context function (spillChoice context function s first)
      (freezeMoves context function (spillChoice context function s first) s)) :=
  sInv_spillStep' hb h (h7 s first h hb)

theorem sInv_colorWorklists {context : AllocationContext} {function : XFunction}
    {g0 : Interference} (hsize : g0.costs.size = function.variables.size)
    (h7 : SpillPicksSpillable context function g0) :
    ∀ (s : ColoringState) (hinv : WorkInv s), SInv context function g0 s →
      SInv context function g0 (colorWorklists context function s hinv) := by
  apply colorWorklists_preserves_branch context function
  · intro index s hmin h
    exact sInv_simplifyStep hmin h
  · intro move s _ hmin h
    exact sInv_coalesceMove h hsize hmin
  · intro index s h
    exact sInv_freezeMoves h index
  · intro first s hb h
    exact sInv_spillStep h7 hb h

/-! ## The initial state -/

/-- What `initialMoves` records about its moves. -/
def InitNodes (function : XFunction) (graph : Interference) (X : ColoringState) : Prop :=
  X.activeMoves = {} ∧ X.stack = [] ∧ X.nodeMoves.size = function.variables.size ∧
    ∀ m a b, X.moves[m]? = some (a, b) →
      graph.present.contains a = true ∧ graph.present.contains b = true ∧
        (nm X a).contains m = true ∧ (nm X b).contains m = true

theorem initialMoves_nodes (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hg : GraphOK graph)
    (hasz : graph.adjacency.size = function.variables.size)
    (hpres : ∀ (l r : Nat), (graph.preferences[l]?.getD {}).contains r = true →
      graph.present.contains r = true) :
    InitNodes function graph (initialMoves context function graph) := by
  have key : ∀ (X : ColoringState) (d : Array Nat), InitNodes function graph X →
      InitNodes function graph { X with degrees := d } := fun X d h => h
  unfold initialMoves
  simp only [Id.run_bind]
  refine key _ _ ?_
  refine forIn_id_inv (InitNodes function graph) _ _ ?_ _
    ⟨rfl, rfl, by simp, fun m a b h => by simp at h⟩
  intro left hleft s hs
  refine ⟨_, rfl, ?_⟩
  have hlp : graph.present.contains left = true := (mem_toList_contains _ _).mp hleft
  refine forIn_id_inv (InitNodes function graph) _ _ ?_ _ hs
  intro right hright s hs
  have hrp : graph.present.contains right = true :=
    hpres left right ((mem_toList_contains _ _).mp hright)
  have hln : left < s.nodeMoves.size := by
    rw [hs.2.2.1, ← hasz]; exact hg.present left hlp
  have hrn : right < s.nodeMoves.size := by
    rw [hs.2.2.1, ← hasz]; exact hg.present right hrp
  split
  · next hc =>
    have hlr : left ≠ right := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    repeat' split
    all_goals first
      | exact ⟨_, rfl, hs⟩
      | skip
    all_goals
      refine ⟨_, rfl, hs.1, hs.2.1, by simp [hs.2.2.1], ?_⟩
      intro m a b hm
      have hnm : ∀ y, (((s.nodeMoves.set! left ((s.nodeMoves[left]?.getD {}).insert s.moves.size)).set!
          right ((s.nodeMoves[right]?.getD {}).insert s.moves.size))[y]?.getD {}) =
          if right = y then (nm s right).insert s.moves.size
          else if left = y then (nm s left).insert s.moves.size else nm s y := by
        intro y
        rw [getD_set, getD_set]
        simp only [Array.size_set!]
        by_cases e1 : right = y
        · subst e1; simp [hrn, nm]
        · by_cases e2 : left = y
          · subst e2; simp [hln, e1, nm]
          · simp [e1, e2, nm]
      have grow : ∀ y m', (nm s y).contains m' = true →
          (if right = y then (nm s right).insert s.moves.size
            else if left = y then (nm s left).insert s.moves.size else nm s y).contains m' = true := by
        intro y m' h'
        by_cases e1 : right = y
        · subst e1; simp [contains_ins, h']
        · by_cases e2 : left = y
          · subst e2; simp [e1, contains_ins, h']
          · simp [e1, e2, h']
      simp only [nm, hnm]
      simp only [Array.getElem?_push] at hm
      split at hm
      · next hsz =>
        cases hm
        refine ⟨hlp, hrp, ?_, ?_⟩
        · simp [Ne.symm hlr, contains_ins, hsz]
        · simp [contains_ins, hsz]
      · obtain ⟨h1, h2, h3, h4⟩ := hs.2.2.2 m a b hm
        exact ⟨h1, h2, grow a m h3, grow b m h4⟩
  · exact ⟨_, rfl, hs⟩

theorem sInv_initial (context : AllocationContext) (function : XFunction) (graph : Interference)
    (hg : GraphOK graph) (hasz : graph.adjacency.size = function.variables.size)
    (hpref : graph.preferences.size = function.variables.size)
    (hpres : ∀ (l r : Nat), (graph.preferences[l]?.getD {}).contains r = true →
      graph.present.contains r = true) :
    SInv context function graph (initialColoring context function graph) := by
  obtain ⟨hgr, hact, _⟩ := initialMoves_degrees context function graph
  obtain ⟨n1, n2, _, n4⟩ := initialMoves_nodes context function graph hg hasz hpres
  have hfr := initialColoring_frame context function graph
  have hwin := initialColoring_inv context function graph hpref
  have hF := hwin.forest
  obtain ⟨_, _, _, hshape⟩ := refreshNodes_shape context function
    (initialMoves context function graph).active
    { initialMoves context function graph with simplify := {}, freeze := {}, spill := {} }
  have hI : initialColoring context function graph = _ := hshape
  have ha : (initialColoring context function graph).active =
      (initialMoves context function graph).active := by rw [hI]
  have hst : (initialColoring context function graph).stack = [] := by rw [hI]; exact n2
  have hnm : (initialColoring context function graph).nodeMoves =
      (initialMoves context function graph).nodeMoves := by rw [hI]
  have hpw : ∀ m, pending (initialColoring context function graph) m = true →
      pending (initialMoves context function graph) m = true := by
    intro m h; rw [hI] at h; exact h
  have hg' : (initialColoring context function graph).graph = graph := by rw [hfr.1, hgr]
  have hp' := hfr.2.1
  have hidr : ∀ x, step (initialColoring context function graph).parents x = x := by
    intro x; rw [hp', (initialMoves_spec context function graph).2.1, step_range]
  have hrt : ∀ x, rangeRoot (initialColoring context function graph).parents x = x :=
    fun x => rangeRoot_self hF (hidr x)
  have hpresAct : ∀ a, graph.present.contains a = true →
      Act function (initialColoring context function graph) a := by
    intro a hap
    cases hpa : precolored function a
    · left
      rw [ha, hact]
      have e : (graph.present.foldl (fun (result : IndexSet) index =>
          if precolored function index then result else result.insert index) ({} : IndexSet)) =
          graph.present.foldl (fun (result : IndexSet) index =>
            if !precolored function index then result.insert index else result) ({} : IndexSet) := by
        congr 1; funext r i; cases precolored function i <;> rfl
      rw [e, contains_filterSet]; simp [hap, hpa]
    · exact .inr hpa
  refine ⟨initialColoring_work context function graph, degInv_initial context function graph hg,
    memInv_initial context function graph, hwin, initialColoring_free context function graph,
    by rw [hg']; exact hasz, ?_, ?_, ?_, by rw [hst]; simp, by rw [hst]; simp,
    fun x _ w _ => hidr w, ?_, ?_⟩
  · unfold initialColoring
    exact refreshNodes_noMoves _ _ _ _ fun q _ hq => by simp at hq
  · intro m a b _ hab
    rw [hfr.2.2.2] at hab
    obtain ⟨h1, h2, _, _⟩ := n4 m a b hab
    rw [hrt, hrt]
    exact ⟨hpresAct a h1, hpresAct b h2⟩
  · intro m a b _ hab
    rw [hfr.2.2.2] at hab
    obtain ⟨_, _, h3, h4⟩ := n4 m a b hab
    rw [hrt, hrt, nm, nm, hnm]
    exact ⟨h3, h4⟩
  · intro a b _ _ hab; rw [hg'] at hab ⊢; exact hg.sym a b hab
  · intro pre u post he; rw [hst] at he; simp at he

/-! ## `selectBound` -/

theorem candidates_eq (context : AllocationContext) (function : XFunction) (s : ColoringState)
    (hempty : ∀ x, s.active.contains x = false) (P : List Nat) (u : Nat) :
    candidates context function s P u = candA context function s P.reverse u := by
  unfold candidates candA
  congr 1
  funext x
  unfold blocks blocksA fixedPool
  rw [hempty x]
  rcases hf : (variableInfo function x).fixed with _ | ⟨r | ⟨_, _, _⟩⟩ <;> simp [hf]

theorem selectBoundAux_of_sInv {context : AllocationContext} {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : SInv context function g0 s)
    (hempty : ∀ x, s.active.contains x = false) :
    ∀ (l P : List Nat), s.stack = P.reverse ++ l → selectBoundAux context function s P l = true
  | [], _, _ => rfl
  | u :: rest, P, he => by
      have hsel := h.sel P.reverse u rest he
      have ih := selectBoundAux_of_sInv h hempty rest (u :: P) (by rw [he]; simp)
      simp only [selectBoundAux, Bool.and_eq_true, ih, and_true]
      rw [candidates_eq context function s hempty]
      cases hu : (s.graph.costs[u]?.getD {}).unspillable
      · simp
      · obtain ⟨h1, h2⟩ := hsel hu
        simp [h1, h2]

theorem selectBound_of_sInv {context : AllocationContext} {function : XFunction}
    {g0 : Interference} {s : ColoringState} (h : SInv context function g0 s)
    (hempty : ∀ x, s.active.contains x = false) : selectBound context function s = true :=
  selectBoundAux_of_sInv h hempty s.stack [] (by simp)

/-- **Steps 4–7.** If the spill branch only ever picks spillable nodes, the select stack that
the worklist phase leaves satisfies `selectBound`. -/
theorem selectBound_findColoring_state (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hg : GraphOK graph)
    (hasz : graph.adjacency.size = function.variables.size)
    (hpref : graph.preferences.size = function.variables.size)
    (hcosts : graph.costs.size = function.variables.size)
    (hpres : ∀ (l r : Nat), (graph.preferences[l]?.getD {}).contains r = true →
      graph.present.contains r = true)
    (h7 : SpillPicksSpillable context function graph) :
    selectBound context function (colorWorklists context function
      (initialColoring context function graph) (initialColoring_work context function graph)) = true := by
  have h := sInv_colorWorklists hcosts h7 _ (initialColoring_work context function graph) (sInv_initial context function graph hg hasz hpref hpres)
  exact selectBound_of_sInv h (colorWorklists_inactive context function _ _ h.mem)

/-- `selectBound_findColoring_state` for the graph the allocator builds, given in-range indices. -/
theorem selectBound_buildInterference (cfg : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (L : Liveness) (hb : IndexBounds function L)
    (h7 : SpillPicksSpillable context function (buildInterference cfg function L)) :
    let graph := buildInterference cfg function L
    selectBound context function (colorWorklists context function
      (initialColoring context function graph) (initialColoring_work context function graph)) = true := by
  have hg := buildInterference_gok cfg function L hb
  exact selectBound_findColoring_state context function _ hg.graphOK hg.size hg.psize hg.csize
    hg.ppres h7

/-! ## The other colouring errors -/

theorem forIn_except_ok_prefix {α σ ε : Type} (P : List α → σ → Prop)
    (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ pre x s s', P pre s → g x s = .ok (.yield s') → P (pre ++ [x]) s')
    (hdone : ∀ x s s', g x s ≠ .ok (.done s')) :
    ∀ (l pre : List α) (s s' : σ), P pre s → forIn l s g = .ok s' → P (pre ++ l) s'
  | [], pre, s, s', hP, h => by simp at h; cases h; simpa using hP
  | x :: rest, pre, s, s', hP, h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e => rw [hg] at h; cases h
      | ok step =>
          rw [hg] at h
          cases step with
          | done s'' => exact (hdone x s s'' hg).elim
          | yield s'' =>
              have := forIn_except_ok_prefix P g hstep hdone rest (pre ++ [x]) s'' s'
                (hstep pre x s s'' hP hg) h
              simpa using this

theorem registerPool_ne_nil {context : AllocationContext} (hadm : reservedAdmissible context)
    (t : typ) : (registerPool context (registerClass t)).head? ≠ none := by
  obtain ⟨h0, h1⟩ := registerPool_length_of_reservedWellFormed context hadm
  have : 0 < (registerPool context (registerClass t)).length := by
    simp only [selectPool, show ((0 : Nat) == 2) = false from rfl,
      show ((1 : Nat) == 2) = false from rfl, Bool.false_eq_true, ite_false] at h0 h1
    cases t <;> simp only [registerClass] <;> omega
  intro h
  rw [List.head?_eq_none_iff] at h
  rw [h] at this; simp at this

/-- With an admissible reservation, and every present node represented by a stacked or
precolored node, `assignColors` can only fail on an unspillable node. -/
theorem assignColors_only_unspillable (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (hadm : reservedAdmissible context)
    (hcov : ∀ x, state.graph.present.contains x = true →
      (rangeRoot state.parents x ∈ state.stack ∧ rangeRoot state.parents x < function.variables.size) ∨
        precolored function (rangeRoot state.parents x) = true) :
    ∀ e, assignColors context function state = .error e → e = unspillableError := by
  intro e h
  unfold assignColors at h
  rcases except_bind_error h with h1 | ⟨s1, h1ok, h2⟩
  · refine forIn_except_only (fun e => e = unspillableError) _ ?_ _ _ e h1
    intro x s e he
    obtain ⟨colors, starts⟩ := s
    revert he
    dsimp only
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      unspillableError]
    all_goals (intro h; exact h.symm)
  · -- every stacked or precolored node has a colour after the first loop
    have hcol : ∀ y, (precolored function y = true ∨ (y ∈ state.stack ∧ y < function.variables.size)) →
        ∃ l, s1.1[y]? = some (some l) := by
      have := forIn_except_ok_prefix (fun pre (s : Array (Option loc) × Array Nat) =>
          s.1.size = function.variables.size ∧
          ∀ y, (precolored function y = true ∨ (y ∈ pre ∧ y < function.variables.size)) →
            ∃ l, s.1[y]? = some (some l)) _ ?_ ?_ state.stack [] _ s1 ?_ h1ok
      · intro y hy; exact (this.2 y (by simpa using hy))
      · intro pre x s s' hs hstep
        obtain ⟨colors, starts⟩ := s
        revert hstep
        dsimp only
        repeat' split
        all_goals
          simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
        all_goals
          intro hs'
          subst hs'
          refine ⟨by simp [hs.1], fun y hy => ?_⟩
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          by_cases hxy : x = y
          · subst hxy
            have hxlt : x < colors.size := by
              rw [hs.1]
              rcases hy with hy | ⟨_, hy⟩
              · exact precolored_lt hy
              · exact hy
            simp [hxlt]
          · simp only [hxy, ite_false]
            refine hs.2 y ?_
            rcases hy with hy | ⟨hy, hlt⟩
            · exact .inl hy
            · rcases hy with hy | hy
              · exact .inr ⟨hy, hlt⟩
              · exact absurd hy.symm hxy
      · intro x s s' hstep
        obtain ⟨colors, starts⟩ := s
        revert hstep
        dsimp only
        repeat' split
        all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      · refine ⟨by simp, fun y hy => ?_⟩
        have hy' : precolored function y = true := by simpa using hy
        have hlt := precolored_lt hy'
        unfold precolored variableInfo at hy'
        rw [Array.getElem?_map]
        cases hv : function.variables[y]? with
        | none => rw [hv] at hy'; simp at hy'
        | some v =>
          rw [hv] at hy'
          simp only [Option.getD_some, Option.isSome_iff_exists] at hy'
          obtain ⟨l, hl⟩ := hy'
          exact ⟨l, by simp [hl]⟩
    exfalso
    dsimp only at h2
    rcases except_bind_error h2 with h3 | ⟨s2, _, h4⟩
    · rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
      refine forIn_except_only (fun _ => False) _ ?_ _ _ e h3
      intro x s e he
      revert he
      split
      · simp [pure, Except.pure, bind, Except.bind]
      · next hnone =>
        split
        · next hp =>
          exfalso
          rcases hcov x hp with hc | hc
          · obtain ⟨l, hl⟩ := hcol _ (.inr hc)
            rw [hl] at hnone; simp at hnone
          · obtain ⟨l, hl⟩ := hcol _ (.inl hc)
            rw [hl] at hnone; simp at hnone
        · split
          · simp [pure, Except.pure, bind, Except.bind]
          · next hhead => exact absurd hhead (registerPool_ne_nil hadm _)
    · simp [pure, Except.pure] at h4

end CompCert4Lean.Allocator.Complete.SelectBoundProof
