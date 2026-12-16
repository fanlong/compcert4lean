import CompCert4Lean.Allocator.TargetConstraints
import CompCert4Lean.Allocator.Complete.Measures
import CompCert4Lean.Backend.RTLtyping

namespace CompCert4Lean.Allocator.Complete

open Backend Backend.Registers Lib.Maps
open Foundation.Numbers.Rocq.Coq

def regKey (register : reg) : Nat := PArith.BinPos.Pos.to_nat register

structure Variable where
  type : Common.AST.typ
  fixed : Option Backend.Locations.loc := none

structure RangeInfo where
  before : IndexMap := {}
  after : IndexMap := {}
  uses : IndexMap := {}
  definitions : IndexMap := {}
  successors : List Nat := []
  predecessors : List Nat := []

structure RangeState where
  variables : Array Variable := #[]
  parents : Array Nat := #[]
  entries : Array RangeInfo := #[]

def rangeRoot (parents : Array Nat) (index : Nat) : Nat :=
  let rec search : Nat → Nat → Nat
    | 0, current => current
    | fuel + 1, current =>
        let parent := parents[current]?.getD current
        if parent == current then current else search fuel parent
  search parents.size index

def unifyRanges (left right : Nat) (state : RangeState) : RangeState :=
  let left := rangeRoot state.parents left
  let right := rangeRoot state.parents right
  if left == right then state
  else { state with parents := state.parents.set! (max left right) (min left right) }

def mergeRanges (left right : IndexMap) (state : RangeState) : IndexMap × RangeState :=
  right.foldl (fun (result, state) key value =>
    match result[key]? with
    | none => (result.insert key value, state)
    | some previous => (result, unifyRanges previous value state)) (left, state)

def newRange (type : Common.AST.typ) (state : RangeState) : Nat × RangeState :=
  let index := state.variables.size
  (index, { state with
    variables := state.variables.push { type }
    parents := state.parents.push index })

def addRanges (types : RTLtyping.regenv) (registers : List reg)
    (state : RangeState) : IndexMap × RangeState :=
  registers.foldl (fun (result, state) register =>
    if result.contains (regKey register) then (result, state)
    else
      let (index, state) := newRange (types register) state
      (result.insert (regKey register) index, state)) ({}, state)

def splitAfterStep (accumulated : IndexMap × RangeState) (successor : Nat) : IndexMap × RangeState :=
  mergeRanges accumulated.1 (accumulated.2.entries[successor]?.getD {}).before accumulated.2

def splitAfter (entry : RangeInfo) (state : RangeState) : IndexMap × RangeState :=
  entry.successors.foldl splitAfterStep (entry.after, state)

def unifyDefinitions (entry : RangeInfo) (after : IndexMap) (state : RangeState) : RangeState :=
  entry.definitions.toList.foldl (fun state (key, definition) =>
    match after[key]? with
    | some liveRange => unifyRanges definition liveRange state
    | none => state) state

def splitAcross (entry : RangeInfo) (after : IndexMap) : IndexMap :=
  entry.definitions.foldl (fun result key _ => result.erase key) after

def splitStep (index : Nat) (state : RangeState) : RangeState × Bool :=
  match state.entries[index]? with
  | none => (state, false)
  | some entry =>
      let afterResult := splitAfter entry state
      let after := afterResult.1
      let unified := unifyDefinitions entry after afterResult.2
      let first := mergeRanges entry.before (splitAcross entry after) unified
      let second := mergeRanges first.1 entry.uses first.2
      let before := second.1
      ({ second.2 with entries := second.2.entries.set! index { entry with before, after } },
        before.size != entry.before.size)

section SplitTermination

/-- Every register key that can occur in a live-range map: the keys of all uses. -/
def splitUniverse (state : RangeState) : List Nat :=
  state.entries.toList.flatMap fun entry => entry.uses.keys

def entryOf (state : RangeState) (index : Nat) : RangeInfo := state.entries[index]?.getD {}

/-- Every key of every `before` and `after` map is a use key. -/
def SplitInv (state : RangeState) : Prop :=
  ∀ (index key : Nat), ((entryOf state index).before.contains key = true ∨
    (entryOf state index).after.contains key = true) → key ∈ splitUniverse state

def splitPotential (state : RangeState) : Nat :=
  ((List.range state.entries.size).map fun index =>
    (splitUniverse state).countP fun key => !(entryOf state index).before.contains key).sum

theorem mapContains_insert (map : IndexMap) (key value query : Nat) :
    (map.insert key value).contains query = (key == query || map.contains query) := by
  rw [Std.TreeMap.contains_insert]
  congr 1
  cases h : key == query
  · have : key ≠ query := by simpa using h
    simp [this]
  · have : key = query := by simpa using h
    simp [this]

theorem mapContains_erase (map : IndexMap) (key query : Nat) :
    (map.erase key).contains query = true → map.contains query = true := by
  rw [Std.TreeMap.contains_erase]; simp

theorem contains_of_mem_toList (map : IndexMap) (key value : Nat)
    (h : (key, value) ∈ map.toList) : map.contains key = true := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at h
  rw [Std.TreeMap.contains_eq_isSome_getElem?, h]; rfl

theorem unifyRanges_entries (left right : Nat) (state : RangeState) :
    (unifyRanges left right state).entries = state.entries := by
  unfold unifyRanges; dsimp only; split <;> rfl

theorem mergeRanges_spec (left right : IndexMap) (state : RangeState) :
    (mergeRanges left right state).2.entries = state.entries ∧
      ∀ key, (mergeRanges left right state).1.contains key =
        (left.contains key || right.contains key) := by
  unfold mergeRanges
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  suffices ∀ (pairs : List (Nat × Nat)) (result : IndexMap) (state : RangeState),
      (pairs.foldl (fun a b => match a.1[b.1]? with
        | none => (a.1.insert b.1 b.2, a.2)
        | some previous => (a.1, unifyRanges previous b.2 a.2)) (result, state)).2.entries =
          state.entries ∧
      ∀ key, (pairs.foldl (fun a b => match a.1[b.1]? with
        | none => (a.1.insert b.1 b.2, a.2)
        | some previous => (a.1, unifyRanges previous b.2 a.2)) (result, state)).1.contains key =
          (result.contains key || pairs.any (fun pair => pair.1 == key)) by
    obtain ⟨he, hk⟩ := this right.toList left state
    refine ⟨he, fun key => ?_⟩
    rw [hk key]
    congr 1
    cases hc : right.contains key
    · apply Bool.eq_false_iff.mpr
      intro hany
      obtain ⟨⟨k, v⟩, hmem, hkey⟩ := List.any_eq_true.mp hany
      simp at hkey; subst hkey
      have := contains_of_mem_toList right k v hmem
      simp_all
    · apply List.any_eq_true.mpr
      have hsome : right[key]?.isSome = true := by
        rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨(key, v), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv, by simp⟩
  intro pairs
  induction pairs with
  | nil => intro result state; simp
  | cons pair rest ih =>
      intro result state
      simp only [List.foldl_cons]
      cases hfind : result[pair.1]? with
      | none =>
          obtain ⟨he, hk⟩ := ih (result.insert pair.1 pair.2) state
          refine ⟨he, fun key => ?_⟩
          rw [hk key, mapContains_insert]
          simp only [List.any_cons]
          cases pair.1 == key <;> simp
      | some previous =>
          obtain ⟨he, hk⟩ := ih result (unifyRanges previous pair.2 state)
          refine ⟨he.trans (unifyRanges_entries _ _ _), fun key => ?_⟩
          rw [hk key]
          simp only [List.any_cons]
          cases hp : pair.1 == key
          · simp
          · have heq : pair.1 = key := by simpa using hp
            have hc : result.contains key = true := by
              rw [Std.TreeMap.contains_eq_isSome_getElem?, ← heq, hfind]; rfl
            simp [hc]

theorem splitAfter_spec (entry : RangeInfo) (state : RangeState) :
    (splitAfter entry state).2.entries = state.entries ∧
      ∀ key, (splitAfter entry state).1.contains key = true →
        entry.after.contains key = true ∨
          ∃ successor : Nat, (entryOf state successor).before.contains key = true := by
  unfold splitAfter
  suffices ∀ (successors : List Nat) (after : IndexMap) (current : RangeState),
      current.entries = state.entries →
      (successors.foldl splitAfterStep (after, current)).2.entries = state.entries ∧
      ∀ key, (successors.foldl splitAfterStep (after, current)).1.contains key = true →
        after.contains key = true ∨
          ∃ successor : Nat, (entryOf state successor).before.contains key = true by
    exact this entry.successors entry.after state rfl
  intro successors
  induction successors with
  | nil => intro after current hcur; exact ⟨hcur, fun key h => Or.inl h⟩
  | cons successor rest ih =>
      intro after current hcur
      rw [List.foldl_cons]
      obtain ⟨hme, hmk⟩ := mergeRanges_spec after (current.entries[successor]?.getD {}).before current
      have hstep : splitAfterStep (after, current) successor =
          ((mergeRanges after (current.entries[successor]?.getD {}).before current).1,
           (mergeRanges after (current.entries[successor]?.getD {}).before current).2) := rfl
      rw [hstep]
      obtain ⟨he, hk⟩ := ih _ _ (hme.trans hcur)
      refine ⟨he, fun key h => ?_⟩
      rcases hk key h with hm | hs
      · rw [hmk key] at hm
        rcases Bool.or_eq_true_iff.mp hm with ha | hb
        · exact Or.inl ha
        · exact Or.inr ⟨successor, by unfold entryOf; rw [← hcur]; exact hb⟩
      · exact Or.inr hs

theorem unifyDefinitions_entries (entry : RangeInfo) (after : IndexMap) (state : RangeState) :
    (unifyDefinitions entry after state).entries = state.entries := by
  unfold unifyDefinitions
  generalize entry.definitions.toList = pairs
  induction pairs generalizing state with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      split <;> simp [unifyRanges_entries]

theorem across_contains (entry : RangeInfo) (after : IndexMap) (key : Nat) :
    (splitAcross entry after).contains key = true → after.contains key = true := by
  unfold splitAcross
  generalize entry.definitions = definitions
  rw [show definitions.foldl (fun result key _ => result.erase key) after =
      definitions.keys.foldl (fun result key => result.erase key) after from
    Std.TreeMap.foldl_eq_foldl_keys]
  generalize definitions.keys = keys
  induction keys generalizing after with
  | nil => exact id
  | cons head rest ih => intro h; exact mapContains_erase _ _ _ (ih _ h)

theorem nodup_length_le {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (small large : List α), small.Nodup → (∀ x ∈ small, x ∈ large) → small.length ≤ large.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, large, hnodup, hsub => by
      have hx : x ∈ large := hsub x (List.mem_cons_self ..)
      have hrest : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hnot : x ∉ rest := (List.nodup_cons.mp hnodup).1
      have := nodup_length_le rest (large.erase x) hrest (fun y hy => by
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy)))
      rw [List.length_erase_of_mem hx] at this
      have : large.length > 0 := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

theorem size_eq_of_contains (left right : IndexMap)
    (h : ∀ key, left.contains key = right.contains key) : left.size = right.size := by
  rw [← Std.TreeMap.length_keys, ← Std.TreeMap.length_keys]
  have hsub : ∀ (a b : IndexMap), (∀ key, a.contains key = b.contains key) →
      a.keys.length ≤ b.keys.length := by
    intro a b hab
    apply nodup_length_le _ _ Std.TreeMap.nodup_keys
    intro x hx
    rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem] at hx ⊢
    rw [← hab]; exact hx
  exact Nat.le_antisymm (hsub _ _ h) (hsub _ _ (fun key => (h key).symm))

theorem entryOf_set (state : RangeState) (entries : Array RangeInfo) (index query : Nat)
    (info : RangeInfo) (hlt : index < entries.size) :
    entryOf { state with entries := entries.set! index info } query =
      if index = query then info else entryOf { state with entries } query := by
  unfold entryOf
  exact Measures.getD_setIfInBounds _ _ _ _ _ hlt

theorem splitStep_shape (state : RangeState) (index : Nat) (entry : RangeInfo)
    (hentry : state.entries[index]? = some entry) :
    ∃ before after : IndexMap,
      (splitStep index state).1.entries = state.entries.set! index { entry with before, after } ∧
      (splitStep index state).2 = (before.size != entry.before.size) ∧
      (∀ key, entry.before.contains key = true → before.contains key = true) ∧
      (∀ key, before.contains key = true →
        entry.before.contains key = true ∨ after.contains key = true ∨ entry.uses.contains key = true) ∧
      (∀ key, after.contains key = true → entry.after.contains key = true ∨
        ∃ successor : Nat, (entryOf state successor).before.contains key = true) := by
  obtain ⟨hae, hak⟩ := splitAfter_spec entry state
  have hue : (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2).entries =
      state.entries := (unifyDefinitions_entries _ _ _).trans hae
  obtain ⟨h1e, h1k⟩ := mergeRanges_spec entry.before (splitAcross entry (splitAfter entry state).1)
    (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)
  obtain ⟨h2e, h2k⟩ := mergeRanges_spec
    (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).1 entry.uses
    (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).2
  refine ⟨(mergeRanges
    (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).1 entry.uses
    (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).2).1,
    (splitAfter entry state).1, ?_, ?_, ?_, ?_, hak⟩
  · simp only [splitStep, hentry]
    rw [h2e, h1e, hue]
  · simp only [splitStep, hentry]
  · intro key hk
    rw [h2k, h1k]; simp [hk]
  · intro key hk
    rw [h2k, h1k] at hk
    rcases Bool.or_eq_true_iff.mp hk with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (across_contains _ _ _ h))
    · exact Or.inr (Or.inr h)

theorem splitStep_none (state : RangeState) (index : Nat)
    (hentry : state.entries[index]? = none) : splitStep index state = (state, false) := by
  simp [splitStep, hentry]

theorem uses_mem_universe (state : RangeState) (index key : Nat)
    (h : (entryOf state index).uses.contains key = true) : key ∈ splitUniverse state := by
  unfold entryOf at h
  cases hentry : state.entries[index]? with
  | none => rw [hentry] at h; simp at h
  | some entry =>
      rw [hentry] at h
      unfold splitUniverse
      apply List.mem_flatMap.mpr
      obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hentry
      refine ⟨entry, ?_, ?_⟩
      · rw [Array.mem_toList_iff, ← heq]; exact Array.getElem_mem hlt
      · rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]; exact h

theorem splitUniverse_set (state : RangeState) (index : Nat) (entry : RangeInfo)
    (hentry : state.entries[index]? = some entry) (before after : IndexMap) (other : RangeState)
    (hother : other.entries = state.entries.set! index { entry with before, after }) :
    splitUniverse other = splitUniverse state := by
  unfold splitUniverse
  rw [hother]
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hentry
  show (state.entries.setIfInBounds index _).toList.flatMap _ = _
  rw [Array.toList_setIfInBounds]
  exact Measures.flatMap_set_of_eq _ _ _ _ (by simpa using hlt) (by simp [← heq])

theorem splitStep_spec (state : RangeState) (hinv : SplitInv state) (index : Nat) :
    let next := (splitStep index state).1
    next.entries.size = state.entries.size ∧
    splitUniverse next = splitUniverse state ∧
    SplitInv next ∧
    (∀ query, query ≠ index → entryOf next query = entryOf state query) ∧
    (∀ key, (entryOf state index).before.contains key = true →
      (entryOf next index).before.contains key = true) ∧
    ((splitStep index state).2 = false → ∀ key,
      (entryOf next index).before.contains key = (entryOf state index).before.contains key) ∧
    ((splitStep index state).2 = true → ∃ key ∈ splitUniverse state,
      (entryOf next index).before.contains key = true ∧
        (entryOf state index).before.contains key = false) := by
  intro next
  cases hentry : state.entries[index]? with
  | none =>
      have hstep := splitStep_none state index hentry
      have hnext : next = state := by simp only [next, hstep]
      rw [hnext, hstep]
      exact ⟨rfl, rfl, hinv, fun _ _ => rfl, fun _ h => h, fun _ _ => rfl, fun h => by simp at h⟩
  | some entry =>
      obtain ⟨before, after, hentries, hchanged, hgrow, hbefore, hafter⟩ :=
        splitStep_shape state index entry hentry
      have hlt : index < state.entries.size := (Array.getElem?_eq_some_iff.mp hentry).1
      have hold : entryOf state index = entry := by simp [entryOf, hentry]
      have hget : ∀ query, entryOf next query =
          if index = query then { entry with before, after } else entryOf state query := by
        intro query
        unfold entryOf
        show next.entries[query]?.getD {} = _
        rw [hentries]
        exact Measures.getD_setIfInBounds _ _ _ _ _ hlt
      have huniv : splitUniverse next = splitUniverse state :=
        splitUniverse_set state index entry hentry before after next hentries
      have hnew : (entryOf next index) = { entry with before, after } := by
        rw [hget]; simp
      refine ⟨by rw [hentries]; simp, huniv, ?_, ?_, ?_, ?_, ?_⟩
      · intro query key hkey
        rw [huniv]
        rw [hget] at hkey
        split at hkey
        · rename_i hq
          subst hq
          rcases hkey with hb | ha
          · rcases hbefore key hb with h | h | h
            · exact hinv index key (Or.inl (by rw [hold]; exact h))
            · rcases hafter key h with h | ⟨successor, h⟩
              · exact hinv index key (Or.inr (by rw [hold]; exact h))
              · exact hinv successor key (Or.inl h)
            · exact uses_mem_universe state index key (by rw [hold]; exact h)
          · rcases hafter key ha with h | ⟨successor, h⟩
            · exact hinv index key (Or.inr (by rw [hold]; exact h))
            · exact hinv successor key (Or.inl h)
        · exact hinv query key hkey
      · intro query hq
        rw [hget]; simp [Ne.symm hq]
      · intro key hk
        rw [hnew]; rw [hold] at hk; exact hgrow key hk
      · intro hfalse key
        rw [hnew, hold]
        cases hb : before.contains key <;> cases he : entry.before.contains key <;> try rfl
        · have := hgrow key he; simp_all
        · exfalso
          -- same size, superset: membership cannot differ
          have hsize : before.size = entry.before.size := by
            rw [hchanged] at hfalse; simpa using hfalse
          have hsub : ∀ k, entry.before.contains k = true → before.contains k = true := hgrow
          have hlen := nodup_length_le (before.keys) (entry.before.keys) Std.TreeMap.nodup_keys
          -- every key of `before` other than `key` lies in `entry.before`; derive a contradiction
          -- from `entry.before.keys ⊆ before.keys.erase key`.
          have hsmall := nodup_length_le (entry.before.keys) (before.keys.erase key)
            Std.TreeMap.nodup_keys (fun x hx => by
              have hxe : entry.before.contains x = true := by
                rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem] at hx; exact hx
              have hne : x ≠ key := by intro h; subst h; simp_all
              apply (List.mem_erase_of_ne hne).mpr
              rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]
              exact hsub x hxe)
          have hmem : key ∈ before.keys := by
            rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]; exact hb
          rw [List.length_erase_of_mem hmem, Std.TreeMap.length_keys,
            Std.TreeMap.length_keys] at hsmall
          have hpos : before.size > 0 := by
            rw [← Std.TreeMap.length_keys]; exact List.length_pos_of_mem hmem
          omega
      · intro htrue
        apply Classical.byContradiction
        intro hnone
        have hsize : before.size ≠ entry.before.size := by
          rw [hchanged] at htrue; simpa using htrue
        apply hsize
        apply size_eq_of_contains
        intro key
        cases hb : before.contains key <;> cases he : entry.before.contains key <;> try rfl
        · have := hgrow key he; simp_all
        · exfalso
          apply hnone
          refine ⟨key, ?_, by rw [hnew]; exact hb, by rw [hold]; exact he⟩
          have := (splitStep_shape state index entry hentry)
          rcases hbefore key hb with h | h | h
          · simp_all
          · rcases hafter key h with h | ⟨successor, h⟩
            · exact hinv index key (Or.inr (by rw [hold]; exact h))
            · exact hinv successor key (Or.inl h)
          · exact uses_mem_universe state index key (by rw [hold]; exact h)

theorem splitPotential_step (state : RangeState) (hinv : SplitInv state) (index : Nat) :
    (splitStep index state).2 = false →
      splitPotential (splitStep index state).1 = splitPotential state := by
  intro hfalse
  obtain ⟨hsize, huniv, _, hother, _, hsame, _⟩ := splitStep_spec state hinv index
  unfold splitPotential
  rw [hsize, huniv]
  congr 1
  apply List.map_congr_left
  intro query _
  by_cases hq : query = index
  · subst hq; simp [hsame hfalse]
  · rw [hother query hq]

theorem splitPotential_step_lt (state : RangeState) (hinv : SplitInv state) (index : Nat) :
    (splitStep index state).2 = true →
      splitPotential (splitStep index state).1 < splitPotential state := by
  intro htrue
  obtain ⟨hsize, huniv, _, hother, hgrow, _, hnew⟩ := splitStep_spec state hinv index
  obtain ⟨key, hkey, hb, he⟩ := hnew htrue
  have hindex : index < state.entries.size := by
    apply Classical.byContradiction
    intro hge
    have hnone : state.entries[index]? = none := by simp; omega
    rw [splitStep_none state index hnone] at htrue; simp at htrue
  unfold splitPotential
  rw [hsize, huniv]
  refine Measures.sum_map_lt _ _ _ ?_ index (List.mem_range.mpr hindex) ?_
  · intro query _
    by_cases hq : query = index
    · subst hq
      apply Measures.countP_le_of_imp
      intro k _ hk
      cases hp : (entryOf state query).before.contains k
      · rfl
      · have := hgrow k hp; simp_all
    · rw [hother query hq]; exact Nat.le_refl _
  · refine Measures.countP_lt_of_imp _ _ _ ?_ key hkey ?_ ?_
    · intro k _ hk
      cases hp : (entryOf state index).before.contains k
      · rfl
      · have := hgrow k hp; simp_all
    · simp [he]
    · simp [hb]

def splitInitial (state : RangeState) : RangeState :=
  { state with entries := state.entries.map fun entry => { entry with before := entry.uses, after := {} } }

theorem splitInitial_inv (state : RangeState) : SplitInv (splitInitial state) := by
  intro index key hkey
  unfold entryOf at hkey
  cases hentry : (splitInitial state).entries[index]? with
  | none => rw [hentry] at hkey; simp at hkey
  | some entry =>
      rw [hentry] at hkey
      have hentry' := hentry
      simp only [splitInitial, Array.getElem?_map] at hentry'
      cases horig : state.entries[index]? with
      | none => rw [horig] at hentry'; simp at hentry'
      | some original =>
          rw [horig] at hentry'
          simp only [Option.map_some, Option.some.injEq] at hentry'
          subst hentry'
          rcases hkey with hb | ha
          · apply uses_mem_universe (splitInitial state) index key
            unfold entryOf; rw [hentry]; exact hb
          · simp at ha

end SplitTermination

def splitFixpoint (pending : List Nat) (queued : IndexSet) (state : RangeState)
    (hinv : SplitInv state) : RangeState :=
  match pending with
  | [] => state
  | index :: pending =>
      let queued := queued.erase index
      let result := splitStep index state
      have hnext : SplitInv result.1 := (splitStep_spec state hinv index).2.2.1
      if _hchanged : result.2 = true then
        let (pending, queued) :=
          (entryOf result.1 index).predecessors.foldl
            (fun (pending, queued) predecessor =>
              if queued.contains predecessor then (pending, queued)
              else (predecessor :: pending, queued.insert predecessor)) (pending, queued)
        splitFixpoint pending queued result.1 hnext
      else splitFixpoint pending queued result.1 hnext
termination_by (splitPotential state, pending.length)
decreasing_by
  · exact Prod.Lex.left _ _ (splitPotential_step_lt state hinv index _hchanged)
  · apply Prod.Lex.right'
    · exact Nat.le_of_eq (splitPotential_step state hinv index (by simpa using _hchanged))
    · simp

/-- The CFG facts the allocator relies on: the entry point and every successor of every
instruction name an instruction. These are the successor and entry conditions of
`RTLtyping.wt_function` (see `cfgClosed_of_wt`). -/
def CfgClosed (source : RTL.function) : Prop :=
  RTLtyping.valid_successor source source.fn_entrypoint ∧
    ∀ pc instruction, PTree.get pc source.fn_code = some instruction →
      ∀ successor ∈ RTL.successors_instr instruction, RTLtyping.valid_successor source successor

theorem cfgClosed_of_wt (configuration : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (h : RTLtyping.wt_function configuration source types) :
    CfgClosed source := by
  refine ⟨h.wt_entrypoint, fun pc instruction hget successor hmem => ?_⟩
  cases h.wt_instrs pc instruction hget <;> simp [RTL.successors_instr] at hmem <;>
    first
      | (subst hmem; assumption)
      | (rcases hmem with rfl | rfl <;> assumption)
      | (rename_i hall _; exact hall _ hmem)


/-- Whether every successor of every instruction has a compact index. -/
def successorsResolved (indices : Std.HashMap Nat Nat)
    (instructions : Array (RTL.node × RTL.instruction)) : Bool :=
  instructions.toList.all fun pair =>
    (RTL.successors_instr pair.2).all fun successor => indices.contains (regKey successor)

def compactIndices (instructions : Array (RTL.node × RTL.instruction)) : Std.HashMap Nat Nat :=
  instructions.foldl (fun result pair => result.insert (regKey pair.1) result.size) {}

theorem compactIndices_contains (instructions : Array (RTL.node × RTL.instruction))
    (pair : RTL.node × RTL.instruction) (h : pair ∈ instructions.toList) :
    (compactIndices instructions).contains (regKey pair.1) = true := by
  unfold compactIndices
  rw [← Array.foldl_toList]
  generalize instructions.toList = values at h
  suffices ∀ (start : Std.HashMap Nat Nat), (pair ∈ values ∨ start.contains (regKey pair.1) = true) →
      (values.foldl (fun result pair => result.insert (regKey pair.1) result.size) start).contains
        (regKey pair.1) = true from this {} (Or.inl h)
  clear h
  induction values with
  | nil => intro start h; simpa using h
  | cons head tail ih =>
      intro start h
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · right; simp [Std.HashMap.contains_insert]
        · left; exact h
      · right; simp [Std.HashMap.contains_insert, h]

theorem compactIndices_valid (source : RTL.function) (node : RTL.node)
    (h : RTLtyping.valid_successor source node) :
    (compactIndices (PTree.elements source.fn_code).toArray).contains (regKey node) = true := by
  obtain ⟨instruction, hget⟩ := h
  exact compactIndices_contains _ (node, instruction)
    (by rw [List.toList_toArray]; exact PTree.elements_correct_proof source.fn_code node hget)

theorem successorsResolved_of_closed (source : RTL.function) (h : CfgClosed source) :
    successorsResolved (compactIndices (PTree.elements source.fn_code).toArray)
      (PTree.elements source.fn_code).toArray = true := by
  unfold successorsResolved
  rw [List.toList_toArray]
  refine List.all_eq_true.mpr fun pair hpair => List.all_eq_true.mpr fun successor hsuccessor => ?_
  have hget := PTree.elements_complete_proof source.fn_code pair.1 pair.2 hpair
  exact compactIndices_valid source successor (h.2 pair.1 pair.2 hget successor hsuccessor)

theorem entry_resolved (source : RTL.function) (h : CfgClosed source) :
    ((compactIndices (PTree.elements source.fn_code).toArray)[regKey source.fn_entrypoint]?).isSome := by
  rw [Std.HashMap.isSome_getElem?_eq_contains]
  exact compactIndices_valid source _ h.1


theorem entry_findIdx_isSome (source : RTL.function) (hclosed : CfgClosed source) :
    ((PTree.elements source.fn_code).toArray.toList.findIdx?
      (fun pair => regKey pair.1 == regKey source.fn_entrypoint)).isSome := by
  obtain ⟨instruction, hget⟩ := hclosed.1
  rw [List.findIdx?_isSome, List.toList_toArray]
  exact List.any_eq_true.mpr ⟨(source.fn_entrypoint, instruction),
    PTree.elements_correct_proof source.fn_code _ hget, by simp⟩

/-- Live-range splitting proper, once every successor and the entry have compact indices. -/
def splitRanges (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : RangeState × IndexMap := Id.run do
  let initialVariables := X86.Machregs.all_mregs.toArray.map fun register =>
    { type := X86.Machregs.mreg_type register
      fixed := some (.R register) : Variable }
  let mut state : RangeState :=
    { variables := initialVariables
      parents := (List.range initialVariables.size).toArray }
  for (_, instruction) in instructions do
    let (uses, nextState) := addRanges types (RTL.instr_uses instruction) state
    let (definitions, nextState) :=
      addRanges types (RTL.instr_defs instruction).toList nextState
    let successors := (RTL.successors_instr instruction).map fun successor =>
      indices[regKey successor]?.getD 0
    state := { nextState with entries := nextState.entries.push {
      before := uses, uses, definitions, successors } }
  for index in [:state.entries.size] do
    for successor in (state.entries[index]?.getD {}).successors do
      let next := state.entries[successor]?.getD {}
      let updated := { next with predecessors := index :: next.predecessors }
      state := { state with entries := state.entries.set! successor updated }
  let worklist := (List.range state.entries.size).reverse
  -- Before maps start as the use maps and after maps start empty (a no-op on the state
  -- built above, restated so that the fixpoint invariant holds by construction).
  let initial := splitInitial state
  state := splitFixpoint worklist (setOfList worklist) initial (splitInitial_inv state)
  let (parameters, nextState) := addRanges types source.fn_params state
  let (_, nextState) := mergeRanges parameters (state.entries[entry]?.getD {}).before nextState
  return (nextState, parameters)

def splitLiveRanges (source : RTL.function) (types : RTLtyping.regenv)
    : Except String (RangeState × IndexMap × Array (RTL.node × RTL.instruction)) := do
  let instructions := (PTree.elements source.fn_code).toArray
  let indices := compactIndices instructions
  unless successorsResolved indices instructions do throw "RTL successor has no instruction"
  let some entry := indices[regKey source.fn_entrypoint]? |
    throw "RTL entry point has no instruction"
  let (state, parameters) := splitRanges source types instructions indices entry
  return (state, parameters, instructions)

/-- Splitting fails only on a CFG with a dangling successor or entry point. -/
theorem splitLiveRanges_ok (source : RTL.function) (types : RTLtyping.regenv)
    (hclosed : CfgClosed source) :
    ∃ result, splitLiveRanges source types = .ok result := by
  unfold splitLiveRanges
  have hresolved := successorsResolved_of_closed source hclosed
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp (entry_resolved source hclosed)
  simp only [hresolved, hentry]
  exact ⟨_, rfl⟩

end CompCert4Lean.Allocator.Complete
