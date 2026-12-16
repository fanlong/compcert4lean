import CompCert4Lean.Allocator.Complete.BudgetAnnotation
import CompCert4Lean.Allocator.Complete.AnnotationEdges
import CompCert4Lean.Allocator.Complete.Errors

/-!
# Live ranges belong to one RTL register (completeness plan §5.2)

`BudgetAnnotation.rangeOrigins` labels each live-range root with the RTL register it splits, and
fails if a root is reached from two registers. `rangeOrigins_ok` shows it never fails on the
ranges `splitLiveRanges` returns, so `annotation` succeeds on every allocation trace
(`trace_annotation_ok`).

The invariant (`Owned`) is an owner labelling of range indices: every map entry `key ↦ index`
has owner `key` at `index`, parent links preserve owners, and indices past the end have none.
Owners are constant along parent chains, so a root has the owner of every index below it
(`owner_rangeRoot`). Splitting only unifies two ranges of the same register (`mergeRanges`,
`unifyDefinitions`), and fresh ranges (`newRange`) get a fresh owner.
-/

namespace CompCert4Lean.Allocator.Complete.RangeOrigins

open CompCert4Lean.Allocator.Complete BudgetAnnotation
open CompCert4Lean.Backend CompCert4Lean.Backend.Registers

/-! ## The invariant -/

/-- Every entry `key ↦ index` of `m` has owner `key` at `index`. -/
def Good (owner : Nat → Option Nat) (m : IndexMap) : Prop :=
  ∀ k i, m[k]? = some i → owner i = some k

def EntryGood (owner : Nat → Option Nat) (e : RangeInfo) : Prop :=
  Good owner e.before ∧ Good owner e.after ∧ Good owner e.uses ∧ Good owner e.definitions

structure Owned (owner : Nat → Option Nat) (s : RangeState) : Prop where
  sizes : s.variables.size = s.parents.size
  link : ∀ i : Nat, owner (s.parents[i]?.getD i) = owner i
  bound : ∀ i (h : i < s.parents.size), s.parents[i] < s.parents.size
  fresh : ∀ i : Nat, s.parents.size ≤ i → owner i = none
  entries : ∀ j : Nat, EntryGood owner (s.entries[j]?.getD {})
  /-- Owned indices are range variables, which are not fixed. -/
  unfixed : ∀ i k (v : Variable), owner i = some k → s.variables[i]? = some v → v.fixed = none

def Extends (owner owner' : Nat → Option Nat) : Prop := ∀ i k, owner i = some k → owner' i = some k

theorem Extends.refl (owner : Nat → Option Nat) : Extends owner owner := fun _ _ h => h

theorem Extends.trans {a b c : Nat → Option Nat} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := fun i k h => h2 i k (h1 i k h)

theorem Good.mono {owner owner' : Nat → Option Nat} {m : IndexMap} (h : Good owner m)
    (he : Extends owner owner') : Good owner' m := fun k i hk => he i k (h k i hk)

theorem EntryGood.mono {owner owner' : Nat → Option Nat} {e : RangeInfo} (h : EntryGood owner e)
    (he : Extends owner owner') : EntryGood owner' e :=
  ⟨h.1.mono he, h.2.1.mono he, h.2.2.1.mono he, h.2.2.2.mono he⟩

theorem good_empty (owner : Nat → Option Nat) : Good owner {} := fun k i h => by simp at h

theorem entryGood_empty (owner : Nat → Option Nat) : EntryGood owner {} :=
  ⟨good_empty _, good_empty _, good_empty _, good_empty _⟩

theorem good_insert {owner : Nat → Option Nat} {m : IndexMap} (h : Good owner m) {k i : Nat}
    (hk : owner i = some k) : Good owner (m.insert k i) := by
  intro k' i' h'
  rw [Std.TreeMap.getElem?_insert] at h'
  split at h'
  · next heq => cases h'; simp at heq; subst heq; exact hk
  · exact h k' i' h'

theorem good_erase {owner : Nat → Option Nat} {m : IndexMap} (h : Good owner m) (k : Nat) :
    Good owner (m.erase k) := by
  intro k' i' h'
  rw [Std.TreeMap.getElem?_erase] at h'
  split at h'
  · cases h'
  · exact h k' i' h'

theorem good_of_mem {owner : Nat → Option Nat} {m : IndexMap} (h : Good owner m) {k i : Nat}
    (hm : (k, i) ∈ m.toList) : owner i = some k :=
  h k i (Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hm)

/-! ## Roots keep owners -/

theorem owner_search {owner : Nat → Option Nat} {p : Array Nat}
    (hlink : ∀ i, owner (p[i]?.getD i) = owner i) :
    ∀ fuel i, owner (rangeRoot.search p fuel i) = owner i := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ n ih =>
      intro i
      simp only [rangeRoot.search]
      split
      · rfl
      · rw [ih, hlink]

theorem owner_rangeRoot {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s) (i : Nat) :
    owner (rangeRoot s.parents i) = owner i :=
  owner_search h.link _ i

theorem search_lt {p : Array Nat} (hb : ∀ i (h : i < p.size), p[i] < p.size) :
    ∀ fuel i, i < p.size → rangeRoot.search p fuel i < p.size := by
  intro fuel
  induction fuel with
  | zero => intro i hi; exact hi
  | succ n ih =>
      intro i hi
      simp only [rangeRoot.search]
      split
      · exact hi
      · apply ih
        rw [Array.getElem?_eq_getElem hi]
        exact hb i hi

theorem search_ge {p : Array Nat} :
    ∀ fuel i, p.size ≤ i → rangeRoot.search p fuel i = i := by
  intro fuel
  induction fuel with
  | zero => intro i _; rfl
  | succ n ih =>
      intro i hi
      simp only [rangeRoot.search]
      rw [Array.getElem?_eq_none hi]
      simp

/-! ## Union keeps the invariant -/

theorem unify_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s) {l r : Nat}
    (hlr : owner l = owner r) : Owned owner (unifyRanges l r s) := by
  unfold unifyRanges
  dsimp only
  split
  · exact h
  · have ha := owner_rangeRoot h l
    have hb := owner_rangeRoot h r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h.sizes]
    · intro i
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      have hmin : owner (min (rangeRoot s.parents l) (rangeRoot s.parents r)) =
          owner (max (rangeRoot s.parents l) (rangeRoot s.parents r)) := by
        rcases Nat.le_total (rangeRoot s.parents l) (rangeRoot s.parents r) with hle | hle
        · rw [Nat.min_eq_left hle, Nat.max_eq_right hle, ha, hb, hlr]
        · rw [Nat.min_eq_right hle, Nat.max_eq_left hle, ha, hb, hlr]
      split
      · next hi =>
        subst hi
        split
        · exact hmin
        · rfl
      · exact h.link i
    · intro i hi
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hi ⊢
      rw [Array.getElem_setIfInBounds]
      split
      · next hm =>
        have := h.bound _ (hm ▸ hi)
        omega
      · exact h.bound i hi
    · intro i hi
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hi
      exact h.fresh i hi
    · exact h.entries
    · exact h.unfixed

theorem merge_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    {left right : IndexMap} (hl : Good owner left) (hr : Good owner right) :
    Owned owner (mergeRanges left right s).2 ∧ Good owner (mergeRanges left right s).1 := by
  unfold mergeRanges
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have hpairs : ∀ p ∈ right.toList, owner p.2 = some p.1 := fun p hp => good_of_mem hr hp
  generalize right.toList = pairs at hpairs
  induction pairs generalizing left s with
  | nil => exact ⟨h, hl⟩
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp := hpairs p (by simp)
      have hrest := fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
      split
      · exact ih h (good_insert hl hp) hrest
      · next previous hprev =>
        exact ih (unify_owned h ((hl _ _ hprev).trans hp.symm)) hl hrest

theorem merge_entries (left right : IndexMap) (s : RangeState) :
    (mergeRanges left right s).2.entries = s.entries := (mergeRanges_spec left right s).1

/-! ## Fresh ranges -/

theorem newRange_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    (k : Nat) (ty : Common.AST.typ) :
    let owner' := fun i => if i = s.parents.size then some k else owner i
    Extends owner owner' ∧ owner' (newRange ty s).1 = some k ∧ Owned owner' (newRange ty s).2 := by
  intro owner'
  have hext : Extends owner owner' := by
    intro i k' hi
    simp only [owner']
    split
    · next he => rw [h.fresh i (by omega)] at hi; cases hi
    · exact hi
  refine ⟨hext, by simp [owner', newRange, h.sizes], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [newRange, h.sizes]
  · intro i
    simp only [newRange, h.sizes, owner', Array.getElem?_push]
    split
    · next he => subst he; simp
    · next hne =>
      by_cases hi : i < s.parents.size
      · rw [Array.getElem?_eq_getElem hi]
        simp only [Option.getD_some]
        have hb := h.bound i hi
        have hl := h.link i
        rw [Array.getElem?_eq_getElem hi] at hl
        simp only [Option.getD_some] at hl
        simp only [Nat.ne_of_lt hb, ↓reduceIte, hl]
      · rw [Array.getElem?_eq_none (by omega)]
        simp [hne]
  · intro i hi
    simp only [newRange, h.sizes, Array.size_push] at hi ⊢
    rw [Array.getElem_push]
    split
    · have := h.bound i (by assumption); omega
    · omega
  · intro i hi
    simp only [newRange, h.sizes, Array.size_push] at hi
    simp only [owner']
    simp only [show ¬ i = s.parents.size by omega, ↓reduceIte]
    exact h.fresh i (by omega)
  · intro j
    exact (h.entries j).mono hext
  · intro i k' v hi hv
    simp only [newRange, Array.getElem?_push] at hv
    simp only [owner'] at hi
    split at hv
    · cases hv; rfl
    · rename_i hne
      simp only [show ¬ i = s.parents.size by rw [← h.sizes]; exact hne, ↓reduceIte] at hi
      exact h.unfixed i k' v hi hv

theorem newRange_entries (ty : Common.AST.typ) (s : RangeState) :
    (newRange ty s).2.entries = s.entries := rfl

theorem addRanges_owned (types : RTLtyping.regenv) (registers : List reg) {owner : Nat → Option Nat}
    {s : RangeState} (h : Owned owner s) :
    ∃ owner', Extends owner owner' ∧ Owned owner' (addRanges types registers s).2 ∧
      Good owner' (addRanges types registers s).1 ∧
      (addRanges types registers s).2.entries = s.entries := by
  unfold addRanges
  suffices ∀ (regs : List reg) (result : IndexMap) (st : RangeState) (o : Nat → Option Nat),
      Extends owner o → Owned o st → Good o result → st.entries = s.entries →
      ∃ owner', Extends owner owner' ∧
        Owned owner' (regs.foldl (fun (acc : IndexMap × RangeState) register =>
          if acc.1.contains (regKey register) then acc
          else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
            (newRange (types register) acc.2).2)) (result, st)).2 ∧
        Good owner' (regs.foldl (fun (acc : IndexMap × RangeState) register =>
          if acc.1.contains (regKey register) then acc
          else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
            (newRange (types register) acc.2).2)) (result, st)).1 ∧
        (regs.foldl (fun (acc : IndexMap × RangeState) register =>
          if acc.1.contains (regKey register) then acc
          else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
            (newRange (types register) acc.2).2)) (result, st)).2.entries = s.entries by
    exact this registers {} s owner (Extends.refl _) h (good_empty _) rfl
  intro regs
  induction regs with
  | nil => intro result st o he ho hg hs; exact ⟨o, he, ho, hg, hs⟩
  | cons register rest ih =>
      intro result st o he ho hg hs
      simp only [List.foldl_cons]
      split
      · exact ih result st o he ho hg hs
      · obtain ⟨hext, hk, hown⟩ := newRange_owned ho (regKey register) (types register)
        exact ih _ _ _ (he.trans hext) hown (good_insert (hg.mono hext) hk) hs

/-! ## One splitting step -/

theorem entries_set_good {owner : Nat → Option Nat} {entries : Array RangeInfo}
    (h : ∀ j : Nat, EntryGood owner (entries[j]?.getD {})) (index : Nat) {e : RangeInfo}
    (he : EntryGood owner e) : ∀ j : Nat, EntryGood owner ((entries.set! index e)[j]?.getD {}) := by
  intro j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · split
    · exact he
    · exact entryGood_empty _
  · exact h j

theorem withEntries_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    {entries : Array RangeInfo} (he : ∀ j : Nat, EntryGood owner (entries[j]?.getD {})) :
    Owned owner { s with entries } :=
  ⟨h.sizes, h.link, h.bound, h.fresh, he, h.unfixed⟩

theorem splitAfter_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    {e : RangeInfo} (he : Good owner e.after) :
    Owned owner (splitAfter e s).2 ∧ Good owner (splitAfter e s).1 ∧
      (splitAfter e s).2.entries = s.entries := by
  unfold splitAfter
  generalize e.successors = succs
  induction succs generalizing e s with
  | nil => exact ⟨h, he, rfl⟩
  | cons succ rest ih =>
      simp only [List.foldl_cons]
      have hm := merge_owned h he (h.entries succ).1
      have hme := merge_entries e.after (s.entries[succ]?.getD {}).before s
      obtain ⟨h1, h2, h3⟩ := ih (e := { e with after := (mergeRanges e.after
        (s.entries[succ]?.getD {}).before s).1 }) hm.1 hm.2
      refine ⟨h1, h2, h3.trans hme⟩

theorem unifyDefinitions_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    {e : RangeInfo} (hd : Good owner e.definitions) {after : IndexMap} (ha : Good owner after) :
    Owned owner (unifyDefinitions e after s) := by
  unfold unifyDefinitions
  have hpairs : ∀ p ∈ e.definitions.toList, owner p.2 = some p.1 := fun p hp => good_of_mem hd hp
  generalize e.definitions.toList = pairs at hpairs
  induction pairs generalizing s with
  | nil => exact h
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hrest := fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
      split
      · next lr hlr =>
        exact ih (unify_owned h ((hpairs p (by simp)).trans (ha _ _ hlr).symm)) hrest
      · exact ih h hrest

theorem splitAcross_good {owner : Nat → Option Nat} (e : RangeInfo) {after : IndexMap}
    (ha : Good owner after) : Good owner (splitAcross e after) := by
  unfold splitAcross
  generalize e.definitions = definitions
  rw [show definitions.foldl (fun result key _ => result.erase key) after =
      definitions.keys.foldl (fun result key => result.erase key) after from
    Std.TreeMap.foldl_eq_foldl_keys]
  generalize definitions.keys = keys
  induction keys generalizing after with
  | nil => exact ha
  | cons k rest ih => exact ih (good_erase ha k)

theorem splitStep_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s)
    (index : Nat) : Owned owner (splitStep index s).1 := by
  unfold splitStep
  split
  · exact h
  · next entry hentry =>
    have he : EntryGood owner entry := by simpa [hentry] using h.entries index
    dsimp only
    obtain ⟨a1, a2, a3⟩ := splitAfter_owned h he.2.1
    have u := unifyDefinitions_owned a1 he.2.2.2 a2
    have m1 := merge_owned u he.1 (splitAcross_good entry a2)
    have m2 := merge_owned m1.1 m1.2 he.2.2.1
    refine withEntries_owned m2.1 (entries_set_good m2.1.entries index ⟨m2.2, a2, he.2.2.1, he.2.2.2⟩)

theorem splitFixpoint_owned {owner : Nat → Option Nat} (pending : List Nat) (queued : IndexSet)
    (s : RangeState) (hinv : SplitInv s) (h : Owned owner s) :
    Owned owner (splitFixpoint pending queued s hinv) := by
  fun_induction splitFixpoint pending queued s hinv with
  | case1 => exact h
  | case2 => rename_i ih; exact ih (splitStep_owned h _)
  | case3 => rename_i ih; exact ih (splitStep_owned h _)

/-! ## Live-range splitting -/

def phase1 (types : RTLtyping.regenv) (instructions : Array (RTL.node × RTL.instruction))
    (indices : Std.HashMap Nat Nat) : RangeState := Id.run do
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
  return state

def phase2 (state : RangeState) : RangeState := Id.run do
  let mut state := state
  for index in [:state.entries.size] do
    for successor in (state.entries[index]?.getD {}).successors do
      let next := state.entries[successor]?.getD {}
      let updated := { next with predecessors := index :: next.predecessors }
      state := { state with entries := state.entries.set! successor updated }
  return state

theorem splitRanges_eq (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : splitRanges source types instructions indices entry =
      let s2 := phase2 (phase1 types instructions indices)
      let worklist := (List.range s2.entries.size).reverse
      let s3 := splitFixpoint worklist (setOfList worklist) (splitInitial s2) (splitInitial_inv s2)
      let (parameters, nextState) := addRanges types source.fn_params s3
      let (_, nextState) := mergeRanges parameters (s3.entries[entry]?.getD {}).before nextState
      (nextState, parameters) := rfl

def initialVariables : Array Variable :=
  X86.Machregs.all_mregs.toArray.map (fun register =>
    { type := X86.Machregs.mreg_type register, fixed := some (.R register) })

theorem initial_owned :
    Owned (fun _ => none)
      (RangeState.mk initialVariables (List.range initialVariables.size).toArray #[]) :=
  ⟨by simp, fun _ => rfl, fun i hi => by simp at hi ⊢; exact hi, fun _ _ => rfl,
    fun j => by simpa using entryGood_empty _, fun _ _ _ h => by cases h⟩

theorem phase1Fold_owned (types : RTLtyping.regenv) (indices : Std.HashMap Nat Nat) :
    ∀ (l : List (RTL.node × RTL.instruction)) (s0 : RangeState) (o : Nat → Option Nat),
      Owned o s0 → ∃ o', Owned o' (l.foldl (fun b a =>
        { variables := (addRanges types (RTL.instr_defs a.snd).toList
              (addRanges types (RTL.instr_uses a.snd) b).snd).snd.variables,
          parents := (addRanges types (RTL.instr_defs a.snd).toList
              (addRanges types (RTL.instr_uses a.snd) b).snd).snd.parents,
          entries := (addRanges types (RTL.instr_defs a.snd).toList
              (addRanges types (RTL.instr_uses a.snd) b).snd).snd.entries.push
            { before := (addRanges types (RTL.instr_uses a.snd) b).fst,
              uses := (addRanges types (RTL.instr_uses a.snd) b).fst,
              definitions := (addRanges types (RTL.instr_defs a.snd).toList
                (addRanges types (RTL.instr_uses a.snd) b).snd).fst,
              successors := List.map (fun successor => indices[regKey successor]?.getD 0)
                (RTL.successors_instr a.snd) } }) s0) := by
  intro l
  induction l with
  | nil => intro s0 o h; exact ⟨o, h⟩
  | cons p rest ih =>
      intro s0 o hinit
      simp only [List.foldl_cons]
      obtain ⟨o1, e1, h1, g1, n1⟩ := addRanges_owned types (RTL.instr_uses p.2) hinit
      obtain ⟨o2, e2, h2, g2, n2⟩ := addRanges_owned types (RTL.instr_defs p.2).toList h1
      refine ih _ o2 (withEntries_owned h2 fun j => ?_)
      rw [Array.getElem?_push]
      split
      · exact ⟨g1.mono e2, good_empty _, g1.mono e2, g2⟩
      · exact h2.entries j

theorem phase1_owned (types : RTLtyping.regenv) (instructions : Array (RTL.node × RTL.instruction))
    (indices : Std.HashMap Nat Nat) : ∃ owner, Owned owner (phase1 types instructions indices) := by
  unfold phase1
  simp only [Id.run_bind, Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList]
  generalize instructions.toList = l
  exact phase1Fold_owned types indices l _ _ initial_owned

theorem phase2_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s) :
    Owned owner (phase2 s) := by
  unfold phase2
  simp only [Id.run_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  refine AnnotationEdges.forIn_id_all (Owned owner) _ _ (fun index st hst => ?_) s h
  refine AnnotationEdges.forIn_id_all (Owned owner) _ _ (fun successor st hst => ?_) st hst
  exact withEntries_owned hst (entries_set_good hst.entries successor
    (hst.entries successor))

theorem splitInitial_owned {owner : Nat → Option Nat} {s : RangeState} (h : Owned owner s) :
    Owned owner (splitInitial s) := by
  refine withEntries_owned h fun j => ?_
  rw [Array.getElem?_map]
  cases hj : s.entries[j]? with
  | none => exact entryGood_empty _
  | some e =>
      have he : EntryGood owner e := by simpa [hj] using h.entries j
      exact ⟨he.2.2.1, good_empty _, he.2.2.1, he.2.2.2⟩

theorem splitRanges_owned (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : ∃ owner, Owned owner (splitRanges source types instructions indices entry).1 ∧
      Good owner (splitRanges source types instructions indices entry).2 := by
  rw [splitRanges_eq]
  obtain ⟨o, h1⟩ := phase1_owned types instructions indices
  have h3 := splitFixpoint_owned (List.range
    (phase2 (phase1 types instructions indices)).entries.size).reverse (setOfList (List.range
    (phase2 (phase1 types instructions indices)).entries.size).reverse) _ (splitInitial_inv _)
    (splitInitial_owned (phase2_owned h1))
  obtain ⟨o', e', h4, g4, n4⟩ := addRanges_owned types source.fn_params h3
  have hb := ((h3.entries entry).mono e').1
  have hm := (merge_owned h4 g4 hb).1
  dsimp only
  exact ⟨o', hm, g4⟩

theorem splitLiveRanges_owned {source : RTL.function} {types : RTLtyping.regenv}
    {st : RangeState} {params : IndexMap} {instrs : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges source types = .ok (st, params, instrs)) :
    ∃ owner, Owned owner st ∧ Good owner params := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, -⟩ := h
       exact splitRanges_owned _ _ _ _ _)
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | cases h

/-! ## Range origins -/

theorem rangeOrigins_ok {t : Trace} {owner : Nat → Option Nat} (h : Owned owner t.ranges)
    (hp : Good owner t.parameters) : ∃ origin, rangeOrigins t = .ok origin := by
  have hmaps : ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
      Good owner m := by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hp
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hg := h.entries j
      rw [Array.getElem?_eq_getElem (by simpa using hj)] at hg
      simp only [Option.getD_some, Array.getElem_toList] at hg hm ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hg.1
      · exact hg.2.1
      · exact hg.2.2.1
      · exact hg.2.2.2
  let Inv : Array (List Nat) → Prop := fun origin =>
    ∀ r l, origin[r]? = some l → l = [] ∨ ∃ k, l = [k] ∧ owner r = some k
  have hinit : Inv (Array.replicate t.function.variables.size []) := by
    intro r l hl
    rw [Array.getElem?_replicate] at hl
    split at hl
    · cases hl; exact .inl rfl
    · cases hl
  have ho : Outcome [] Inv (rangeOrigins t) := by
    unfold rangeOrigins
    refine Outcome.bind (Outcome.forIn Inv _ _ _ hinit fun m hm origin hinv => ?_)
      fun o ho => Outcome.pure ho
    refine Outcome.bind (Outcome.forIn Inv _ _ _ hinv fun p hp' origin hinv => ?_)
      fun o ho => Outcome.pure ho
    obtain ⟨key, index⟩ := p
    have hown : owner (rangeRoot t.ranges.parents index) = some key :=
      (owner_rangeRoot h index).trans (good_of_mem (hmaps m hm) hp')
    dsimp only
    split
    · next hr =>
      refine Outcome.pure fun r l hl => ?_
      simp only [ForInStep.value, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl
      split at hl
      · next he =>
        split at hl
        · cases hl; exact .inr ⟨key, rfl, he ▸ hown⟩
        · cases hl
      · exact hinv r l hl
    · next previous hr =>
      split
      · next hne =>
        exfalso
        rcases hinv _ _ hr with h1 | ⟨k, h1, h2⟩
        · cases h1
        · simp only [List.cons.injEq, and_true] at h1
          subst h1
          rw [hown] at h2
          cases h2
          simp at hne
      · exact Outcome.pure hinv
    · exact Outcome.pure hinv
  cases hr : rangeOrigins t with
  | ok o => exact ⟨o, rfl⟩
  | error m => rw [hr] at ho; cases ho

/-! ## The annotation succeeds -/

theorem annotation_ok (t : Trace) (origin : Array (List Nat)) (ho : rangeOrigins t = .ok origin) :
    ∃ ann, annotation t = .ok ann := by
  unfold annotation
  simp only [ho, bind, Except.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · next err h =>
    refine absurd h (AnnotationEdges.forIn_ne_error _ _ (fun x hx s => ?_) _ _)
    have hlt : x < t.function.blocks.size := by
      simp [Std.Legacy.Range.size, List.mem_range'] at hx; omega
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨block, hblock⟩ : ∃ b, t.function.blocks[x]? = some b :=
        ⟨_, Array.getElem?_eq_getElem hlt⟩
      rw [hblock]
      simp only
      obtain ⟨e1, he1⟩ := AnnotationEdges.equationsOf_ok t origin
        ((holdsAtBlocks t origin).fst[x]?.getD ∅) (t.liveness.before[x]?.getD ∅)
        (toString "node " ++ toString (regKey block.source) ++ " (start)")
      obtain ⟨e2, he2⟩ := AnnotationEdges.equationsOf_ok t origin
        ((holdsAtBlocks t origin).snd[x]?.getD ∅) (t.liveness.after[x]?.getD ∅)
        (toString "node " ++ toString (regKey block.source) ++ " (end)")
      rw [he1, he2]
      exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem trace_split {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∃ types instrs, splitLiveRanges source types = .ok (t.ranges, t.parameters, instrs) := by
  unfold allocateTrace at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · next types _ =>
    cases hs : splitLiveRanges source types with
    | error e => rw [hs] at h; cases h
    | ok p =>
        obtain ⟨ranges, parameters, instrs⟩ := p
        rw [hs] at h
        simp only at h
        repeat' split at h
        all_goals (try cases h)
        all_goals exact ⟨types, instrs, hs⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **The annotation of every allocation trace succeeds.** -/
theorem trace_annotation_ok {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∃ ann, annotation t = .ok ann := by
  obtain ⟨types, instrs, hs⟩ := trace_split h
  obtain ⟨owner, ho, hg⟩ := splitLiveRanges_owned hs
  obtain ⟨origin, hor⟩ := rangeOrigins_ok ho hg
  exact annotation_ok t origin hor

end CompCert4Lean.Allocator.Complete.RangeOrigins
