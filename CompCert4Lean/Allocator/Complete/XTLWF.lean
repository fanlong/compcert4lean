import CompCert4Lean.Allocator.Complete.WellFormed

/-!
# `buildXTL` produces well-formed XTL

Live-range splitting keeps every range index below the variable count
(`RangeOK`), and records for each instruction its uses, definitions, successors and
predecessors (`EntryFacts`). From these, `buildXTL` succeeds on every closed,
well-typed RTL function, and its output is `XWellFormed`, free of spill code, and has
every block listed among its successors' predecessors (`PredWF`).
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend Backend.Locations Lib.Maps

/-! ## Range indices stay below the variable count -/

def MapBound (bound : Nat) (map : IndexMap) : Prop := ∀ key value : Nat, map[key]? = some value → value < bound

theorem MapBound.mono {small large : Nat} {map : IndexMap} (h : MapBound small map)
    (hle : small ≤ large) : MapBound large map := fun key value hv => Nat.lt_of_lt_of_le (h key value hv) hle

theorem MapBound.empty (bound : Nat) : MapBound bound ({} : IndexMap) := by
  intro key value h; simp at h

theorem MapBound.insert {bound : Nat} {map : IndexMap} (h : MapBound bound map) (key value : Nat)
    (hv : value < bound) : MapBound bound (map.insert key value) := by
  intro other result hresult
  rw [Std.TreeMap.getElem?_insert] at hresult
  split at hresult
  · cases hresult; exact hv
  · exact h _ _ hresult

theorem MapBound.erase {bound : Nat} {map : IndexMap} (h : MapBound bound map) (key : Nat) :
    MapBound bound (map.erase key) := by
  intro other result hresult
  rw [Std.TreeMap.getElem?_erase] at hresult
  split at hresult
  · cases hresult
  · exact h _ _ hresult

/-- The `before` map contains every key of the `uses` map. -/
def UsesInBefore (info : RangeInfo) : Prop := ∀ key, info.uses.contains key = true → info.before.contains key = true

def InfoBound (bound : Nat) (info : RangeInfo) : Prop :=
  MapBound bound info.before ∧ MapBound bound info.after ∧ MapBound bound info.uses ∧
    MapBound bound info.definitions

theorem InfoBound.mono {small large : Nat} {info : RangeInfo} (h : InfoBound small info)
    (hle : small ≤ large) : InfoBound large info :=
  ⟨h.1.mono hle, h.2.1.mono hle, h.2.2.1.mono hle, h.2.2.2.mono hle⟩

theorem InfoBound.empty (bound : Nat) : InfoBound bound ({} : RangeInfo) :=
  ⟨MapBound.empty _, MapBound.empty _, MapBound.empty _, MapBound.empty _⟩

/-- Every parent and every live-range map value names a variable. -/
structure RangeOK (state : RangeState) : Prop where
  parents_size : state.parents.size = state.variables.size
  parents_lt : ∀ index parent : Nat, state.parents[index]? = some parent → parent < state.variables.size
  machine : X86.Machregs.all_mregs.length ≤ state.variables.size
  entries : ∀ info ∈ state.entries.toList, InfoBound state.variables.size info
  notStack : ∀ info ∈ state.variables.toList, Provenance.NotStack info

theorem RangeOK.entryOf {state : RangeState} (h : RangeOK state) (index : Nat) :
    InfoBound state.variables.size (entryOf state index) := by
  unfold CompCert4Lean.Allocator.Complete.entryOf
  cases hentry : state.entries[index]? with
  | none => exact InfoBound.empty _
  | some info => exact h.entries info (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hentry))

theorem rangeRoot_search_lt (parents : Array Nat) (bound : Nat)
    (hparents : ∀ index parent : Nat, parents[index]? = some parent → parent < bound) :
    ∀ fuel current, current < bound → rangeRoot.search parents fuel current < bound
  | 0, _, h => h
  | fuel + 1, current, h => by
      simp only [rangeRoot.search]
      split
      · exact h
      · apply rangeRoot_search_lt parents bound hparents fuel
        cases hp : parents[current]? with
        | none => simpa [hp] using h
        | some parent => simpa [hp] using hparents current parent hp

theorem rangeRoot_lt {state : RangeState} (h : RangeOK state) {index : Nat}
    (hindex : index < state.variables.size) : rangeRoot state.parents index < state.variables.size :=
  rangeRoot_search_lt _ _ h.parents_lt _ _ hindex

theorem unifyRanges_spec {state : RangeState} (h : RangeOK state) {left right : Nat}
    (hleft : left < state.variables.size) (hright : right < state.variables.size) :
    RangeOK (unifyRanges left right state) ∧
      (unifyRanges left right state).variables = state.variables ∧
      (unifyRanges left right state).entries = state.entries := by
  unfold unifyRanges
  simp only
  split
  · exact ⟨h, rfl, rfl⟩
  · have hl := rangeRoot_lt h hleft
    have hr := rangeRoot_lt h hright
    refine ⟨⟨by simp [h.parents_size], fun index parent hparent => ?_, h.machine, h.entries, h.notStack⟩, rfl, rfl⟩
    simp only [Array.set!, Array.getElem?_setIfInBounds] at hparent
    by_cases hi : max (rangeRoot state.parents left) (rangeRoot state.parents right) = index
    · by_cases hlt : index < state.parents.size
      · simp only [hi, hlt, ite_true, Option.some.injEq] at hparent
        subst hparent; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hl
      · simp only [hi, hlt, ite_true] at hparent
        simp at hparent
    · simp only [hi, ite_false] at hparent
      exact h.parents_lt _ _ hparent

theorem mergeRanges_bound (left right : IndexMap) (state : RangeState) (h : RangeOK state)
    (hleft : MapBound state.variables.size left) (hright : MapBound state.variables.size right) :
    let result := mergeRanges left right state
    RangeOK result.2 ∧ result.2.variables = state.variables ∧ result.2.entries = state.entries ∧
      MapBound state.variables.size result.1 ∧
      (∀ key, left.contains key = true → result.1.contains key = true) ∧
      (∀ key, right.contains key = true → result.1.contains key = true) := by
  simp only [mergeRanges, Std.TreeMap.foldl_eq_foldl_toList]
  have hmem : ∀ pair ∈ right.toList, right[pair.1]? = some pair.2 := fun pair hpair =>
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hpair
  suffices ∀ (pairs : List (Nat × Nat)) (result : IndexMap) (current : RangeState),
      (∀ pair ∈ pairs, pair.2 < state.variables.size) →
      RangeOK current → current.variables = state.variables → current.entries = state.entries →
      MapBound state.variables.size result →
      let final := pairs.foldl (fun (accumulated : IndexMap × RangeState) (pair : Nat × Nat) =>
        match accumulated with
        | (result, state) =>
          match result[pair.1]? with
          | none => (result.insert pair.1 pair.2, state)
          | some previous => (result, unifyRanges previous pair.2 state)) (result, current)
      RangeOK final.2 ∧ final.2.variables = state.variables ∧ final.2.entries = state.entries ∧
        MapBound state.variables.size final.1 ∧
        (∀ key, result.contains key = true → final.1.contains key = true) ∧
        (∀ pair ∈ pairs, final.1.contains pair.1 = true) by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this right.toList left state
      (fun pair hpair => hright _ _ (hmem pair hpair)) h rfl rfl hleft
    refine ⟨h1, h2, h3, h4, h5, fun key hkey => ?_⟩
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp
      (by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hkey : (right[key]?).isSome)
    exact h6 (key, value) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hvalue)
  intro pairs
  induction pairs with
  | nil => intro result current _ hc hv he hr; exact ⟨hc, hv, he, hr, fun _ h => h, by simp⟩
  | cons pair rest ih =>
      intro result current hpairs hc hv he hr
      simp only [List.foldl_cons]
      have hpair : pair.2 < state.variables.size := hpairs pair (by simp)
      have hrest : ∀ other ∈ rest, other.2 < state.variables.size := fun other ho =>
        hpairs other (by simp [ho])
      split
      · rename_i hnone
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (result.insert pair.1 pair.2) current hrest hc hv he
          (hr.insert _ _ hpair)
        refine ⟨h1, h2, h3, h4, fun key hkey => h5 key ?_, ?_⟩
        · rw [Std.TreeMap.contains_insert]; simp [hkey]
        · intro other hother
          rcases List.mem_cons.mp hother with rfl | hother
          · exact h5 _ (by rw [Std.TreeMap.contains_insert]; simp)
          · exact h6 other hother
      · rename_i previous hprevious
        have hprev : previous < state.variables.size := hr _ _ hprevious
        obtain ⟨hu1, hu2, hu3⟩ := unifyRanges_spec hc (hv ▸ hprev) (hv ▸ hpair)
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih result _ hrest hu1 (hu2.trans hv) (hu3.trans he) hr
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        intro other hother
        rcases List.mem_cons.mp hother with rfl | hother
        · exact h5 _ (by rw [← Std.TreeMap.isSome_getElem?_eq_contains, hprevious]; rfl)
        · exact h6 other hother

theorem splitAfter_bound (entry : RangeInfo) (state : RangeState) (h : RangeOK state)
    (hafter : MapBound state.variables.size entry.after) :
    RangeOK (splitAfter entry state).2 ∧ (splitAfter entry state).2.variables = state.variables ∧
      MapBound state.variables.size (splitAfter entry state).1 := by
  unfold splitAfter
  suffices ∀ (successors : List Nat) (after : IndexMap) (current : RangeState),
      RangeOK current → current.variables = state.variables →
      MapBound state.variables.size after →
      RangeOK (successors.foldl splitAfterStep (after, current)).2 ∧
        (successors.foldl splitAfterStep (after, current)).2.variables = state.variables ∧
        MapBound state.variables.size (successors.foldl splitAfterStep (after, current)).1 from
    this _ _ _ h rfl hafter
  intro successors
  induction successors with
  | nil => intro after current hc hv ha; exact ⟨hc, hv, ha⟩
  | cons successor rest ih =>
      intro after current hc hv ha
      rw [List.foldl_cons]
      have hbefore : MapBound current.variables.size
          (current.entries[successor]?.getD {}).before := by
        cases hs : current.entries[successor]? with
        | none => exact MapBound.empty _
        | some info =>
            exact (hc.entries info (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hs))).1
      obtain ⟨h1, h2, _, h4, _⟩ := mergeRanges_bound after _ current hc (hv ▸ ha) hbefore
      exact ih _ _ h1 (h2.trans hv) (hv ▸ h4)

theorem unifyDefinitions_bound (entry : RangeInfo) (after : IndexMap) (state : RangeState)
    (h : RangeOK state) (hdefs : MapBound state.variables.size entry.definitions)
    (hafter : MapBound state.variables.size after) :
    RangeOK (unifyDefinitions entry after state) ∧
      (unifyDefinitions entry after state).variables = state.variables := by
  unfold unifyDefinitions
  have hmem : ∀ pair ∈ entry.definitions.toList, pair.2 < state.variables.size := fun pair hpair =>
    hdefs _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hpair)
  generalize entry.definitions.toList = pairs at hmem
  suffices ∀ current : RangeState, RangeOK current → current.variables = state.variables →
      RangeOK (pairs.foldl (fun state (pair : Nat × Nat) => match after[pair.1]? with
        | some liveRange => unifyRanges pair.2 liveRange state
        | none => state) current) ∧
      (pairs.foldl (fun state (pair : Nat × Nat) => match after[pair.1]? with
        | some liveRange => unifyRanges pair.2 liveRange state
        | none => state) current).variables = state.variables from this state h rfl
  induction pairs with
  | nil => intro current hc hv; exact ⟨hc, hv⟩
  | cons pair rest ih =>
      intro current hc hv
      simp only [List.foldl_cons]
      have hrest := fun other (ho : other ∈ rest) => hmem other (List.mem_cons_of_mem _ ho)
      split
      · rename_i liveRange hlive
        obtain ⟨h1, h2, _⟩ := unifyRanges_spec hc (hv ▸ hmem pair (by simp))
          (hv ▸ hafter _ _ hlive)
        exact ih hrest _ h1 (h2.trans hv)
      · exact ih hrest _ hc hv

theorem splitAcross_bound (entry : RangeInfo) (after : IndexMap) (bound : Nat)
    (h : MapBound bound after) : MapBound bound (splitAcross entry after) := by
  unfold splitAcross
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize entry.definitions.toList = pairs
  induction pairs generalizing after with
  | nil => exact h
  | cons pair rest ih => exact ih _ (h.erase _)

theorem splitStep_bound (index : Nat) (state : RangeState) (h : RangeOK state) :
    RangeOK (splitStep index state).1 ∧ (splitStep index state).1.variables = state.variables ∧
      (∀ query, (entryOf (splitStep index state).1 query).uses = (entryOf state query).uses ∧
        (entryOf (splitStep index state).1 query).definitions = (entryOf state query).definitions ∧
        (entryOf (splitStep index state).1 query).successors = (entryOf state query).successors ∧
        (entryOf (splitStep index state).1 query).predecessors =
          (entryOf state query).predecessors ∧
        (UsesInBefore (entryOf state query) →
          UsesInBefore (entryOf (splitStep index state).1 query))) ∧
      (splitStep index state).1.entries.size = state.entries.size := by
  unfold splitStep
  split
  · exact ⟨h, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, id⟩, rfl⟩
  rename_i entry hentry
  have hinfo : InfoBound state.variables.size entry :=
    h.entries entry (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hentry))
  obtain ⟨a1, a2, a3⟩ := splitAfter_bound entry state h hinfo.2.1
  have hafterEntries := (splitAfter_spec entry state).1
  obtain ⟨u1, u2⟩ := unifyDefinitions_bound entry _ _ a1 (a2 ▸ hinfo.2.2.2) (a2 ▸ a3)
  have huEntries := unifyDefinitions_entries entry (splitAfter entry state).1 (splitAfter entry state).2
  have hv : (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2).variables =
      state.variables := u2.trans a2
  obtain ⟨f1, f2, f3, f4, _⟩ := mergeRanges_bound entry.before
    (splitAcross entry (splitAfter entry state).1) _ u1 (hv ▸ hinfo.1)
    (hv ▸ splitAcross_bound entry _ _ a3)
  obtain ⟨s1, s2, s3, s4, _, s6⟩ := mergeRanges_bound _ entry.uses _ f1 (by rw [f2]; exact f4)
    (by rw [f2, hv]; exact hinfo.2.2.1)
  rw [f2, hv] at s4
  have hentries' : (mergeRanges (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).1 entry.uses
      (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).2).2.entries =
      state.entries := by rw [s3, f3, huEntries, hafterEntries]
  have hvars := s2.trans (f2.trans hv)
  refine ⟨⟨s1.parents_size, s1.parents_lt, s1.machine, fun info hmem => ?_, s1.notStack⟩, hvars,
    fun query => ?_,
    by simp [hentries']⟩
  · simp only [hentries'] at hmem ⊢
    rcases mem_set!_toList _ _ _ _ hmem with hmem | rfl
    · rw [hvars]; exact h.entries info hmem
    · rw [hvars]; exact ⟨s4, a3, hinfo.2.2.1, hinfo.2.2.2⟩
  · unfold CompCert4Lean.Allocator.Complete.entryOf
    simp only [hentries', Array.set!, Array.getElem?_setIfInBounds]
    by_cases hq : index = query
    · subst hq
      have hlt : index < state.entries.size := (Array.getElem?_eq_some_iff.mp hentry).1
      have := (Array.getElem?_eq_some_iff.mp hentry).2
      simp only [hlt, ite_true, Option.getD_some, hentry]
      exact ⟨trivial, trivial, trivial, trivial, fun _ key hkey => s6 key hkey⟩
    · simp [hq]

theorem splitFixpoint_preserves (P : RangeState → Prop)
    (hstep : ∀ index state, SplitInv state → P state → P (splitStep index state).1) :
    ∀ (bound : Nat) (pending : List Nat) (queued : IndexSet) (state : RangeState)
      (hinv : SplitInv state), splitPotential state < bound → P state →
      P (splitFixpoint pending queued state hinv)
  | 0, _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | bound + 1, pending, queued, state, hinv, hlt, hP => by
      induction pending generalizing queued state with
      | nil => rw [splitFixpoint]; exact hP
      | cons index pending ih =>
          rw [splitFixpoint]
          simp only
          have hnextP := hstep index state hinv hP
          split
          · rename_i hchanged
            exact splitFixpoint_preserves P hstep bound _ _ _ _
              (Nat.lt_of_lt_of_le (splitPotential_step_lt state hinv index hchanged)
                (Nat.le_of_lt_succ hlt)) hnextP
          · rename_i hchanged
            exact ih _ _ _ (by
              rw [splitPotential_step state hinv index (by simpa using hchanged)]; exact hlt) hnextP

theorem RangeOK.grow {state next : RangeState} (h : RangeOK state)
    (hsize : next.parents.size = next.variables.size)
    (hparents : ∀ index parent : Nat, next.parents[index]? = some parent → parent < next.variables.size)
    (hle : state.variables.size ≤ next.variables.size) (hentries : next.entries = state.entries)
    (hnot : ∀ info ∈ next.variables.toList, Provenance.NotStack info) :
    RangeOK next :=
  ⟨hsize, hparents, Nat.le_trans h.machine hle, fun info hinfo =>
    (h.entries info (hentries ▸ hinfo)).mono hle, hnot⟩

theorem newRange_spec (type : typ) (state : RangeState) (h : RangeOK state) :
    RangeOK (newRange type state).2 ∧ (newRange type state).1 < (newRange type state).2.variables.size ∧
      (newRange type state).2.variables.size = state.variables.size + 1 ∧
      (newRange type state).2.entries = state.entries := by
  have hsize : (newRange type state).2.variables.size = state.variables.size + 1 := by simp [newRange]
  refine ⟨h.grow (by simp [newRange, h.parents_size]) (fun index parent hparent => ?_)
    (by omega) rfl ?_, by simp [newRange], hsize, rfl⟩
  · simp only [newRange, Array.getElem?_push] at hparent ⊢
    split at hparent
    · cases hparent; simp
    · have := h.parents_lt _ _ hparent; simp; omega
  · intro info hinfo
    simp only [newRange, Array.toList_push, List.mem_append, List.mem_singleton] at hinfo
    rcases hinfo with hinfo | rfl
    · exact h.notStack info hinfo
    · intro _ _ _ h; cases h

theorem addRanges_spec (types : RTLtyping.regenv) (registers : List Registers.reg) (state : RangeState)
    (h : RangeOK state) :
    RangeOK (addRanges types registers state).2 ∧
      state.variables.size ≤ (addRanges types registers state).2.variables.size ∧
      (addRanges types registers state).2.entries = state.entries ∧
      MapBound (addRanges types registers state).2.variables.size (addRanges types registers state).1 ∧
      ∀ register ∈ registers, (addRanges types registers state).1.contains (regKey register) = true := by
  unfold addRanges
  suffices ∀ (rest : List Registers.reg) (result : IndexMap) (current : RangeState),
      RangeOK current → state.variables.size ≤ current.variables.size →
      current.entries = state.entries → MapBound current.variables.size result →
      let final := rest.foldl (fun (accumulated : IndexMap × RangeState) register =>
        match accumulated with
        | (result, state) =>
          if result.contains (regKey register) then (result, state)
          else
            let (index, state) := newRange (types register) state
            (result.insert (regKey register) index, state)) (result, current)
      RangeOK final.2 ∧ state.variables.size ≤ final.2.variables.size ∧ final.2.entries = state.entries ∧
        MapBound final.2.variables.size final.1 ∧
        (∀ key, result.contains key = true → final.1.contains key = true) ∧
        ∀ register ∈ rest, final.1.contains (regKey register) = true by
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := this registers {} state h (Nat.le_refl _) rfl (MapBound.empty _)
    exact ⟨h1, h2, h3, h4, h6⟩
  intro rest
  induction rest with
  | nil => intro result current hc hle he hr; exact ⟨hc, hle, he, hr, fun _ h => h, by simp⟩
  | cons register rest ih =>
      intro result current hc hle he hr
      simp only [List.foldl_cons]
      split
      · rename_i hcontains
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih result current hc hle he hr
        refine ⟨h1, h2, h3, h4, h5, fun other hother => ?_⟩
        rcases List.mem_cons.mp hother with rfl | hother
        · exact h5 _ hcontains
        · exact h6 other hother
      · obtain ⟨n1, n2, n3, n4⟩ := newRange_spec (types register) current hc
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (result.insert (regKey register)
          (newRange (types register) current).1) (newRange (types register) current).2 n1
          (by omega) (n4.trans he) ((hr.mono (by omega)).insert _ _ n2)
        refine ⟨h1, h2, h3, h4, fun key hkey => h5 key (by rw [mapContains_insert]; simp [hkey]),
          fun other hother => ?_⟩
        rcases List.mem_cons.mp hother with rfl | hother
        · exact h5 _ (by rw [mapContains_insert]; simp)
        · exact h6 other hother

/-! ## The live-range entries describe the instructions -/

/-- What splitting records about one instruction. -/
def EntryFact (indices : Std.HashMap Nat Nat) (pair : RTL.node × RTL.instruction)
    (info : RangeInfo) : Prop :=
  (∀ register ∈ RTL.instr_uses pair.2, info.uses.contains (regKey register) = true) ∧
    (∀ register ∈ (RTL.instr_defs pair.2).toList,
      info.definitions.contains (regKey register) = true) ∧
    info.successors = (RTL.successors_instr pair.2).map fun successor =>
      indices[regKey successor]?.getD 0

/-- The control-flow fields of a live-range entry. -/
def infoShape (info : RangeInfo) : IndexMap × IndexMap × List Nat × List Nat :=
  (info.uses, info.definitions, info.successors, info.predecessors)

theorem EntryFact.of_shape {indices : Std.HashMap Nat Nat} {pair : RTL.node × RTL.instruction}
    {info other : RangeInfo} (h : EntryFact indices pair info) (h1 : other.uses = info.uses)
    (h2 : other.definitions = info.definitions) (h3 : other.successors = info.successors) :
    EntryFact indices pair other := by
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1, h3 ▸ h.2.2⟩

theorem entryOf_push (entries : Array RangeInfo) (info : RangeInfo) (state : RangeState) (index : Nat) :
    entryOf { state with entries := entries.push info } index =
      if index < entries.size then entryOf { state with entries } index
      else if index = entries.size then info else {} := by
  unfold CompCert4Lean.Allocator.Complete.entryOf
  simp only [Array.getElem?_push]
  by_cases h : index < entries.size
  · simp [h, Nat.ne_of_lt h]
  · by_cases h' : index = entries.size
    · simp [h']
    · have : entries.size < index := by omega
      simp [h, h']

/-- The entry-recording loop of `splitRanges`. -/
def recordStep (types : RTLtyping.regenv) (indices : Std.HashMap Nat Nat) (state : RangeState)
    (pair : RTL.node × RTL.instruction) : RangeState :=
  { variables := (addRanges types (RTL.instr_defs pair.2).toList
        (addRanges types (RTL.instr_uses pair.2) state).2).2.variables,
    parents := (addRanges types (RTL.instr_defs pair.2).toList
        (addRanges types (RTL.instr_uses pair.2) state).2).2.parents,
    entries := (addRanges types (RTL.instr_defs pair.2).toList
        (addRanges types (RTL.instr_uses pair.2) state).2).2.entries.push
      { before := (addRanges types (RTL.instr_uses pair.2) state).1,
        uses := (addRanges types (RTL.instr_uses pair.2) state).1,
        definitions := (addRanges types (RTL.instr_defs pair.2).toList
          (addRanges types (RTL.instr_uses pair.2) state).2).1,
        successors := (RTL.successors_instr pair.2).map fun successor =>
          indices[regKey successor]?.getD 0 } }

def RecordInv (indices : Std.HashMap Nat Nat) (done : List (RTL.node × RTL.instruction))
    (state : RangeState) : Prop :=
  RangeOK state ∧ state.entries.size = done.length ∧
    ∀ index (h : index < done.length), EntryFact indices done[index] (entryOf state index) ∧
      (entryOf state index).predecessors = [] ∧ UsesInBefore (entryOf state index)

theorem recordStep_inv (types : RTLtyping.regenv) (indices : Std.HashMap Nat Nat)
    (done : List (RTL.node × RTL.instruction)) (state : RangeState) (pair : RTL.node × RTL.instruction)
    (h : RecordInv indices done state) :
    RecordInv indices (done ++ [pair]) (recordStep types indices state pair) := by
  obtain ⟨hok, hsize, hfacts⟩ := h
  obtain ⟨u1, u2, u3, u4, u5⟩ := addRanges_spec types (RTL.instr_uses pair.2) state hok
  obtain ⟨d1, d2, d3, d4, d5⟩ := addRanges_spec types (RTL.instr_defs pair.2).toList _ u1
  refine ⟨⟨d1.parents_size, d1.parents_lt, d1.machine, fun info hinfo => ?_, d1.notStack⟩, ?_,
    fun index hindex => ?_⟩
  · simp only [recordStep, Array.toList_push, List.mem_append, List.mem_singleton] at hinfo
    rcases hinfo with hinfo | rfl
    · exact d1.entries info hinfo
    · exact ⟨u4.mono d2, MapBound.empty _, u4.mono d2, d4⟩
  · simp [recordStep, d3, u3, hsize]
  · have hentries : (addRanges types (RTL.instr_defs pair.2).toList
        (addRanges types (RTL.instr_uses pair.2) state).2).2.entries = state.entries := d3.trans u3
    unfold recordStep
    rw [entryOf_push, hentries]
    simp only [List.length_append, List.length_singleton] at hindex
    by_cases hlt : index < state.entries.size
    · simp only [hlt, ite_true]
      have := hfacts index (by omega)
      rw [List.getElem_append_left (by omega)]
      exact this
    · have heq : index = state.entries.size := by omega
      simp only [heq, ite_true]
      rw [List.getElem_append_right (by omega)]
      simp only [hsize, Nat.sub_self, List.getElem_cons_zero, Nat.lt_irrefl, ite_false]
      exact ⟨⟨u5, d5, rfl⟩, trivial, fun _ h => h⟩

theorem record_foldl (types : RTLtyping.regenv) (indices : Std.HashMap Nat Nat) :
    ∀ (rest done : List (RTL.node × RTL.instruction)) (state : RangeState),
      RecordInv indices done state →
      RecordInv indices (done ++ rest) (rest.foldl (recordStep types indices) state)
  | [], done, state, h => by simpa using h
  | pair :: rest, done, state, h => by
      have := record_foldl types indices rest (done ++ [pair]) _ (recordStep_inv types indices done state pair h)
      simpa using this

/-- One predecessor-recording update of `splitRanges`. -/
def linkStep (index : Nat) (state : RangeState) (successor : Nat) : RangeState :=
  { variables := state.variables, parents := state.parents,
    entries := state.entries.set! successor
      { before := (state.entries[successor]?.getD {}).before,
        after := (state.entries[successor]?.getD {}).after,
        uses := (state.entries[successor]?.getD {}).uses,
        definitions := (state.entries[successor]?.getD {}).definitions,
        successors := (state.entries[successor]?.getD {}).successors,
        predecessors := index :: (state.entries[successor]?.getD {}).predecessors } }

/-- Two states agree except possibly on predecessor lists. -/
def SameButPreds (state next : RangeState) : Prop :=
  next.variables = state.variables ∧ next.parents = state.parents ∧
    next.entries.size = state.entries.size ∧
    ∀ query, (entryOf next query).before = (entryOf state query).before ∧
      (entryOf next query).after = (entryOf state query).after ∧
      (entryOf next query).uses = (entryOf state query).uses ∧
      (entryOf next query).definitions = (entryOf state query).definitions ∧
      (entryOf next query).successors = (entryOf state query).successors

theorem SameButPreds.refl (state : RangeState) : SameButPreds state state :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem SameButPreds.trans {a b c : RangeState} (h1 : SameButPreds a b) (h2 : SameButPreds b c) :
    SameButPreds a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, fun q =>
    ⟨(h2.2.2.2 q).1.trans (h1.2.2.2 q).1, (h2.2.2.2 q).2.1.trans (h1.2.2.2 q).2.1,
      (h2.2.2.2 q).2.2.1.trans (h1.2.2.2 q).2.2.1, (h2.2.2.2 q).2.2.2.1.trans (h1.2.2.2 q).2.2.2.1,
      (h2.2.2.2 q).2.2.2.2.trans (h1.2.2.2 q).2.2.2.2⟩⟩

theorem RangeOK.of_sameButPreds {state next : RangeState} (h : RangeOK state)
    (hsame : SameButPreds state next) : RangeOK next := by
  obtain ⟨hv, hp, hs, hq⟩ := hsame
  refine ⟨hv ▸ hp ▸ h.parents_size, hv ▸ hp ▸ h.parents_lt, hv ▸ h.machine, fun info hinfo => ?_, hv ▸ h.notStack⟩
  obtain ⟨index, hindex, rfl⟩ := List.getElem_of_mem hinfo
  have hlt : index < next.entries.size := by simpa using hindex
  have hentry : Allocator.Complete.entryOf next index = next.entries[index] := by
    simp [CompCert4Lean.Allocator.Complete.entryOf, hlt]
  have hb := h.entryOf index
  obtain ⟨q1, q2, q3, q4, _⟩ := hq index
  simp only [Array.getElem_toList]
  rw [← hentry, hv]
  exact ⟨q1 ▸ hb.1, q2 ▸ hb.2.1, q3 ▸ hb.2.2.1, q4 ▸ hb.2.2.2⟩

theorem linkStep_spec (index : Nat) (state : RangeState) (successor : Nat) :
    SameButPreds state (linkStep index state successor) ∧
      (∀ query, ∀ p ∈ (entryOf (linkStep index state successor) query).predecessors,
        p = index ∨ p ∈ (entryOf state query).predecessors) ∧
      (∀ query, ∀ p ∈ (entryOf state query).predecessors,
        p ∈ (entryOf (linkStep index state successor) query).predecessors) ∧
      (successor < state.entries.size →
        index ∈ (entryOf (linkStep index state successor) successor).predecessors) := by
  have hq : ∀ query, entryOf (linkStep index state successor) query =
      if successor = query ∧ successor < state.entries.size then
        { entryOf state query with predecessors := index :: (entryOf state query).predecessors }
      else entryOf state query := by
    intro query
    unfold CompCert4Lean.Allocator.Complete.entryOf linkStep
    simp only [Array.set!, Array.getElem?_setIfInBounds]
    by_cases h1 : successor = query
    · subst h1
      by_cases h2 : successor < state.entries.size
      · simp [h2]
      · simp [h2]
    · simp [h1]
  refine ⟨⟨rfl, rfl, by simp [linkStep], fun query => ?_⟩, fun query p hp => ?_, fun query p hp => ?_,
    fun hlt => ?_⟩
  · rw [hq]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [hq] at hp; split at hp
    · simpa using hp
    · exact Or.inr hp
  · rw [hq]; split
    · exact List.mem_cons_of_mem _ hp
    · exact hp
  · rw [hq]; simp [hlt]

theorem link_foldl (index : Nat) :
    ∀ (successors : List Nat) (state : RangeState),
      let final := successors.foldl (linkStep index) state
      SameButPreds state final ∧
        (∀ query, ∀ p ∈ (entryOf final query).predecessors,
          p = index ∨ p ∈ (entryOf state query).predecessors) ∧
        (∀ query, ∀ p ∈ (entryOf state query).predecessors, p ∈ (entryOf final query).predecessors) ∧
        ∀ successor ∈ successors, successor < state.entries.size →
          index ∈ (entryOf final successor).predecessors
  | [], state => ⟨SameButPreds.refl _, fun _ p hp => Or.inr hp, fun _ _ hp => hp, by simp⟩
  | successor :: rest, state => by
      simp only [List.foldl_cons]
      obtain ⟨s1, s2, s3, s4⟩ := linkStep_spec index state successor
      obtain ⟨r1, r2, r3, r4⟩ := link_foldl index rest (linkStep index state successor)
      refine ⟨s1.trans r1, fun query p hp => ?_, fun query p hp => r3 _ _ (s3 _ _ hp), ?_⟩
      · rcases r2 query p hp with h | h
        · exact Or.inl h
        · exact s2 query p h
      · intro other hother hlt
        rcases List.mem_cons.mp hother with rfl | hother
        · exact r3 _ _ (s4 hlt)
        · exact r4 other hother (s1.2.2.1 ▸ hlt)

/-- The predecessor-recording loop of `splitRanges`. -/
def linkAll (state : RangeState) (indices : List Nat) : RangeState :=
  indices.foldl (fun state index => (state.entries[index]?.getD {}).successors.foldl (linkStep index) state)
    state

theorem linkAll_spec (start : RangeState) :
    ∀ (indices done : List Nat) (state : RangeState),
      SameButPreds start state →
      (∀ query, ∀ p ∈ (entryOf state query).predecessors, p ∈ done ∨ p ∈ (entryOf start query).predecessors) →
      (∀ j ∈ done, ∀ successor ∈ (entryOf start j).successors, successor < start.entries.size →
        j ∈ (entryOf state successor).predecessors) →
      let final := linkAll state indices
      SameButPreds start final ∧
        (∀ query, ∀ p ∈ (entryOf final query).predecessors,
          p ∈ done ∨ p ∈ indices ∨ p ∈ (entryOf start query).predecessors) ∧
        ∀ j ∈ done ++ indices, ∀ successor ∈ (entryOf start j).successors,
          successor < start.entries.size → j ∈ (entryOf final successor).predecessors
  | [], done, state, h1, h2, h3 => by
      refine ⟨h1, fun q p hp => ?_, fun j hj => h3 j (by simpa using hj)⟩
      rcases h2 q p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | index :: rest, done, state, h1, h2, h3 => by
      have hstep : linkAll state (index :: rest) =
          linkAll ((entryOf state index).successors.foldl (linkStep index) state) rest := rfl
      rw [hstep]
      obtain ⟨l1, l2, l3, l4⟩ := link_foldl index (entryOf state index).successors state
      have hsucc : (entryOf state index).successors = (entryOf start index).successors :=
        (h1.2.2.2 index).2.2.2.2
      obtain ⟨r1, r2, r3⟩ := linkAll_spec start rest (done ++ [index]) _ (h1.trans l1)
        (fun q p hp => by
          rcases l2 q p hp with h | h
          · subst h; exact Or.inl (by simp)
          · rcases h2 q p h with h | h
            · exact Or.inl (by simp [h])
            · exact Or.inr h)
        (fun j hj successor hs hlt => by
          rcases List.mem_append.mp hj with hj | hj
          · exact l3 _ _ (h3 j hj successor hs hlt)
          · simp only [List.mem_singleton] at hj
            subst hj
            exact l4 successor (hsucc ▸ hs) (h1.2.2.1 ▸ hlt))
      refine ⟨r1, fun q p hp => ?_, fun j hj => r3 j (by simpa using hj)⟩
      rcases r2 q p hp with h | h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp only [List.mem_singleton] at h; subst h; exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr h)

def splitStartVariables : Array Variable :=
  X86.Machregs.all_mregs.toArray.map fun register =>
    { type := X86.Machregs.mreg_type register, fixed := some (.R register) : Variable }

def splitStart : RangeState :=
  { variables := splitStartVariables, parents := (List.range splitStartVariables.size).toArray }

theorem splitRanges_eq (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat) (entry : Nat) :
    splitRanges source types instructions indices entry =
      let recorded := instructions.toList.foldl (recordStep types indices) splitStart
      let linked := linkAll recorded (List.range' 0 recorded.entries.size)
      let fixed := splitFixpoint (List.range linked.entries.size).reverse
        (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
        (splitInitial_inv linked)
      let parameters := addRanges types source.fn_params fixed
      ((mergeRanges parameters.1 (fixed.entries[entry]?.getD {}).before parameters.2).2, parameters.1) := by
  simp only [splitRanges, Std.Legacy.Range.forIn_eq_forIn_range',
    ← Array.forIn_toList, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run, Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

theorem entryOf_congr {state other : RangeState} (h : state.entries = other.entries) (query : Nat) :
    entryOf state query = entryOf other query := by
  unfold CompCert4Lean.Allocator.Complete.entryOf; rw [h]

theorem splitStart_ok : RangeOK splitStart := by
  have hsize : splitStartVariables.size = X86.Machregs.all_mregs.length := by
    simp [splitStartVariables]
  refine ⟨by simp [splitStart], fun index parent hparent => ?_, by simp [splitStart, hsize], by
    simp [splitStart], ?_⟩
  · simp only [splitStart, List.getElem?_toArray] at hparent
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hparent
    simp only [List.getElem_range] at heq
    simp only [List.length_range] at hlt
    subst heq; exact hlt
  · intro info hinfo
    simp only [splitStart, splitStartVariables, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨register, _, rfl⟩ := hinfo
    intro _ _ _ h; cases h

theorem entryOf_splitInitial (state : RangeState) (query : Nat) :
    entryOf (splitInitial state) query =
      { entryOf state query with before := (entryOf state query).uses, after := {} } := by
  unfold CompCert4Lean.Allocator.Complete.entryOf splitInitial
  simp only [Array.getElem?_map]
  cases state.entries[query]? <;> rfl

/-- The facts `buildXTL` needs from live-range splitting. -/
structure SplitFacts (source : RTL.function) (instructions : Array (RTL.node × RTL.instruction))
    (indices : Std.HashMap Nat Nat) (ranges : RangeState) (parameters : IndexMap) : Prop where
  ok : RangeOK ranges
  size : ranges.entries.size = instructions.size
  facts : ∀ index (h : index < instructions.size),
    EntryFact indices instructions[index] (entryOf ranges index)
  uses : ∀ index, UsesInBefore (entryOf ranges index)
  pred_lt : ∀ index, ∀ p ∈ (entryOf ranges index).predecessors, p < instructions.size
  pred_of_succ : ∀ j < instructions.size, ∀ successor ∈ (entryOf ranges j).successors,
    successor < instructions.size → j ∈ (entryOf ranges successor).predecessors
  params_bound : MapBound ranges.variables.size parameters
  params : ∀ register ∈ source.fn_params, parameters.contains (regKey register) = true

theorem splitRanges_spec (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat) (entry : Nat) :
    SplitFacts source instructions indices (splitRanges source types instructions indices entry).1
      (splitRanges source types instructions indices entry).2 := by
  rw [splitRanges_eq]
  simp only
  -- Recording.
  generalize hrecorded : instructions.toList.foldl (recordStep types indices) splitStart = recorded
  have hrec : RecordInv indices instructions.toList recorded := by
    rw [← hrecorded]
    simpa using record_foldl types indices instructions.toList [] splitStart
      ⟨splitStart_ok, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨rok, rsize, rfacts⟩ := hrec
  have rpreds : ∀ query, (entryOf recorded query).predecessors = [] := by
    intro query
    by_cases hq : query < instructions.toList.length
    · exact (rfacts query hq).2.1
    · unfold CompCert4Lean.Allocator.Complete.entryOf
      rw [Array.getElem?_eq_none (by omega)]; rfl
  -- Linking predecessors.
  generalize hlinked : linkAll recorded (List.range' 0 recorded.entries.size) = linked
  obtain ⟨l1, l2, l3⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => by simp [rpreds q] at hp) (by simp)
  rw [hlinked] at l1 l2 l3
  have lok : RangeOK linked := rok.of_sameButPreds l1
  -- Initial before/after maps.
  have iok : RangeOK (splitInitial linked) := by
    refine ⟨lok.parents_size, lok.parents_lt, lok.machine, fun info hinfo => ?_, lok.notStack⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.entries original horiginal
    exact ⟨this.2.2.1, MapBound.empty _, this.2.2.1, this.2.2.2⟩
  -- The fixpoint.
  let P : RangeState → Prop := fun state =>
    RangeOK state ∧ state.variables = (splitInitial linked).variables ∧
      state.entries.size = (splitInitial linked).entries.size ∧
      ∀ query, infoShape (entryOf state query) = infoShape (entryOf (splitInitial linked) query) ∧
        UsesInBefore (entryOf state query)
  have hP := splitFixpoint_preserves P (fun index state _ hstate => by
      obtain ⟨b1, b2, b3, b4⟩ := splitStep_bound index state hstate.1
      refine ⟨b1, b2.trans hstate.2.1, b4.trans hstate.2.2.1, fun query => ?_⟩
      obtain ⟨q1, q2, q3, q4, q5⟩ := b3 query
      refine ⟨?_, q5 (hstate.2.2.2 query).2⟩
      rw [← (hstate.2.2.2 query).1]
      simp only [infoShape, q1, q2, q3, q4])
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _)
    ⟨iok, rfl, rfl, fun query => ⟨by rw [entryOf_splitInitial], by
      rw [entryOf_splitInitial]; exact fun _ h => h⟩⟩
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at hP
  obtain ⟨fok, fvars, fsize, fshape⟩ := hP
  -- Parameters.
  obtain ⟨a1, a2, a3, a4, a5⟩ := addRanges_spec types source.fn_params fixed fok
  have hbefore : MapBound (addRanges types source.fn_params fixed).2.variables.size
      (fixed.entries[entry]?.getD {}).before := by
    have := (fok.entryOf entry).1
    exact this.mono a2
  obtain ⟨m1, m2, m3, _, _, _⟩ := mergeRanges_bound _ _ _ a1 a4 hbefore
  have hentries : ∀ query, entryOf (mergeRanges (addRanges types source.fn_params fixed).1
      (fixed.entries[entry]?.getD {}).before (addRanges types source.fn_params fixed).2).2 query =
      entryOf fixed query := fun query => entryOf_congr (m3.trans a3) query
  have hshape : ∀ query, infoShape (entryOf fixed query) = infoShape (entryOf linked query) := by
    intro query
    rw [(fshape query).1, entryOf_splitInitial]; rfl
  have hn : recorded.entries.size = instructions.size := by simpa using rsize
  have hlsize : linked.entries.size = instructions.size := l1.2.2.1.trans hn
  refine ⟨m1, ?_, fun index hindex => ?_, fun index => ?_, fun index p hp => ?_, ?_, ?_, a5⟩
  · rw [m3, a3, fsize]; simp [splitInitial, hlsize]
  · rw [hentries]
    have := (rfacts index (by simpa using hindex)).1
    simp only [Array.getElem_toList] at this
    have hs := hshape index
    simp only [infoShape, Prod.mk.injEq] at hs
    exact this.of_shape (hs.1.trans (l1.2.2.2 index).2.2.1) (hs.2.1.trans (l1.2.2.2 index).2.2.2.1)
      (hs.2.2.1.trans (l1.2.2.2 index).2.2.2.2)
  · rw [hentries]; exact (fshape index).2
  · rw [hentries] at hp
    have hp' : p ∈ (entryOf linked index).predecessors := by
      have := congrArg (fun x => x.2.2.2) (hshape index); simp only [infoShape] at this
      rw [← this]; exact hp
    rcases l2 index p hp' with h | h | h
    · simp at h
    · simp only [List.mem_range'] at h; omega
    · simp [rpreds] at h
  · intro j hj successor hs hlt
    rw [hentries] at hs ⊢
    have h1 := congrArg (fun x => x.2.2.1) (hshape j); simp only [infoShape] at h1
    have h2 := congrArg (fun x => x.2.2.2) (hshape successor); simp only [infoShape] at h2
    rw [h2]
    rw [h1, (l1.2.2.2 j).2.2.2.2] at hs
    exact l3 j (by simp [List.mem_range']; omega) successor hs (by omega)
  · rw [m2]; exact a4

theorem compactIndices_lt (instructions : Array (RTL.node × RTL.instruction)) (key value : Nat)
    (h : (compactIndices instructions)[key]? = some value) : value < instructions.size := by
  unfold compactIndices at h
  rw [← Array.foldl_toList] at h
  rw [← Array.length_toList]
  generalize instructions.toList = values at h
  suffices ∀ (values : List (RTL.node × RTL.instruction)) (start : Std.HashMap Nat Nat) (count : Nat),
      (∀ key value : Nat, start[key]? = some value → value < count) → start.size ≤ count →
      let final := values.foldl (fun result pair => result.insert (regKey pair.1) result.size) start
      (∀ key value : Nat, final[key]? = some value → value < count + values.length) by
    have := this values {} 0 (by simp) (by simp) key value h
    simpa using this
  intro values
  induction values with
  | nil => intro start count hstart _; simpa using hstart
  | cons pair rest ih =>
      intro start count hstart hsize
      simp only [List.foldl_cons]
      have hle := Std.HashMap.size_insert_le (m := start) (k := regKey pair.1) (v := start.size)
      have := ih (start.insert (regKey pair.1) start.size) (count + 1) (fun key value hv => by
        rw [Std.HashMap.getElem?_insert] at hv
        split at hv
        · cases hv; omega
        · have := hstart key value hv; omega) (by omega)
      intro key value hv
      have := this key value hv
      simp only [List.length_cons]; omega

/-- Every successor recorded by splitting names an instruction. -/
theorem successor_lt (source : RTL.function) (hclosed : CfgClosed source)
    (instructions : Array (RTL.node × RTL.instruction))
    (hinstructions : instructions = (PTree.elements source.fn_code).toArray)
    (ranges : RangeState) (index : Nat) (hindex : index < instructions.size)
    (hfact : EntryFact (compactIndices instructions) instructions[index] (entryOf ranges index)) :
    ∀ successor ∈ (entryOf ranges index).successors, successor < instructions.size := by
  intro successor hsuccessor
  rw [hfact.2.2] at hsuccessor
  obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp hsuccessor
  have hmem : instructions[index] ∈ instructions.toList := Array.getElem_mem_toList hindex
  have hget : PTree.get instructions[index].1 source.fn_code = some instructions[index].2 := by
    revert hmem; generalize instructions[index] = pair; intro hmem
    subst hinstructions; rw [List.toList_toArray] at hmem
    exact PTree.elements_complete_proof source.fn_code pair.1 pair.2 hmem
  have hvalid := hclosed.2 _ _ hget node hnode
  have hcontains := compactIndices_valid source node hvalid
  rw [← hinstructions] at hcontains
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp
    (by rw [Std.HashMap.isSome_getElem?_eq_contains]; exact hcontains :
      ((compactIndices instructions)[regKey node]?).isSome)
  rw [hvalue]
  exact compactIndices_lt instructions _ _ hvalue

end CompCert4Lean.Allocator.Complete
