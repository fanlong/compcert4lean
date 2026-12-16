import CompCert4Lean.Allocator.Complete.XTLWF

/-!
# Live ranges have the type of their RTL register

Live-range splitting creates a range of register `r` as an unfixed variable of type
`types r` (`newRange`), records it in maps keyed by `regKey r`, and unifies only ranges recorded
under the same key. So every range in a map keyed by `regKey r`, and its root, is the
variable `{ type := types r }` (`splitRanges_types`).
-/

namespace CompCert4Lean.Allocator.Complete.RangeTypes

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Common.AST CompCert4Lean.Backend

variable (types : RTLtyping.regenv)

theorem regKey_inj {a b : Registers.reg} (h : regKey a = regKey b) : a = b :=
  Foundation.Numbers.Rocq.Coq.posToNat_injective h

/-- Every value of `map` under key `regKey r` is the variable `{ type := types r }`. -/
def MapT (V : Array Variable) (map : IndexMap) : Prop :=
  ∀ key value : Nat, map[key]? = some value →
    ∃ r, regKey r = key ∧ V[value]? = some { type := types r }

def InfoT (V : Array Variable) (info : RangeInfo) : Prop :=
  MapT types V info.before ∧ MapT types V info.after ∧ MapT types V info.uses ∧
    MapT types V info.definitions

/-- Parents are the same variable as their children, and every map is typed. -/
structure TI (state : RangeState) : Prop where
  size : state.parents.size = state.variables.size
  par : ∀ (index parent : Nat), state.parents[index]? = some parent →
    state.variables[parent]? = state.variables[index]?
  maps : ∀ info ∈ state.entries.toList, InfoT types state.variables info

variable {types}

theorem MapT.empty (V : Array Variable) : MapT types V ({} : IndexMap) := by
  intro k v h; simp at h

theorem MapT.insert {V : Array Variable} {map : IndexMap} (h : MapT types V map) (r : Registers.reg)
    (value : Nat) (hv : V[value]? = some { type := types r }) :
    MapT types V (map.insert (regKey r) value) := by
  intro k v hk
  rw [Std.TreeMap.getElem?_insert] at hk
  split at hk
  · cases hk; rename_i he; exact ⟨r, by simpa using he, hv⟩
  · exact h _ _ hk

theorem MapT.erase {V : Array Variable} {map : IndexMap} (h : MapT types V map) (key : Nat) :
    MapT types V (map.erase key) := by
  intro k v hk
  rw [Std.TreeMap.getElem?_erase] at hk
  split at hk
  · cases hk
  · exact h _ _ hk

theorem MapT.push {V : Array Variable} {map : IndexMap} (h : MapT types V map) (x : Variable) :
    MapT types (V.push x) map := by
  intro k v hk
  obtain ⟨r, hr, hv⟩ := h k v hk
  refine ⟨r, hr, ?_⟩
  rw [Array.getElem?_push]
  have : v < V.size := (Array.getElem?_eq_some_iff.mp hv).1
  simp [Nat.ne_of_lt this, hv]

theorem InfoT.push {V : Array Variable} {info : RangeInfo} (h : InfoT types V info) (x : Variable) :
    InfoT types (V.push x) info :=
  ⟨h.1.push x, h.2.1.push x, h.2.2.1.push x, h.2.2.2.push x⟩

theorem search_eq (parents : Array Nat) (V : Array Variable)
    (hpar : ∀ (index parent : Nat), parents[index]? = some parent → V[parent]? = V[index]?) :
    ∀ fuel current, V[rangeRoot.search parents fuel current]? = V[current]?
  | 0, _ => rfl
  | fuel + 1, current => by
      simp only [rangeRoot.search]
      split
      · rfl
      · cases hp : parents[current]? with
        | none => simp [hp] at *
        | some p =>
            rw [search_eq parents V hpar fuel _]
            simpa [hp] using hpar current p hp

theorem root_eq {state : RangeState} (h : TI types state) (index : Nat) :
    state.variables[rangeRoot state.parents index]? = state.variables[index]? :=
  search_eq _ _ h.par _ _

theorem unify_T {state : RangeState} (h : TI types state) {left right : Nat}
    (hlr : state.variables[left]? = state.variables[right]?) :
    TI types (unifyRanges left right state) ∧ (unifyRanges left right state).variables = state.variables ∧
      (unifyRanges left right state).entries = state.entries := by
  unfold unifyRanges
  simp only
  split
  · exact ⟨h, rfl, rfl⟩
  · refine ⟨⟨by simp [h.size], fun index parent hparent => ?_, h.maps⟩, rfl, rfl⟩
    simp only [Array.set!, Array.getElem?_setIfInBounds] at hparent
    have hroots : state.variables[rangeRoot state.parents left]? =
        state.variables[rangeRoot state.parents right]? := by
      rw [root_eq h, root_eq h, hlr]
    by_cases hi : max (rangeRoot state.parents left) (rangeRoot state.parents right) = index
    · by_cases hlt : index < state.parents.size
      · simp only [hi, hlt, ite_true, Option.some.injEq] at hparent
        subst hparent
        rw [← hi]
        rcases Nat.le_total (rangeRoot state.parents left) (rangeRoot state.parents right) with hle | hle
        · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hroots
        · rw [Nat.min_eq_right hle, Nat.max_eq_left hle]; exact hroots.symm
      · simp [hi, hlt] at hparent
    · simp only [hi, ite_false] at hparent
      exact h.par _ _ hparent

theorem mergeRanges_T (left right : IndexMap) (state : RangeState) (h : TI types state)
    (hleft : MapT types state.variables left) (hright : MapT types state.variables right) :
    let result := mergeRanges left right state
    TI types result.2 ∧ result.2.variables = state.variables ∧ result.2.entries = state.entries ∧
      MapT types state.variables result.1 := by
  simp only [mergeRanges, Std.TreeMap.foldl_eq_foldl_toList]
  have hmem : ∀ pair ∈ right.toList, right[pair.1]? = some pair.2 := fun pair hpair =>
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hpair
  suffices ∀ (pairs : List (Nat × Nat)) (result : IndexMap) (current : RangeState),
      (∀ pair ∈ pairs, ∃ r, regKey r = pair.1 ∧ state.variables[pair.2]? = some { type := types r }) →
      TI types current → current.variables = state.variables → current.entries = state.entries →
      MapT types state.variables result →
      let final := pairs.foldl (fun (accumulated : IndexMap × RangeState) (pair : Nat × Nat) =>
        match accumulated with
        | (result, state) =>
          match result[pair.1]? with
          | none => (result.insert pair.1 pair.2, state)
          | some previous => (result, unifyRanges previous pair.2 state)) (result, current)
      TI types final.2 ∧ final.2.variables = state.variables ∧ final.2.entries = state.entries ∧
        MapT types state.variables final.1 from
    this right.toList left state (fun pair hpair => hright _ _ (hmem pair hpair)) h rfl rfl hleft
  intro pairs
  induction pairs with
  | nil => intro result current _ hc hv he hr; exact ⟨hc, hv, he, hr⟩
  | cons pair rest ih =>
      intro result current hpairs hc hv he hr
      simp only [List.foldl_cons]
      obtain ⟨r, hrk, hrv⟩ := hpairs pair (by simp)
      have hrest := fun other (ho : other ∈ rest) => hpairs other (List.mem_cons_of_mem _ ho)
      split
      · obtain ⟨k, v⟩ := pair
        simp only at hrk hrv
        subst hrk
        exact ih _ current hrest hc hv he (hr.insert r v hrv)
      · rename_i previous hprevious
        obtain ⟨r', hrk', hrv'⟩ := hr _ _ hprevious
        have := regKey_inj (hrk'.trans hrk.symm)
        subst this
        obtain ⟨u1, u2, u3⟩ := unify_T hc (left := previous) (right := pair.2)
          (by rw [hv, hrv, hrv'])
        exact ih result _ hrest u1 (u2.trans hv) (u3.trans he) hr

theorem entryOf_T {state : RangeState} (h : TI types state) (index : Nat) :
    InfoT types state.variables (entryOf state index) := by
  unfold CompCert4Lean.Allocator.Complete.entryOf
  cases hentry : state.entries[index]? with
  | none => exact ⟨MapT.empty _, MapT.empty _, MapT.empty _, MapT.empty _⟩
  | some info => exact h.maps info (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hentry))

theorem splitAfter_T (entry : RangeInfo) (state : RangeState) (h : TI types state)
    (hafter : MapT types state.variables entry.after) :
    TI types (splitAfter entry state).2 ∧ (splitAfter entry state).2.variables = state.variables ∧
      MapT types state.variables (splitAfter entry state).1 := by
  unfold splitAfter
  suffices ∀ (successors : List Nat) (after : IndexMap) (current : RangeState),
      TI types current → current.variables = state.variables →
      MapT types state.variables after →
      TI types (successors.foldl splitAfterStep (after, current)).2 ∧
        (successors.foldl splitAfterStep (after, current)).2.variables = state.variables ∧
        MapT types state.variables (successors.foldl splitAfterStep (after, current)).1 from
    this _ _ _ h rfl hafter
  intro successors
  induction successors with
  | nil => intro after current hc hv ha; exact ⟨hc, hv, ha⟩
  | cons successor rest ih =>
      intro after current hc hv ha
      rw [List.foldl_cons]
      have hbefore : MapT types current.variables (current.entries[successor]?.getD {}).before :=
        (entryOf_T hc successor).1
      obtain ⟨h1, h2, _, h4⟩ := mergeRanges_T after _ current hc (hv ▸ ha) hbefore
      exact ih _ _ h1 (h2.trans hv) (hv ▸ h4)

theorem unifyDefinitions_T (entry : RangeInfo) (after : IndexMap) (state : RangeState)
    (h : TI types state) (hdefs : MapT types state.variables entry.definitions)
    (hafter : MapT types state.variables after) :
    TI types (unifyDefinitions entry after state) ∧
      (unifyDefinitions entry after state).variables = state.variables := by
  unfold unifyDefinitions
  have hmem : ∀ pair ∈ entry.definitions.toList, entry.definitions[pair.1]? = some pair.2 :=
    fun pair hpair => Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hpair
  generalize entry.definitions.toList = pairs at hmem
  suffices ∀ current : RangeState, TI types current → current.variables = state.variables →
      TI types (pairs.foldl (fun state (pair : Nat × Nat) => match after[pair.1]? with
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
        obtain ⟨r, hrk, hrv⟩ := hdefs _ _ (hmem pair (by simp))
        obtain ⟨r', hrk', hrv'⟩ := hafter _ _ hlive
        have := regKey_inj (hrk'.trans hrk.symm)
        subst this
        obtain ⟨h1, h2, _⟩ := unify_T hc (left := pair.2) (right := liveRange)
          (by rw [hv, hrv, hrv'])
        exact ih hrest _ h1 (h2.trans hv)
      · exact ih hrest _ hc hv

theorem splitAcross_T (entry : RangeInfo) (after : IndexMap) (V : Array Variable)
    (h : MapT types V after) : MapT types V (splitAcross entry after) := by
  unfold splitAcross
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize entry.definitions.toList = pairs
  induction pairs generalizing after with
  | nil => exact h
  | cons pair rest ih => exact ih _ (h.erase _)

theorem splitStep_T (index : Nat) (state : RangeState) (h : TI types state) :
    TI types (splitStep index state).1 ∧ (splitStep index state).1.variables = state.variables := by
  unfold splitStep
  split
  · exact ⟨h, rfl⟩
  rename_i entry hentry
  have hinfo : InfoT types state.variables entry :=
    h.maps entry (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hentry))
  obtain ⟨a1, a2, a3⟩ := splitAfter_T entry state h hinfo.2.1
  have hafterEntries := (splitAfter_spec entry state).1
  obtain ⟨u1, u2⟩ := unifyDefinitions_T entry _ _ a1 (a2 ▸ hinfo.2.2.2) (a2 ▸ a3)
  have huEntries := unifyDefinitions_entries entry (splitAfter entry state).1 (splitAfter entry state).2
  have hv : (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2).variables =
      state.variables := u2.trans a2
  obtain ⟨f1, f2, f3, f4⟩ := mergeRanges_T entry.before
    (splitAcross entry (splitAfter entry state).1) _ u1 (hv ▸ hinfo.1)
    (hv ▸ splitAcross_T entry _ _ a3)
  obtain ⟨s1, s2, s3, s4⟩ := mergeRanges_T _ entry.uses _ f1 (by rw [f2]; exact f4)
    (by rw [f2, hv]; exact hinfo.2.2.1)
  rw [f2, hv] at s4
  have hentries' : (mergeRanges (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).1 entry.uses
      (mergeRanges entry.before (splitAcross entry (splitAfter entry state).1)
      (unifyDefinitions entry (splitAfter entry state).1 (splitAfter entry state).2)).2).2.entries =
      state.entries := by rw [s3, f3, huEntries, hafterEntries]
  have hvars := s2.trans (f2.trans hv)
  refine ⟨⟨s1.size, s1.par, fun info hmem => ?_⟩, hvars⟩
  simp only [hentries'] at hmem ⊢
  rcases mem_set!_toList _ _ _ _ hmem with hmem | rfl
  · rw [hvars]; exact h.maps info hmem
  · rw [hvars]; exact ⟨s4, a3, hinfo.2.2.1, hinfo.2.2.2⟩

theorem newRange_T (r : Registers.reg) (state : RangeState) (h : TI types state) :
    TI types (newRange (types r) state).2 ∧
      (newRange (types r) state).2.variables[(newRange (types r) state).1]? =
        some { type := types r } ∧
      (newRange (types r) state).2.variables = state.variables.push { type := types r } ∧
      (newRange (types r) state).2.entries = state.entries := by
  refine ⟨⟨by simp [newRange, h.size], fun index parent hparent => ?_, fun info hinfo => ?_⟩,
    by simp [newRange], rfl, rfl⟩
  · simp only [newRange, Array.getElem?_push] at hparent ⊢
    split at hparent
    · cases hparent; rename_i hi; simp [hi, h.size]
    · rename_i hi
      have hlt : index < state.variables.size := by
        have := (Array.getElem?_eq_some_iff.mp hparent).1; rw [h.size] at this; exact this
      have hp := h.par _ _ hparent
      have hplt : parent < state.variables.size := by
        have : (state.variables[index]?).isSome := by simp [hlt]
        rw [← hp] at this
        simpa using this
      simp [Nat.ne_of_lt hlt, Nat.ne_of_lt hplt, hp]
  · exact (h.maps info hinfo).push _

theorem addRanges_T (registers : List Registers.reg) (state : RangeState) (h : TI types state) :
    TI types (addRanges types registers state).2 ∧
      (∃ added, (addRanges types registers state).2.variables = state.variables ++ added) ∧
      (addRanges types registers state).2.entries = state.entries ∧
      MapT types (addRanges types registers state).2.variables (addRanges types registers state).1 := by
  unfold addRanges
  suffices ∀ (rest : List Registers.reg) (result : IndexMap) (current : RangeState),
      TI types current → (∃ added, current.variables = state.variables ++ added) →
      current.entries = state.entries → MapT types current.variables result →
      let final := rest.foldl (fun (accumulated : IndexMap × RangeState) register =>
        match accumulated with
        | (result, state) =>
          if result.contains (regKey register) then (result, state)
          else
            let (index, state) := newRange (types register) state
            (result.insert (regKey register) index, state)) (result, current)
      TI types final.2 ∧ (∃ added, final.2.variables = state.variables ++ added) ∧
        final.2.entries = state.entries ∧ MapT types final.2.variables final.1 from
    this registers {} state h ⟨#[], by simp⟩ rfl (MapT.empty _)
  intro rest
  induction rest with
  | nil => intro result current hc hle he hr; exact ⟨hc, hle, he, hr⟩
  | cons register rest ih =>
      intro result current hc hle he hr
      simp only [List.foldl_cons]
      split
      · exact ih result current hc hle he hr
      · obtain ⟨n1, n2, n3, n4⟩ := newRange_T register current hc
        obtain ⟨added, hadd⟩ := hle
        refine ih _ _ n1 ⟨added.push { type := types register }, by rw [n3, hadd]; simp⟩
          (n4.trans he) ?_
        rw [n3]
        refine (hr.push _).insert register _ ?_
        rw [← n3]; exact n2

/-! ## The whole splitting -/

theorem splitStart_T : TI types splitStart := by
  refine ⟨by simp [splitStart], fun index parent hparent => ?_, by simp [splitStart]⟩
  simp only [splitStart, List.getElem?_toArray] at hparent
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hparent
  simp only [List.getElem_range] at heq
  subst heq; rfl

theorem recordStep_T (indices : Std.HashMap Nat Nat) (state : RangeState)
    (pair : RTL.node × RTL.instruction) (h : TI types state) :
    TI types (recordStep types indices state pair) := by
  obtain ⟨u1, ⟨ua, u2⟩, u3, u4⟩ := addRanges_T (RTL.instr_uses pair.2) state h
  obtain ⟨d1, ⟨da, d2⟩, d3, d4⟩ := addRanges_T (RTL.instr_defs pair.2).toList _ u1
  refine ⟨d1.size, d1.par, fun info hinfo => ?_⟩
  simp only [recordStep, Array.toList_push, List.mem_append, List.mem_singleton] at hinfo
  have mono : ∀ {m : IndexMap}, MapT types (addRanges types (RTL.instr_uses pair.2) state).2.variables m →
      MapT types (addRanges types (RTL.instr_defs pair.2).toList
        (addRanges types (RTL.instr_uses pair.2) state).2).2.variables m := by
    intro m hm k v hk
    obtain ⟨r, hr, hv⟩ := hm k v hk
    refine ⟨r, hr, ?_⟩
    rw [d2, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).1]; exact hv
  rcases hinfo with hinfo | rfl
  · exact d1.maps info hinfo
  · exact ⟨mono u4, MapT.empty _, mono u4, d4⟩

theorem record_foldl_T (indices : Std.HashMap Nat Nat) :
    ∀ (rest : List (RTL.node × RTL.instruction)) (state : RangeState), TI types state →
      TI types (rest.foldl (recordStep types indices) state)
  | [], _, h => h
  | pair :: rest, state, h => record_foldl_T indices rest _ (recordStep_T indices state pair h)

theorem TI.of_sameButPreds {state next : RangeState} (h : TI types state)
    (hsame : SameButPreds state next) : TI types next := by
  obtain ⟨hv, hp, hs, hq⟩ := hsame
  refine ⟨hv ▸ hp ▸ h.size, hv ▸ hp ▸ h.par, fun info hinfo => ?_⟩
  obtain ⟨index, hindex, rfl⟩ := List.getElem_of_mem hinfo
  have hlt : index < next.entries.size := by simpa using hindex
  have hentry : Allocator.Complete.entryOf next index = next.entries[index] := by
    simp [CompCert4Lean.Allocator.Complete.entryOf, hlt]
  have hb := entryOf_T h index
  obtain ⟨q1, q2, q3, q4, _⟩ := hq index
  simp only [Array.getElem_toList]
  rw [← hentry, hv]
  exact ⟨q1 ▸ hb.1, q2 ▸ hb.2.1, q3 ▸ hb.2.2.1, q4 ▸ hb.2.2.2⟩

/-- **Ranges are typed.** After splitting, each map value under `regKey r` is the variable
`{ type := types r }`. -/
theorem splitRanges_types (source : RTL.function)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat) (entry : Nat) :
    TI types (splitRanges source types instructions indices entry).1 := by
  rw [splitRanges_eq]
  simp only
  have rok := record_foldl_T (types := types) indices instructions.toList splitStart splitStart_T
  generalize instructions.toList.foldl (recordStep types indices) splitStart = recorded at rok
  obtain ⟨l1, -, -⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => Or.inr hp) (by simp)
  have lok := rok.of_sameButPreds l1
  generalize linkAll recorded (List.range' 0 recorded.entries.size) = linked at lok
  have iok : TI types (splitInitial linked) := by
    refine ⟨lok.size, lok.par, fun info hinfo => ?_⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.maps original horiginal
    exact ⟨this.2.2.1, MapT.empty _, this.2.2.1, this.2.2.2⟩
  have fok := splitFixpoint_preserves (TI types) (fun index state _ hstate =>
      (splitStep_T index state hstate).1)
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _) iok
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at fok
  obtain ⟨a1, ⟨added, a2⟩, -, a4⟩ := addRanges_T source.fn_params fixed fok
  have hbefore : MapT types (addRanges types source.fn_params fixed).2.variables
      (fixed.entries[entry]?.getD {}).before := by
    intro k v hk
    obtain ⟨r, hr, hv⟩ := (entryOf_T fok entry).1 k v hk
    refine ⟨r, hr, ?_⟩
    rw [a2, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).1]; exact hv
  exact (mergeRanges_T _ _ _ a1 a4 hbefore).1

/-- The root of a range recorded for `r` is the variable `{ type := types r }`. -/
theorem TI.root {state : RangeState} (h : TI types state) {map : IndexMap}
    (hmap : MapT types state.variables map) (r : Registers.reg) (value : Nat)
    (hv : map[regKey r]? = some value) :
    state.variables[rangeRoot state.parents value]? = some { type := types r } := by
  obtain ⟨r', hr, hx⟩ := hmap _ _ hv
  rw [regKey_inj hr] at hx
  rw [root_eq h]; exact hx

end CompCert4Lean.Allocator.Complete.RangeTypes
