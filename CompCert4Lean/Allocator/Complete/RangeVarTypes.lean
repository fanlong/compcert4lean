import CompCert4Lean.Allocator.Complete.RangeTypes
import CompCert4Lean.Allocator.Complete.BuiltinFacts

/-!
# Unfixed range variables have a register's type

Every variable `splitLiveRanges` creates beyond the machine-register variables is
`{ type := types r }` for an RTL register `r` (`splitLiveRanges_unfixed`): ranges are only ever
added by `newRange (types r)`. The proof follows `RangeTypes.splitRanges_types`.
-/

namespace CompCert4Lean.Allocator.Complete.RangeVarTypes

open CompCert4Lean.Allocator.Complete RangeTypes
open CompCert4Lean.Common.AST CompCert4Lean.Backend

variable {types : RTLtyping.regenv}

/-- Every unfixed variable has the type of an RTL register. -/
def VT0 (types : RTLtyping.regenv) (V : Array Variable) : Prop :=
  ∀ (i : Nat) (y : CompCert4Lean.Allocator.Complete.Variable), V[i]? = some y → y.fixed = none → ∃ r, y.type = types r

theorem VT0.push {V : Array Variable} (h : VT0 types V) (r : Registers.reg) :
    VT0 types (V.push { type := types r }) := by
  intro i y hi hf
  rw [Array.getElem?_push] at hi
  split at hi
  · cases hi; exact ⟨r, rfl⟩
  · exact h i y hi hf

theorem addRanges_vt (registers : List Registers.reg) (state : RangeState) (h : VT0 types state.variables) :
    VT0 types (addRanges types registers state).2.variables := by
  unfold addRanges
  suffices ∀ (rest : List Registers.reg) (result : IndexMap) (current : RangeState),
      VT0 types current.variables →
      VT0 types (rest.foldl (fun (accumulated : IndexMap × RangeState) register =>
        match accumulated with
        | (result, state) =>
          if result.contains (regKey register) then (result, state)
          else
            let (index, state) := newRange (types register) state
            (result.insert (regKey register) index, state)) (result, current)).2.variables from
    this registers {} state h
  intro rest
  induction rest with
  | nil => intro result current hc; exact hc
  | cons register rest ih =>
      intro result current hc
      simp only [List.foldl_cons]
      split
      · exact ih result current hc
      · exact ih _ _ (by simp only [newRange]; exact hc.push register)

theorem recordStep_vt (indices : Std.HashMap Nat Nat) (state : RangeState)
    (pair : RTL.node × RTL.instruction) (h : VT0 types state.variables) :
    VT0 types (recordStep types indices state pair).variables :=
  addRanges_vt _ _ (addRanges_vt _ _ h)

theorem record_foldl_vt (indices : Std.HashMap Nat Nat) :
    ∀ (rest : List (RTL.node × RTL.instruction)) (state : RangeState), VT0 types state.variables →
      VT0 types (rest.foldl (recordStep types indices) state).variables
  | [], _, h => h
  | pair :: rest, state, h => record_foldl_vt indices rest _ (recordStep_vt indices state pair h)

theorem splitStart_vt : VT0 types splitStart.variables := by
  intro i y hi hf
  simp only [splitStart, splitStartVariables, List.getElem?_toArray, Array.getElem?_map,
    Option.map_eq_some_iff] at hi
  obtain ⟨m, -, rfl⟩ := hi
  cases hf

theorem splitRanges_vt (source : RTL.function)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat) (entry : Nat) :
    VT0 types (splitRanges source types instructions indices entry).1.variables := by
  rw [splitRanges_eq]
  simp only
  have rok := record_foldl_T (types := types) indices instructions.toList splitStart splitStart_T
  have rvt := record_foldl_vt (types := types) indices instructions.toList splitStart splitStart_vt
  generalize instructions.toList.foldl (recordStep types indices) splitStart = recorded at rok rvt
  obtain ⟨l1, -, -⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => Or.inr hp) (by simp)
  have lok := rok.of_sameButPreds l1
  have lvt : VT0 types (linkAll recorded (List.range' 0 recorded.entries.size)).variables := by
    rw [l1.1]; exact rvt
  generalize linkAll recorded (List.range' 0 recorded.entries.size) = linked at lok lvt
  have iok : TI types (splitInitial linked) := by
    refine ⟨lok.size, lok.par, fun info hinfo => ?_⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.maps original horiginal
    exact ⟨this.2.2.1, MapT.empty _, this.2.2.1, this.2.2.2⟩
  have fok := splitFixpoint_preserves (fun st => TI types st ∧ VT0 types st.variables)
    (fun index state _ hstate => ⟨(splitStep_T index state hstate.1).1,
      by rw [(splitStep_T index state hstate.1).2]; exact hstate.2⟩)
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _) ⟨iok, lvt⟩
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at fok
  obtain ⟨a1, ⟨added, a2⟩, -, a4⟩ := addRanges_T source.fn_params fixed fok.1
  have hbefore : MapT types (addRanges types source.fn_params fixed).2.variables
      (fixed.entries[entry]?.getD {}).before := by
    intro k v hk
    obtain ⟨r, hr, hv⟩ := (entryOf_T fok.1 entry).1 k v hk
    refine ⟨r, hr, ?_⟩
    rw [a2, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).1]; exact hv
  rw [(mergeRanges_T _ _ _ a1 a4 hbefore).2.1]
  exact addRanges_vt _ _ fok.2

theorem splitLiveRanges_vt {f : RTL.function} {r}
    (h : splitLiveRanges f types = .ok r) : VT0 types r.1.variables := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       exact splitRanges_vt _ _ _ _)

end CompCert4Lean.Allocator.Complete.RangeVarTypes
