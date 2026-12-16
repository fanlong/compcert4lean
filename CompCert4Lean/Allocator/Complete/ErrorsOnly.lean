import CompCert4Lean.Allocator.Complete.LTLWF
import CompCert4Lean.Allocator.Complete.SpillingWF
import CompCert4Lean.Allocator.Complete.SpillLoop
import CompCert4Lean.Backend.RTLtypingComplete

/-!
# Which error messages `allocate` can still raise

`allocate_errors_only`: on the System V profile, with a well-formed reserved-register context,
well-typed RTL and inline assembly that fits the register file, `allocate` either succeeds
or fails with one of `allocateMessages` — the colouring failures (§2 of `COMPLETENESS.md`)
and the LTL emitter's semantic checks.
Every structural check (variable and block indices, arity, entry, missing live ranges,
split-long results, the spill-round restart, missing source operands), the spill-temporary
check and the spill loop's `noProgressError` are unreachable.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend Backend.Locations X86.Machregs

theorem requiresRegister_subset {index : Nat} :
    ∀ {instruction : XInstruction}, index ∈ requiresRegister instruction →
      index ∈ instrVars instruction := by
  intro instruction h
  cases instruction with
  | builtin external arguments result =>
      cases external <;> simp_all [requiresRegister, instrVars]
  | _ => simp_all [requiresRegister, instrVars]

theorem neededSpills_outcome (function : XFunction) (coloring : Coloring) (hwf : XWellFormed function)
    (hsize : function.variables.size ≤ coloring.locations.size) :
    Outcome [registerMessage] (fun _ => True) (neededSpills function coloring) := by
  unfold neededSpills
  simp only [← Array.forIn_toList]
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial fun block hblock state _ => ?_)
    fun _ _ => trivial
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial
    fun instruction hinstruction state _ => ?_) fun _ _ => trivial
  have hbound : ∀ value ∈ instrVars instruction, value < coloring.locations.size := fun value h =>
    Nat.lt_of_lt_of_le (((hwf.2 block hblock).2 instruction hinstruction).1 value h) hsize
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial
    fun index hindex state _ => ?_) fun _ _ => ?_
  · refine Outcome.bind (allocatedLocation_outcome coloring index
      (hbound index (requiresRegister_subset hindex))) fun _ _ => ?_
    split <;> trivial
  · have hreg : registerMessage ∈ [registerMessage] := List.mem_singleton_self _
    split
    · refine Outcome.bind (allocatedLocation_outcome coloring _ (hbound _ (by simp [instrVars])))
        fun _ _ => ?_
      refine Outcome.bind (allocatedLocation_outcome coloring _ (hbound _ (by simp [instrVars])))
        fun _ _ => ?_
      split
      · split <;> trivial
      · trivial
    · exact Outcome.bind (allocatedRegister_outcome coloring _
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
    · exact Outcome.bind (allocatedRegister_outcome coloring _
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
    · refine Outcome.bind (allocatedRegister_outcome coloring _
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => ?_
      exact Outcome.bind (allocatedRegister_outcome coloring _
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
    · trivial

theorem Outcome.forIn_count {allowed : List String} {γ : Type} {β : Type}
    (measure : β → Nat) (f : γ → β → Except String (ForInStep β)) :
    ∀ (values : List γ) (init : β),
      (∀ value ∈ values, ∀ state, Outcome allowed (fun step =>
        ∃ next, step = .yield next ∧ measure next = measure state + 1) (f value state)) →
      Outcome allowed (fun result => measure result = measure init + values.length)
        (ForIn.forIn values init f)
  | [], _, _ => by simp [Outcome]; rfl
  | value :: rest, init, h => by
      rw [List.forIn_cons]
      refine Outcome.bind (h value (by simp) init) fun step hstep => ?_
      obtain ⟨next, rfl, hnext⟩ := hstep
      refine (Outcome.forIn_count measure f rest next fun other hother =>
        h other (by simp [hother])).mono (fun _ h => h) fun _ h => ?_
      simp only [List.length_cons]; omega

def colorMessages : List String :=
  ["unspillable temporary has no available machine register", "missing color for an interference node",
    "empty machine register class"]

theorem assignColors_outcome (context : AllocationContext) (function : XFunction)
    (state : ColoringState) :
    Outcome colorMessages (fun coloring => coloring.locations.size = function.variables.size)
      (assignColors context function state) := by
  unfold assignColors
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial fun index _ state _ => ?_)
    fun _ _ => ?_
  · dsimp only
    repeat' split
    all_goals first
      | trivial
      | exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
          fun _ h => h.elim
  · dsimp only
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine Outcome.bind (Outcome.forIn_count Array.size _ _ _ fun index _ locations => ?_)
      fun result hresult => ?_
    · split
      · exact ⟨_, rfl, Array.size_push _⟩
      · split
        · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
            fun _ h => h.elim
        · split
          · exact ⟨_, rfl, Array.size_push _⟩
          · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [colorMessages]))
              fun _ h => h.elim
    · show result.size = _
      simp [hresult, Std.Legacy.Range.size]

theorem findColoring_outcome (configuration : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (liveness : Liveness) :
    Outcome colorMessages (fun coloring => coloring.locations.size = function.variables.size)
      (findColoring configuration context function liveness) := by
  unfold findColoring
  exact assignColors_outcome _ _ _

/-- The messages the allocation rounds can raise. Neither the spill-temporary check nor
`noProgressError` can fire under `SpillReady` (`SpillLoop.allocationRounds_retry`). -/
def roundMessages : List String :=
  colorMessages ++ ltlMessages

theorem Outcome.withEq {α : Type} {allowed : List String} {Q : α → Prop} {x : Except String α}
    (h : Outcome allowed Q x) : Outcome allowed (fun a => Q a ∧ x = .ok a) x := by
  cases x with
  | ok value => exact ⟨h, rfl⟩
  | error message => exact h

theorem allocationRounds_outcome (configuration : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (dead : Nat) (hwf : XWellFormed original) (hno : NoSpillCode original)
    (hready : Provenance.SpillReady original) :
    ∀ (round : Nat) (spilled : IndexSet), SpillLoop.RoundInv original round spilled →
      Outcome roundMessages (fun _ => True)
        (allocationRounds configuration context original dead round spilled)
  | round, spilled, hinv => by
      have hfirst : Outcome [] (fun r : XFunction × Nat => XWellFormed r.1 ∧
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
            (.ok r : Except String (XFunction × Nat)))
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) := by
        refine Outcome.withEq ?_
        split
        · exact hwf
        · exact (insertSpills_spec original spilled round hwf hno).mono (fun _ h => by simp at h)
            fun _ h => h.1
      rw [allocationRounds]
      split
      rotate_left
      all_goals
        rename_i hround
        simp only [hround, Bool.false_eq_true, ite_true, ite_false] at hfirst
      all_goals
        refine Outcome.bind (hfirst.mono (fun _ h => by simp at h) fun _ h => h) fun r hr => ?_
        obtain ⟨liveness, hliveness⟩ := analyzeLiveness_ok r.1 fun b hb p hp =>
          (hr.1.2 b hb).1 p hp
        refine Outcome.bind (P := fun l => analyzeLiveness r.1 = .ok l) (by rw [hliveness]; rfl)
          fun liveness hliveness => ?_
        refine Outcome.bind ((findColoring_outcome configuration context r.1 liveness).withEq.mono
          (fun m hm => by simp only [roundMessages, List.mem_append]; exact Or.inl hm)
          fun _ h => h) fun coloring hcoloring => ?_
        refine Outcome.bind ((neededSpills_outcome r.1 coloring hr.1
          (Nat.le_of_eq hcoloring.1.symm)).withEq.mono
          (fun m hm => by simp_all [roundMessages, ltlMessages]) fun _ h => h) fun needed hneeded => ?_
        split
        · exact Outcome.bind ((emitLTL_outcome r.1 coloring hr.1
            (Nat.le_of_eq hcoloring.1.symm)).mono
            (fun m hm => by simp only [roundMessages, List.mem_append]; exact Or.inr hm)
            fun _ h => h) fun _ _ => trivial
        · rename_i hne
          have h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
              (.ok (r.1, r.2) : Except String (XFunction × Nat)) := by
            simp only [hround, Bool.false_eq_true, ite_true, ite_false]; exact hr.2
          obtain ⟨⟨v, hv, hvs⟩, hlt, hinv', -⟩ := SpillLoop.allocationRounds_retry configuration
            context original dead round spilled r.1 r.2 liveness coloring needed hready
            hinv h1 hliveness hcoloring.2 hneeded.2 (by simpa using hne)
          have hany : (needed.toList.any fun index => index >= original.variables.size) = false := by
            rw [List.any_eq_false]
            intro x hx
            simpa using hlt x (Std.TreeSet.mem_toList.mp hx)
          have hsize : spilled.size < (setUnion spilled needed).size ∧
              (setUnion spilled needed).size ≤ original.variables.size :=
            ⟨SpillLoop.size_lt_union hv hvs, SpillLoop.size_le_of_lt fun x hx =>
              hinv'.1 x (Std.TreeSet.mem_iff_contains.mp hx)⟩
          rw [hany]
          simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hsize]
          exact allocationRounds_outcome configuration context original dead hwf hno hready
            (round + 1) (setUnion spilled needed) hinv'
termination_by _ spilled => original.variables.size - spilled.size
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- The messages `allocate` can raise under the completeness premises. -/
def allocateMessages : List String := roundMessages

/-- Under the four allocator premises and a well-typed source, `allocate` fails only with a
colouring failure or one of the LTL emitter's semantic checks (`ltlMessages`). -/
theorem allocate_errors_only (configuration : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) (env : RTLtyping.regenv)
    (hwin : X86_64.Archi.win64 configuration = false)
    (hreserved : reservedWellFormed context = true)
    (hwt : RTLtyping.wt_function configuration source env)
    (hasm : ∀ types, RTLtyping.type_function configuration source = .OK types →
      builtinFits context types source = true) :
    Outcome allocateMessages (fun _ => True) (allocate configuration context source) := by
  obtain ⟨types, htypes⟩ := RTLtyping.type_function_complete configuration source env hwt
  have hwt' := RTLtyping.type_function_correct configuration source types htypes
  have hfits := hasm types htypes
  simp only [builtinFits, Option.isNone_iff_eq_none] at hfits
  unfold allocate
  simp only [hwin, hreserved, htypes, Bool.false_eq_true, ↓reduceIte]
  refine Outcome.bind (P := fun t => t = types) (Outcome.pure rfl) fun t ht => ?_
  subst ht
  rw [hfits]
  refine Outcome.bind ((buildXTL_spec configuration source t hwt').mono (fun _ h => by simp at h)
    fun _ h => h) fun initial hinitial => ?_
  obtain ⟨liveness, hliveness⟩ := analyzeLiveness_ok initial fun b hb p hp =>
    (hinitial.1.2 b hb).1 p hp
  rw [hliveness]
  obtain ⟨hwf, hno, -⟩ := eliminateDeadCode_wf initial liveness hinitial.1 hinitial.2.1
  exact allocationRounds_outcome configuration context _ _ hwf hno
    (eliminateDeadCode_spillReady initial liveness hinitial.2.2.2.1) 0 ∅
    (SpillLoop.roundInv_start _)

end CompCert4Lean.Allocator.Complete
