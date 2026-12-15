import CompCert4Lean.Allocator.Complete.WellFormed

/-!
# Spill rounds preserve XTL well-formedness

Spill code only mentions existing variables or fresh temporaries, so a spill round maps a
well-formed original function to a well-formed function, and fails only on inputs that are
not well-formed. Facts of the form "this index is a variable" are threaded as a lower
bound on the number of variables (`SpillAt bound`), which only grows.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST

/-- Equations and emitted code mention only existing variables. -/
def SpillOK (state : SpillState) : Prop :=
  (∀ equation ∈ state.equations,
      equation.value < state.variables.size ∧ equation.temporary < state.variables.size) ∧
    ∀ instruction ∈ state.code.toList, InstrWF state.variables.size instruction

/-- `SpillOK`, with at least `bound` variables. -/
def SpillAt (bound : Nat) (state : SpillState) : Prop :=
  SpillOK state ∧ bound ≤ state.variables.size

theorem SpillAt.mono {small large : Nat} {state : SpillState} (h : SpillAt large state)
    (hle : small ≤ large) : SpillAt small state := ⟨h.1, Nat.le_trans hle h.2⟩

theorem SpillAt.raise {bound value : Nat} {state : SpillState} (h : SpillAt bound state)
    (hvalue : value < state.variables.size) : SpillAt (max bound (value + 1)) state :=
  ⟨h.1, by have := h.2; omega⟩

theorem SpillAt.self {bound : Nat} {state : SpillState} (h : SpillAt bound state) :
    SpillAt state.variables.size state := ⟨h.1, Nat.le_refl _⟩

theorem spillOK_push (state : SpillState) (info : Variable) (h : SpillOK state) :
    SpillOK { state with variables := state.variables.push info } := by
  refine ⟨fun equation hequation => ?_, fun instruction hinstruction => ?_⟩
  · have := h.1 equation hequation
    simp only [Array.size_push]; omega
  · exact (h.2 instruction hinstruction).mono (by simp)

theorem spillTemporary_spec (value bound : Nat) (h : value < bound) :
    SOutcome [] (SpillAt bound) (fun result state => SpillAt bound state ∧
      result < state.variables.size) (spillTemporary value) := by
  intro state hstate
  have hbound := hstate.2
  obtain ⟨info, hinfo⟩ : ∃ info, state.variables[value]? = some info :=
    Option.isSome_iff_exists.mp (by simp; omega)
  unfold spillTemporary
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hinfo, set, StateT.set, StateT.pure]
  refine ⟨⟨spillOK_push _ _ hstate.1, ?_⟩, ?_⟩ <;> simp only [Array.size_push] <;> omega

theorem killValue_spec (value bound : Nat) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state) (killValue value) := by
  intro state hstate
  refine ⟨⟨fun equation hequation => hstate.1.1 equation ?_, hstate.1.2⟩, hstate.2⟩
  simp only [killEquation, List.mem_filter] at hequation
  exact hequation.1

theorem rememberValue_spec (value temporary bound : Nat) (hvalue : value < bound)
    (htemporary : temporary < bound) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state)
      (rememberValue value temporary) := by
  intro state hstate
  refine ⟨⟨fun equation hequation => ?_, hstate.1.2⟩, hstate.2⟩
  simp only [List.mem_cons] at hequation
  rcases hequation with rfl | hequation
  · exact ⟨Nat.lt_of_lt_of_le hvalue hstate.2, Nat.lt_of_lt_of_le htemporary hstate.2⟩
  · exact hstate.1.1 equation hequation

theorem emitSpill_spec (instruction : XInstruction) (bound : Nat) (h : InstrWF bound instruction) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state) (emitSpill instruction) := by
  intro state hstate
  refine ⟨⟨hstate.1.1, fun other hother => ?_⟩, hstate.2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hother
  rcases hother with hother | rfl
  · exact hstate.1.2 other hother
  · exact h.mono hstate.2

theorem forM_emitSpill_spec (code : List XInstruction) (bound : Nat)
    (h : ∀ instruction ∈ code, InstrWF bound instruction) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state) (code.forM emitSpill) :=
  SOutcome.forM _ code fun instruction hinstruction =>
    emitSpill_spec instruction bound (h instruction hinstruction)

theorem forM_killValue_spec (values : List Nat) (bound : Nat) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state) (values.forM killValue) :=
  SOutcome.forM _ values fun value _ => killValue_spec value bound

theorem reloadValue_spec (spilled : IndexSet) (value bound : Nat) (h : value < bound) :
    SOutcome [] (SpillAt bound) (fun result state => SpillAt bound state ∧
      result < state.variables.size) (reloadValue spilled value) := by
  unfold reloadValue
  refine SOutcome.ite (fun _ => SOutcome.pure fun s hs => ⟨hs, Nat.lt_of_lt_of_le h hs.2⟩)
    fun _ => ?_
  refine SOutcome.get_bind fun current _ => ?_
  split
  · rename_i equation hfind
    refine SOutcome.bind (SOutcome.modify' (Q := fun _ s => SpillAt bound s ∧
      equation.temporary < s.variables.size) fun s hs => ?_) fun _ =>
        SOutcome.pure fun _ hs => hs
    obtain ⟨rfl, hs⟩ := hs
    exact ⟨hs, (hs.1.1 equation (List.mem_of_find?_eq_some hfind)).2⟩
  · refine SOutcome.bind (SOutcome.mono (spillTemporary_spec value bound h) (fun _ hs => hs.2)
      (fun _ h => h) fun _ _ h => h) fun temporary => ?_
    refine SOutcome.mono (P := SpillAt (max bound (temporary + 1))) ?_
      (fun _ hs => hs.1.raise hs.2) (fun _ h => h) (fun _ _ h => h)
    have hvalue : value < max bound (temporary + 1) := by omega
    have htemp : temporary < max bound (temporary + 1) := by omega
    have hwf : InstrWF (max bound (temporary + 1)) (.reload value temporary) :=
      ⟨by simp [instrVars]; omega, trivial⟩
    exact SOutcome.bind (emitSpill_spec _ _ hwf) fun _ =>
      SOutcome.bind (rememberValue_spec value temporary _ hvalue htemp) fun _ =>
        SOutcome.pure fun _ hs => ⟨hs.mono (by omega), by have := hs.2; omega⟩

theorem reloadValues_spec (spilled : IndexSet) :
    ∀ (values : List Nat) (bound : Nat), (∀ value ∈ values, value < bound) →
      SOutcome [] (SpillAt bound) (fun results state => SpillAt bound state ∧
        results.length = values.length ∧ ∀ result ∈ results, result < state.variables.size)
        (values.mapM (reloadValue spilled))
  | [], _, _ => SOutcome.pure fun _ hs => ⟨hs, rfl, by simp⟩
  | value :: rest, bound, h => by
      rw [List.mapM_cons]
      refine SOutcome.bind (reloadValue_spec spilled value bound (h value (by simp))) fun result => ?_
      refine SOutcome.mono (P := SpillAt (max bound (result + 1))) ?_
        (fun _ hs => hs.1.raise hs.2) (fun _ h => h) (fun _ _ h => h)
      have hrest := reloadValues_spec spilled rest (max bound (result + 1)) fun other hother => by
        have := h other (by simp [hother]); omega
      refine SOutcome.bind hrest fun results =>
        SOutcome.pure fun _ hs' => ⟨hs'.1.mono (by omega), by simp [hs'.2.1], ?_⟩
      intro other hother
      rcases List.mem_cons.mp hother with rfl | hother
      · have := hs'.1.2; omega
      · exact hs'.2.2 other hother

theorem saveValue_spec (spilled : IndexSet) (value bound : Nat) (h : value < bound) :
    SOutcome [] (SpillAt bound) (fun result state => SpillAt bound state ∧
      result.1 < state.variables.size ∧ ∀ instruction ∈ result.2,
        InstrWF state.variables.size instruction) (saveValue spilled value) := by
  unfold saveValue
  refine SOutcome.bind (killValue_spec value bound) fun _ => ?_
  refine SOutcome.ite (fun _ => SOutcome.pure fun s hs => ⟨hs, by have := hs.2; omega, by simp⟩)
    fun _ => ?_
  refine SOutcome.bind (spillTemporary_spec value bound h) fun temporary => ?_
  refine SOutcome.mono (P := SpillAt (max bound (temporary + 1))) ?_
    (fun _ hs => hs.1.raise hs.2) (fun _ h => h) (fun _ _ h => h)
  have hvalue : value < max bound (temporary + 1) := by omega
  have htemp : temporary < max bound (temporary + 1) := by omega
  refine SOutcome.bind (rememberValue_spec value temporary _ hvalue htemp) fun _ =>
    SOutcome.pure fun _ hs' => ⟨hs'.mono (by omega), by have := hs'.2; omega, ?_⟩
  intro instruction hinstruction
  simp only [List.mem_singleton] at hinstruction
  subst hinstruction
  exact ⟨by simp [instrVars]; have := hs'.2; omega, trivial⟩

theorem reloadBuiltin_spec (spilled : IndexSet) :
    ∀ (argument : builtin_arg Nat) (bound : Nat),
      (∀ value ∈ params_of_builtin_arg argument, value < bound) →
      SOutcome [] (SpillAt bound) (fun result state => SpillAt bound state ∧
        ∀ value ∈ params_of_builtin_arg result, value < state.variables.size)
        (reloadBuiltin spilled argument)
  | .BA value, bound, h => by
      unfold reloadBuiltin
      refine SOutcome.bind (reloadValue_spec spilled value bound
        (h value (by simp [params_of_builtin_arg]))) fun result =>
          SOutcome.pure fun _ hs => ⟨hs.1, ?_⟩
      intro other hother
      simp [params_of_builtin_arg] at hother
      subst hother; exact hs.2
  | .BA_splitlong first second, bound, h | .BA_addptr first second, bound, h => by
      unfold reloadBuiltin
      have hfirst : ∀ value ∈ params_of_builtin_arg first, value < bound := fun value hv =>
        h value (by simp [params_of_builtin_arg, hv])
      have hsecond : ∀ value ∈ params_of_builtin_arg second, value < bound := fun value hv =>
        h value (by simp [params_of_builtin_arg, hv])
      refine SOutcome.bind (reloadBuiltin_spec spilled first bound hfirst) fun first' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hfirst'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) (fun _ _ h => h)
      refine SOutcome.bind (reloadBuiltin_spec spilled second s.variables.size fun value hv =>
        Nat.lt_of_lt_of_le (hsecond value hv) hs.2) fun second' =>
          SOutcome.pure fun s' hs' => ⟨hs'.1.mono hs.2, ?_⟩
      intro value hvalue
      simp only [params_of_builtin_arg, List.mem_append] at hvalue
      rcases hvalue with hvalue | hvalue
      · exact Nat.lt_of_lt_of_le (hfirst' value hvalue) hs'.1.2
      · exact hs'.2 value hvalue
  | .BA_int _, _, _ | .BA_long _, _, _ | .BA_float _, _, _ | .BA_single _, _, _
  | .BA_loadstack _ _, _, _ | .BA_addrstack _, _, _ | .BA_loadglobal _ _ _, _, _
  | .BA_addrglobal _ _, _, _ => by
      unfold reloadBuiltin
      exact SOutcome.pure fun _ hs => ⟨hs, by simp [params_of_builtin_arg]⟩

theorem reloadBuiltins_spec (spilled : IndexSet) :
    ∀ (arguments : List (builtin_arg Nat)) (bound : Nat),
      (∀ value ∈ params_of_builtin_args arguments, value < bound) →
      SOutcome [] (SpillAt bound) (fun results state => SpillAt bound state ∧
        ∀ value ∈ params_of_builtin_args results, value < state.variables.size)
        (arguments.mapM (reloadBuiltin spilled))
  | [], _, _ => SOutcome.pure fun _ hs => ⟨hs, by simp [params_of_builtin_args]⟩
  | argument :: rest, bound, h => by
      rw [List.mapM_cons]
      simp only [params_of_builtin_args_cons, List.mem_append] at h
      refine SOutcome.bind (reloadBuiltin_spec spilled argument bound fun v hv => h v (Or.inl hv))
        fun argument' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hargument'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) (fun _ _ h => h)
      refine SOutcome.bind (reloadBuiltins_spec spilled rest s.variables.size fun v hv =>
        Nat.lt_of_lt_of_le (h v (Or.inr hv)) hs.2) fun rest' =>
          SOutcome.pure fun s' hs' => ⟨hs'.1.mono hs.2, ?_⟩
      intro value hvalue
      simp only [params_of_builtin_args_cons, List.mem_append] at hvalue
      rcases hvalue with hvalue | hvalue
      · exact Nat.lt_of_lt_of_le (hargument' value hvalue) hs'.1.2
      · exact hs'.2 value hvalue

theorem saveBuiltin_spec (spilled : IndexSet) :
    ∀ (result : builtin_res Nat) (bound : Nat),
      (∀ value ∈ params_of_builtin_res result, value < bound) →
      SOutcome [] (SpillAt bound) (fun output state => SpillAt bound state ∧
        (∀ value ∈ params_of_builtin_res output.1, value < state.variables.size) ∧
        ∀ instruction ∈ output.2, InstrWF state.variables.size instruction)
        (saveBuiltin spilled result)
  | .BR value, bound, h => by
      unfold saveBuiltin
      refine SOutcome.bind (saveValue_spec spilled value bound
        (h value (by simp [params_of_builtin_res]))) fun saved =>
          SOutcome.pure fun _ hs => ⟨hs.1, ?_, hs.2.2⟩
      intro other hother
      simp [params_of_builtin_res] at hother
      subst hother; exact hs.2.1
  | .BR_none, _, _ => by
      unfold saveBuiltin
      exact SOutcome.pure fun _ hs => ⟨hs, by simp [params_of_builtin_res], by simp⟩
  | .BR_splitlong high low, bound, h => by
      unfold saveBuiltin
      have hhigh : ∀ value ∈ params_of_builtin_res high, value < bound := fun value hv =>
        h value (by simp [params_of_builtin_res, hv])
      have hlow : ∀ value ∈ params_of_builtin_res low, value < bound := fun value hv =>
        h value (by simp [params_of_builtin_res, hv])
      refine SOutcome.bind (saveBuiltin_spec spilled high bound hhigh) fun high' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hhigh', hcode⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) (fun _ _ h => h)
      refine SOutcome.bind (saveBuiltin_spec spilled low s.variables.size fun value hv =>
        Nat.lt_of_lt_of_le (hlow value hv) hs.2) fun low' =>
          SOutcome.pure fun s' hs' => ⟨hs'.1.mono hs.2, ?_, ?_⟩
      · intro value hvalue
        simp only [params_of_builtin_res, List.mem_append] at hvalue
        rcases hvalue with hvalue | hvalue
        · exact Nat.lt_of_lt_of_le (hhigh' value hvalue) hs'.1.2
        · exact hs'.2.1 value hvalue
      · intro instruction hinstruction
        rcases List.mem_append.mp hinstruction with hinstruction | hinstruction
        · exact (hcode instruction hinstruction).mono hs'.1.2
        · exact hs'.2.2 instruction hinstruction

theorem trimEquations_mem : ∀ (count maxAge : Nat) (equations : List Equation),
    ∀ equation ∈ trimEquations count maxAge equations, ∃ original ∈ equations,
      equation.value = original.value ∧ equation.temporary = original.temporary
  | 0, _, _ => by simp [trimEquations]
  | _ + 1, _, [] => by simp [trimEquations]
  | count + 1, maxAge, first :: rest => by
      intro equation hequation
      simp only [trimEquations] at hequation
      split at hequation
      · rcases List.mem_cons.mp hequation with rfl | hequation
        · exact ⟨first, by simp, rfl, rfl⟩
        · obtain ⟨original, horiginal, h⟩ := trimEquations_mem count maxAge rest equation hequation
          exact ⟨original, by simp [horiginal], h⟩
      · simp at hequation

theorem trim_spec (maxAge bound : Nat) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state)
      (modify fun state => { state with equations := trimEquations 3 maxAge state.equations } :
        SpillM Unit) := by
  refine SOutcome.modify' fun s hs => ⟨⟨fun equation hequation => ?_, hs.1.2⟩, hs.2⟩
  obtain ⟨original, horiginal, hvalue, htemporary⟩ :=
    trimEquations_mem 3 maxAge s.equations equation hequation
  rw [hvalue, htemporary]
  exact hs.1.1 original horiginal

theorem clear_spec (bound : Nat) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state)
      (modify fun state => { state with equations := [] } : SpillM Unit) :=
  SOutcome.modify' fun _ hs => ⟨⟨by simp, hs.1.2⟩, hs.2⟩

/-- Raise the ghost bound to include `value`, given that it is a variable. -/
theorem SOutcome.raise {α : Type} {bound value : Nat} {Q : α → SpillState → Prop}
    {x : SpillM α} (hx : SOutcome [] (SpillAt (max bound (value + 1))) Q x) :
    SOutcome [] (fun state => SpillAt bound state ∧ value < state.variables.size) Q x :=
  SOutcome.mono hx (fun _ hs => hs.1.raise hs.2) (fun _ h => h) (fun _ _ h => h)

theorem lt_of_vars {instruction : XInstruction} {bound value : Nat}
    (h : InstrWF bound instruction) (hvalue : value ∈ instrVars instruction) : value < bound :=
  h.1 value hvalue

theorem spillInstruction_spec (spilled : IndexSet) (maxAge bound : Nat)
    (instruction : XInstruction) (hwf : InstrWF bound instruction)
    (hspill : isSpillCode instruction = false) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state)
      (spillInstruction spilled maxAge instruction) := by
  unfold spillInstruction
  refine SOutcome.bind (trim_spec maxAge bound) fun _ => ?_
  have hv := fun value (h : value ∈ instrVars instruction) => lt_of_vars hwf h
  cases instruction with
  | move source destination =>
      have hsource := hv source (by simp [instrVars])
      have hdestination := hv destination (by simp [instrVars])
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · exact SOutcome.bind (clear_spec bound) fun _ =>
          SOutcome.bind (emitSpill_spec _ bound hwf) fun _ => clear_spec bound
      refine SOutcome.ite (fun _ => ?_) fun _ => ?_
      · refine SOutcome.bind (reloadValue_spec spilled source bound hsource) fun temporary => ?_
        refine SOutcome.raise ?_
        have hwf' : InstrWF (max bound (temporary + 1)) (.spill temporary destination) :=
          ⟨by simp [instrVars]; omega, trivial⟩
        refine SOutcome.bind (emitSpill_spec _ _ hwf') fun _ => ?_
        refine SOutcome.bind (killValue_spec destination _) fun _ => ?_
        refine SOutcome.mono (rememberValue_spec destination temporary _ (by omega) (by omega))
          (fun _ h => h) (fun _ h => h) fun _ _ h => h.mono (by omega)
      · refine SOutcome.bind (emitSpill_spec _ bound hwf) fun _ => killValue_spec destination bound
  | reload | spill => simp [isSpillCode] at hspill
  | parmove sources destinations integerTemp floatTemp =>
      exact SOutcome.bind (emitSpill_spec _ bound hwf) fun _ => forM_killValue_spec _ bound
  | op operation arguments result =>
      have hresult := hv result (by simp [instrVars])
      have harguments : ∀ value ∈ arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      have hshape : twoAddress operation = true → arguments ≠ [] := hwf.2
      dsimp only
      split
      · rename_i first rest heq
        have hfirst := harguments first (by simp)
        have hrest : ∀ value ∈ rest, value < bound := fun value h => harguments value (by simp [h])
        split
        · refine SOutcome.bind (reloadValues_spec spilled rest bound hrest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hlength, hrest'⟩ => ?_
          refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
            (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
          have hwf' : InstrWF s.variables.size (.op operation (first :: rest') result) := by
            refine ⟨fun value hvalue => ?_, fun _ => by simp⟩
            simp only [instrVars, List.mem_cons] at hvalue
            rcases hvalue with rfl | rfl | hvalue
            · exact Nat.lt_of_lt_of_le hresult hs.2
            · exact Nat.lt_of_lt_of_le hfirst hs.2
            · exact hrest' value hvalue
          exact SOutcome.bind (emitSpill_spec _ _ hwf') fun _ => killValue_spec result _
        · refine SOutcome.bind (spillTemporary_spec result bound hresult) fun temporary => ?_
          refine SOutcome.raise ?_
          refine SOutcome.bind (reloadValues_spec spilled rest _ fun value h => by
            have := hrest value h; omega) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hlength, hrest'⟩ => ?_
          refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
            (fun _ h => h) fun _ _ (h : SpillAt _ _) => (h.mono hs.2).mono (by omega)
          have hb := hs.2
          have hmove : InstrWF s.variables.size (.move first temporary) :=
            ⟨by simp [instrVars]; omega, trivial⟩
          have hop : InstrWF s.variables.size (.op operation (temporary :: rest') temporary) := by
            refine ⟨fun value hvalue => ?_, fun _ => by simp⟩
            simp only [instrVars, List.mem_cons] at hvalue
            rcases hvalue with rfl | rfl | hvalue
            · omega
            · omega
            · exact hrest' value hvalue
          have hsave : InstrWF s.variables.size (.spill temporary result) :=
            ⟨by simp [instrVars]; omega, trivial⟩
          refine SOutcome.bind (emitSpill_spec _ _ hmove) fun _ => ?_
          refine SOutcome.bind (emitSpill_spec _ _ hop) fun _ => ?_
          refine SOutcome.bind (emitSpill_spec _ _ hsave) fun _ => ?_
          refine SOutcome.bind (killValue_spec result _) fun _ => ?_
          exact rememberValue_spec result temporary _ (by omega) (by omega)
        · refine SOutcome.bind (killValue_spec result bound) fun _ => ?_
          refine SOutcome.bind (rememberValue_spec first result bound hfirst hresult) fun _ => ?_
          have hmove : InstrWF bound (.move first result) := ⟨by simp [instrVars]; omega, trivial⟩
          refine SOutcome.bind (emitSpill_spec _ _ hmove) fun _ => ?_
          refine SOutcome.bind (reloadValues_spec spilled rest bound hrest) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hlength, hrest'⟩ => ?_
          refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
            (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
          have hb := hs.2
          have hop : InstrWF s.variables.size (.op operation (result :: rest') result) := by
            refine ⟨fun value hvalue => ?_, fun _ => by simp⟩
            simp only [instrVars, List.mem_cons] at hvalue
            rcases hvalue with rfl | rfl | hvalue
            · omega
            · omega
            · exact hrest' value hvalue
          exact SOutcome.bind (emitSpill_spec _ _ hop) fun _ => killValue_spec result _
        · refine SOutcome.bind (spillTemporary_spec result bound hresult) fun temporary => ?_
          refine SOutcome.raise ?_
          refine SOutcome.bind (rememberValue_spec first temporary _ (by omega) (by omega)) fun _ => ?_
          have hreload : InstrWF (max bound (temporary + 1)) (.reload first temporary) :=
            ⟨by simp [instrVars]; omega, trivial⟩
          refine SOutcome.bind (emitSpill_spec _ _ hreload) fun _ => ?_
          refine SOutcome.bind (reloadValues_spec spilled rest _ fun value h => by
            have := hrest value h; omega) fun rest' => ?_
          refine SOutcome.of_forall fun s ⟨hs, hlength, hrest'⟩ => ?_
          refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
            (fun _ h => h) fun _ _ (h : SpillAt _ _) => (h.mono hs.2).mono (by omega)
          have hb := hs.2
          have hop : InstrWF s.variables.size (.op operation (temporary :: rest') temporary) := by
            refine ⟨fun value hvalue => ?_, fun _ => by simp⟩
            simp only [instrVars, List.mem_cons] at hvalue
            rcases hvalue with rfl | rfl | hvalue
            · omega
            · omega
            · exact hrest' value hvalue
          have hsave : InstrWF s.variables.size (.spill temporary result) :=
            ⟨by simp [instrVars]; omega, trivial⟩
          refine SOutcome.bind (emitSpill_spec _ _ hop) fun _ => ?_
          refine SOutcome.bind (emitSpill_spec _ _ hsave) fun _ => ?_
          refine SOutcome.bind (killValue_spec result _) fun _ => ?_
          refine SOutcome.bind (killValue_spec temporary _) fun _ => ?_
          exact rememberValue_spec result temporary _ (by omega) (by omega)
      · rename_i args _ _ _
        refine SOutcome.bind (reloadValues_spec spilled args bound harguments) fun arguments' => ?_
        refine SOutcome.of_forall fun s ⟨hs, hlength, harguments'⟩ => ?_
        refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
        refine SOutcome.bind (saveValue_spec spilled result _ (Nat.lt_of_lt_of_le hresult hs.2))
          fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hsaved, hafter⟩ => ?_
        refine SOutcome.mono (P := SpillAt s'.variables.size) ?_ (fun _ h => h ▸ hs'.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs'.2
        have hop : InstrWF s'.variables.size (.op operation arguments' saved.1) := by
          refine ⟨fun value hvalue => ?_, fun htwo => ?_⟩
          · simp only [instrVars, List.mem_cons] at hvalue
            rcases hvalue with rfl | hvalue
            · exact hsaved
            · exact Nat.lt_of_lt_of_le (harguments' value hvalue) hs'.2
          · intro hnil
            subst hnil
            exact hshape htwo (List.length_eq_zero_iff.mp (by simpa using hlength.symm))
        exact SOutcome.bind (emitSpill_spec _ _ hop) fun _ => forM_emitSpill_spec _ _ hafter
  | load chunk address arguments destination =>
      have hdestination := hv destination (by simp [instrVars])
      have harguments : ∀ value ∈ arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      refine SOutcome.bind (reloadValues_spec spilled arguments bound harguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, _, harguments'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
      refine SOutcome.bind (saveValue_spec spilled destination _
        (Nat.lt_of_lt_of_le hdestination hs.2)) fun saved => ?_
      refine SOutcome.of_forall fun s' ⟨hs', hsaved, hafter⟩ => ?_
      refine SOutcome.mono (P := SpillAt s'.variables.size) ?_ (fun _ h => h ▸ hs'.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs'.2
      have hload : InstrWF s'.variables.size (.load chunk address arguments' saved.1) := by
        refine ⟨fun value hvalue => ?_, trivial⟩
        simp only [instrVars, List.mem_cons] at hvalue
        rcases hvalue with rfl | hvalue
        · exact hsaved
        · exact Nat.lt_of_lt_of_le (harguments' value hvalue) hs'.2
      exact SOutcome.bind (emitSpill_spec _ _ hload) fun _ => forM_emitSpill_spec _ _ hafter
  | store chunk address arguments source =>
      have hsource := hv source (by simp [instrVars])
      have harguments : ∀ value ∈ arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      refine SOutcome.bind (reloadValues_spec spilled arguments bound harguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, _, harguments'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
      refine SOutcome.bind (reloadValue_spec spilled source _
        (Nat.lt_of_lt_of_le hsource hs.2)) fun source' => ?_
      refine SOutcome.of_forall fun s' ⟨hs', hsource'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s'.variables.size) ?_ (fun _ h => h ▸ hs'.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs'.2
      have hstore : InstrWF s'.variables.size (.store chunk address arguments' source') := by
        refine ⟨fun value hvalue => ?_, trivial⟩
        simp only [instrVars, List.mem_cons] at hvalue
        rcases hvalue with rfl | hvalue
        · exact hsource'
        · exact Nat.lt_of_lt_of_le (harguments' value hvalue) hs'.2
      exact emitSpill_spec _ _ hstore
  | call sign target arguments results =>
      have hrest : ∀ value ∈ arguments ++ results, value < bound := fun value h =>
        hv value (by simp only [instrVars, List.mem_append] at h ⊢; rcases h with h | h <;> simp [h])
      have K : ∀ target', SOutcome [] (fun state => SpillAt bound state ∧
          ∀ value ∈ targetUses target', value < state.variables.size) (fun _ state => SpillAt bound state)
          (do emitSpill (.call sign target' arguments results)
              modify fun state => { state with equations := [] } : SpillM Unit) := by
        intro target'
        refine SOutcome.of_forall fun s ⟨hs, htarget⟩ => ?_
        refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
        have hcall : InstrWF s.variables.size (.call sign target' arguments results) := by
          refine ⟨fun value hvalue => ?_, trivial⟩
          simp only [instrVars, List.mem_append] at hvalue
          rcases hvalue with (hvalue | hvalue) | hvalue
          · exact htarget value hvalue
          · exact Nat.lt_of_lt_of_le (hrest value (by simp [hvalue])) hs.2
          · exact Nat.lt_of_lt_of_le (hrest value (by simp [hvalue])) hs.2
        exact SOutcome.bind (emitSpill_spec _ _ hcall) fun _ => clear_spec _
      refine SOutcome.bind (clear_spec _) fun _ => ?_
      cases target with
      | inl value =>
          exact SOutcome.bind (SOutcome.map (reloadValue_spec spilled value bound
            (hv value (by simp [instrVars, targetUses])))
            fun result s h => ⟨h.1, by simp [targetUses]; exact h.2⟩) K
      | inr symbol => exact SOutcome.bind (SOutcome.pure fun _ hs => ⟨hs, by simp [targetUses]⟩) K
  | tailcall sign target arguments =>
      have hrest : ∀ value ∈ arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      have K : ∀ target', SOutcome [] (fun state => SpillAt bound state ∧
          ∀ value ∈ targetUses target', value < state.variables.size) (fun _ state => SpillAt bound state)
          (do emitSpill (.tailcall sign target' arguments)
              modify fun state => { state with equations := [] } : SpillM Unit) := by
        intro target'
        refine SOutcome.of_forall fun s ⟨hs, htarget⟩ => ?_
        refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
        have hcall : InstrWF s.variables.size (.tailcall sign target' arguments) := by
          refine ⟨fun value hvalue => ?_, trivial⟩
          simp only [instrVars, List.mem_append] at hvalue
          rcases hvalue with hvalue | hvalue
          · exact htarget value hvalue
          · exact Nat.lt_of_lt_of_le (hrest value hvalue) hs.2
        exact SOutcome.bind (emitSpill_spec _ _ hcall) fun _ => clear_spec _
      refine SOutcome.bind (clear_spec _) fun _ => ?_
      cases target with
      | inl value =>
          exact SOutcome.bind (SOutcome.map (reloadValue_spec spilled value bound
            (hv value (by simp [instrVars, targetUses])))
            fun result s h => ⟨h.1, by simp [targetUses]; exact h.2⟩) K
      | inr symbol => exact SOutcome.bind (SOutcome.pure fun _ hs => ⟨hs, by simp [targetUses]⟩) K
  | builtin external arguments result =>
      have harguments : ∀ value ∈ params_of_builtin_args arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      have hresult : ∀ value ∈ params_of_builtin_res result, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      have K : SOutcome [] (fun state => SpillAt bound state) (fun _ state => SpillAt bound state)
          (do
            let arguments ← arguments.mapM (reloadBuiltin spilled)
            let (result, after) ← saveBuiltin spilled result
            emitSpill (.builtin external arguments result)
            after.forM emitSpill
            if clearsAroundBuiltin external then
              modify fun state => { state with equations := [] } : SpillM Unit) := by
        refine SOutcome.bind (reloadBuiltins_spec spilled arguments bound harguments) fun arguments' => ?_
        refine SOutcome.of_forall fun s ⟨hs, harguments'⟩ => ?_
        refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
        refine SOutcome.bind (saveBuiltin_spec spilled result _ fun value h =>
          Nat.lt_of_lt_of_le (hresult value h) hs.2) fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hsaved, hafter⟩ => ?_
        refine SOutcome.mono (P := SpillAt s'.variables.size) ?_ (fun _ h => h ▸ hs'.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs'.2
        have hbuiltin : InstrWF s'.variables.size (.builtin external arguments' saved.1) := by
          refine ⟨fun value hvalue => ?_, trivial⟩
          simp only [instrVars, List.mem_append] at hvalue
          rcases hvalue with hvalue | hvalue
          · exact Nat.lt_of_lt_of_le (harguments' value hvalue) hs'.2
          · exact hsaved value hvalue
        refine SOutcome.bind (emitSpill_spec _ _ hbuiltin) fun _ => ?_
        refine SOutcome.bind (forM_emitSpill_spec _ _ hafter) fun _ => ?_
        split
        · exact clear_spec _
        · exact SOutcome.pure fun _ hs => hs
      have K2 : SOutcome [] (fun state => SpillAt bound state) (fun _ state => SpillAt bound state)
          (do
            let (result, after) ← saveBuiltin spilled result
            emitSpill (.builtin external arguments result)
            after.forM emitSpill : SpillM Unit) := by
        refine SOutcome.bind (saveBuiltin_spec spilled result _ hresult) fun saved => ?_
        refine SOutcome.of_forall fun s' ⟨hs', hsaved, hafter⟩ => ?_
        refine SOutcome.mono (P := SpillAt s'.variables.size) ?_ (fun _ h => h ▸ hs'.self)
          (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs'.2
        have hbuiltin : InstrWF s'.variables.size (.builtin external arguments saved.1) := by
          refine ⟨fun value hvalue => ?_, trivial⟩
          simp only [instrVars, List.mem_append] at hvalue
          rcases hvalue with hvalue | hvalue
          · exact Nat.lt_of_lt_of_le (harguments value hvalue) hs'.2
          · exact hsaved value hvalue
        exact SOutcome.bind (emitSpill_spec _ _ hbuiltin) fun _ => forM_emitSpill_spec _ _ hafter
      cases external <;> first
        | exact K
        | exact K2
        | exact SOutcome.bind (clear_spec bound) fun _ => K
        | exact SOutcome.bind (forM_killValue_spec _ bound) fun _ => K2
  | cond condition arguments ifTrue ifFalse =>
      have harguments : ∀ value ∈ arguments, value < bound := fun value h =>
        hv value (by simp [instrVars, h])
      refine SOutcome.bind (reloadValues_spec spilled arguments bound harguments) fun arguments' => ?_
      refine SOutcome.of_forall fun s ⟨hs, _, harguments'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
      exact emitSpill_spec _ _ ⟨fun value hvalue => harguments' value hvalue, trivial⟩
  | jumptable argument targets =>
      have hargument := hv argument (by simp [instrVars])
      refine SOutcome.bind (reloadValue_spec spilled argument bound hargument) fun argument' => ?_
      refine SOutcome.of_forall fun s ⟨hs, hargument'⟩ => ?_
      refine SOutcome.mono (P := SpillAt s.variables.size) ?_ (fun _ h => h ▸ hs.self)
        (fun _ h => h) fun _ _ (h : SpillAt _ _) => h.mono hs.2
      exact emitSpill_spec _ _ ⟨by simp [instrVars]; exact hargument', trivial⟩
  | ret arguments =>
      exact SOutcome.bind (emitSpill_spec _ bound hwf) fun _ => clear_spec bound
  | branch successor => exact emitSpill_spec _ bound hwf

/-- Invariant of the spill traversal: blocks are the original blocks, possibly rewritten with
code over the current variables, and pending entries name blocks with valid equations. -/
def TraversalInv (original : XFunction) (pending : List (Nat × List Equation))
    (blocks : Array XBlock) (state : SpillState) : Prop :=
  blocks.size = original.blocks.size ∧ original.variables.size ≤ state.variables.size ∧
    (∀ block ∈ blocks.toList, (∀ predecessor ∈ block.predecessors,
        predecessor < original.blocks.size) ∧
      ∀ instruction ∈ block.instructions, InstrWF state.variables.size instruction) ∧
    ∀ entry ∈ pending, entry.1 < original.blocks.size ∧ ∀ equation ∈ entry.2,
      equation.value < state.variables.size ∧ equation.temporary < state.variables.size

def TraversalPost (original : XFunction) (result : Array XBlock × SpillState × IndexSet) : Prop :=
  result.1.size = original.blocks.size ∧ original.variables.size ≤ result.2.1.variables.size ∧
    ∀ block ∈ result.1.toList, (∀ predecessor ∈ block.predecessors,
        predecessor < original.blocks.size) ∧
      ∀ instruction ∈ block.instructions, InstrWF result.2.1.variables.size instruction


theorem spillStep_spec (spilled : IndexSet) (maxAge bound : Nat) (b : Bool)
    (instruction : XInstruction) (hwf : InstrWF bound instruction)
    (hspill : isSpillCode instruction = false) :
    SOutcome [] (SpillAt bound) (fun _ state => SpillAt bound state)
      (spillStep spilled maxAge b instruction) := by
  unfold spillStep
  split
  · exact SOutcome.bind (clear_spec bound) fun _ =>
      SOutcome.bind (spillInstruction_spec spilled maxAge bound instruction hwf hspill) fun _ =>
        clear_spec bound
  · exact spillInstruction_spec spilled maxAge bound instruction hwf hspill

theorem spillTraversal_spec (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (hwf : XWellFormed original) (hno : NoSpillCode original)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (h : TraversalInv original pending blocks state) :
    Outcome [] (TraversalPost original)
      (spillTraversal original spilled maxAge pending visited blocks state) := by
  obtain ⟨hsize, hvars, hblocks, hpending⟩ := h
  match hp : pending with
  | [] =>
      rw [spillTraversal]
      exact ⟨hsize, hvars, hblocks⟩
  | (index, equations) :: pending =>
      rw [spillTraversal]
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte]
        exact spillTraversal_spec original spilled maxAge hwf hno pending visited blocks state
          ⟨hsize, hvars, hblocks, fun entry hentry => hpending entry (by simp [hentry])⟩
      · simp only [hvisited, Bool.false_eq_true, ↓reduceDIte]
        have hentry := hpending (index, equations) (by simp)
        split
        · rename_i hblock
          have := hentry.1
          rw [Array.getElem?_eq_none_iff] at hblock
          omega
        rename_i block hblock
        have hmem : block ∈ original.blocks.toList :=
          Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
        let start : SpillState := { state with equations, code := #[] }
        have hstart : SpillAt state.variables.size start :=
          ⟨⟨fun equation hequation => hentry.2 equation hequation, by simp [start]⟩, Nat.le_refl _⟩
        have hforM : SOutcome [] (SpillAt state.variables.size)
            (fun _ s => SpillAt state.variables.size s)
            (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))) :=
          SOutcome.forM _ _ fun instruction hinstruction =>
            spillStep_spec spilled maxAge _ _ instruction
              (((hwf.2 block hmem).2 instruction hinstruction).mono hvars)
              (hno block hmem instruction hinstruction)
        refine Outcome.bind (hforM start hstart) fun result hresult => ?_
        obtain ⟨_, final⟩ := result
        refine spillTraversal_spec original spilled maxAge hwf hno _ _ _ final
          ⟨by simp [hsize], Nat.le_trans hvars hresult.2, fun other hother => ?_,
            fun entry hentry' => ?_⟩
        · rcases mem_set!_toList _ _ _ _ hother with hother | rfl
          · exact ⟨(hblocks other hother).1, fun instruction hinstruction =>
              ((hblocks other hother).2 instruction hinstruction).mono hresult.2⟩
          · exact ⟨(hwf.2 block hmem).1, fun instruction hinstruction =>
              hresult.1.2 instruction (by simpa using hinstruction)⟩
        · rcases List.mem_append.mp hentry' with hentry' | hentry'
          · obtain ⟨successor, _, hsuccessor⟩ := List.mem_filterMap.mp hentry'
            split at hsuccessor
            · rename_i next hnext
              split at hsuccessor
              · cases hsuccessor
                exact ⟨(Array.getElem?_eq_some_iff.mp hnext).1, fun equation hequation =>
                  hresult.1.1 equation hequation⟩
              · cases hsuccessor
            · cases hsuccessor
          · have := hpending entry (by simp [hentry'])
            exact ⟨this.1, fun equation hequation => by
              have := this.2 equation hequation
              have h2 : state.variables.size ≤ final.variables.size := hresult.2
              omega⟩
termination_by (Measures.unvisited visited original.blocks.size, pending.length)
decreasing_by
  all_goals subst hp
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp ‹original.blocks[index]? = some _›).1
    · exact Bool.eq_false_iff.mpr ‹_›

/-- A spill round over a well-formed original function cannot fail and yields a well-formed
function with the same blocks and entry, and at least the original variables. -/
theorem insertSpills_spec (original : XFunction) (spilled : IndexSet) (round : Nat)
    (hwf : XWellFormed original) (hno : NoSpillCode original) :
    Outcome [] (fun result => XWellFormed result.1 ∧ result.1.entry = original.entry ∧
        result.1.blocks.size = original.blocks.size ∧
        original.variables.size ≤ result.1.variables.size)
      (insertSpills original spilled round) := by
  unfold insertSpills
  refine Outcome.bind (spillTraversal_spec original spilled _ hwf hno _ {} original.blocks
    { variables := original.variables } ⟨rfl, Nat.le_refl _, fun block hblock => hwf.2 block hblock,
      fun entry hentry => ?_⟩) fun result hresult => ?_
  · simp only [List.mem_map, List.mem_append, List.mem_cons, List.mem_filter,
      List.mem_range] at hentry
    obtain ⟨index, hindex, rfl⟩ := hentry
    refine ⟨?_, by simp⟩
    rcases hindex with (rfl | ⟨h, _⟩) | h
    · exact hwf.1
    · exact h
    · exact h
  · obtain ⟨blocks, state, _⟩ := result
    obtain ⟨hsize, hvars, hblocks⟩ := hresult
    exact ⟨⟨by simp only [hsize]; exact hwf.1, fun block hblock => by
      simp only [hsize]; exact hblocks block hblock⟩, rfl, hsize, hvars⟩

end CompCert4Lean.Allocator.Complete
