import CompCert4Lean.Allocator.Complete.XTLWF

/-!
# `buildXTL` succeeds and produces well-formed XTL

The block builders (`makeBlock`, `parallel`, `fixed`, ...) only mention existing
variables. On a well-typed function in the 64-bit System V profile, none of their
arity, split-long or live-range checks can fail.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend Backend.Locations Lib.Maps

/-- Cached fixed-location indices name existing variables, and every machine register has
its own variable. -/
def BuildOK (state : BuildState) : Prop :=
  (∀ locations, state.fixedLocations = some locations →
    ∀ pair ∈ locations.toList, pair.2 < state.variables.size) ∧
  X86.Machregs.all_mregs.length ≤ state.variables.size

/-- `large` extends the variable table `small`. -/
def Extends (small large : Array Variable) : Prop :=
  small.size ≤ large.size ∧ ∀ x < small.size, large[x]? = small[x]?

theorem Extends.refl (vars : Array Variable) : Extends vars vars := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b c : Array Variable} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2 x (Nat.lt_of_lt_of_le hx h1.1)).trans (h1.2 x hx)⟩

theorem Extends.push (vars : Array Variable) (info : Variable) : Extends vars (vars.push info) :=
  ⟨by simp, fun x hx => by simp [Array.getElem?_push, Nat.ne_of_lt hx]⟩

/-- `BuildOK`, with a variable table extending `prefix`. -/
def BuildAt (pre : Array Variable) (state : BuildState) : Prop :=
  BuildOK state ∧ Extends pre state.variables

theorem BuildAt.mono {small large : Array Variable} {state : BuildState} (h : BuildAt large state)
    (he : Extends small large) : BuildAt small state := ⟨h.1, he.trans h.2⟩

theorem BuildAt.self {pre : Array Variable} {state : BuildState} (h : BuildAt pre state) :
    BuildAt state.variables state := ⟨h.1, Extends.refl _⟩

/-- `x` names a variable of `vars` that is not fixed to a stack slot. -/
def GoodIn (vars : Array Variable) (x : Nat) : Prop :=
  x < vars.size ∧ Provenance.NotStack (vars[x]?.getD { type := .Tint })

theorem GoodIn.mono {a b : Array Variable} {x : Nat} (h : GoodIn a x) (he : Extends a b) : GoodIn b x :=
  ⟨Nat.lt_of_lt_of_le h.1 he.1, by rw [he.2 x h.1]; exact h.2⟩

/-- The spill-readiness conditions of one instruction, relative to the variable table `vars`. -/
def Ready (vars : Array Variable) (instruction : XInstruction) : Prop :=
  (∀ x ∈ Provenance.registerTemps instruction, GoodIn vars x) ∧
    (∀ op args result, instruction = .op op args result → twoAddress op = true → GoodIn vars result) ∧
    LTLReady.InsShapeIn vars instruction

theorem InsShapeIn.mono {a b : Array Variable} {i : XInstruction} (h : LTLReady.InsShapeIn a i)
    (he : Extends a b) : LTLReady.InsShapeIn b i := by
  cases i with
  | parmove sources destinations integerTemp floatTemp =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨Nat.lt_of_lt_of_le h1 he.1, Nat.lt_of_lt_of_le h2 he.1, h3, h4, ?_⟩
      rw [he.2 _ h1, he.2 _ h2]; exact h5
  | op operation arguments result => cases arguments <;> exact h
  | _ => trivial

theorem Ready.mono {a b : Array Variable} {i : XInstruction} (h : Ready a i) (he : Extends a b) :
    Ready b i := ⟨fun x hx => (h.1 x hx).mono he,
      fun op args r hr ht => (h.2.1 op args r hr ht).mono he, InsShapeIn.mono h.2.2 he⟩

theorem BuildOK.push {state : BuildState} (h : BuildOK state) (info : Variable)
    (locations : Option (Array (loc × Nat)))
    (hlocations : ∀ all, locations = some all → ∀ pair ∈ all.toList, pair.2 ≤ state.variables.size) :
    BuildOK { variables := state.variables.push info, fixedLocations := locations } := by
  refine ⟨fun all hall pair hpair => ?_, by simp; have := h.2; omega⟩
  have := hlocations all hall pair hpair
  simp; omega

theorem fresh_spec (pre : Array Variable) (type : typ) :
    SOutcome [] (BuildAt pre) (fun index state => BuildAt pre state ∧ GoodIn state.variables index)
      (fresh type) := by
  intro state hstate
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    set, StateT.set, Except.bind, Except.pure, StateT.pure]
  refine ⟨⟨BuildOK.push hstate.1 _ _ fun all hall pair hpair => ?_,
    hstate.2.trans (Extends.push _ _)⟩, by simp, ?_⟩
  · exact Nat.le_of_lt (hstate.1.1 all hall pair hpair)
  · simp only [Array.getElem?_push, ↓reduceIte, Option.getD_some]
    intro _ _ _ h; cases h

theorem scanFixed_bound (variables : Array Variable) :
    ∀ pair ∈ (Id.run do
        let mut locations := #[]
        for index in [:variables.size] do
          if let some previous := (variables[index]?.getD { type := .Tint }).fixed then
            locations := locations.push (previous, index)
        return locations : Array (loc × Nat)).toList, pair.2 < variables.size := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run, bind_pure]
  refine forIn_id_invariant (fun (locations : Array (loc × Nat)) =>
      ∀ pair ∈ locations.toList, pair.2 < variables.size) _ _ _ (fun pair h => by simp at h) ?_
  intro index hindex locations hlocations
  have hlt : index < variables.size := by
    simp only [List.mem_range', Std.Legacy.Range.size] at hindex; omega
  split
  · intro pair hpair
    simp only [Id.run, pure, ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hpair
    rcases hpair with hpair | rfl
    · exact hlocations pair hpair
    · exact hlt
  · exact hlocations

theorem fixed_spec (pre : Array Variable) (location : loc) :
    SOutcome [] (BuildAt pre) (fun index state => BuildAt pre state ∧ index < state.variables.size)
      (fixed location) := by
  unfold fixed
  refine SOutcome.get_bind fun s hs => ?_
  have key : ∀ L : Array (loc × Nat), (∀ pair ∈ L.toList, pair.2 < s.variables.size) →
      SOutcome [] (fun s' => s' = s ∧ BuildAt pre s')
        (fun index state => BuildAt pre state ∧ index < state.variables.size)
        (do
          for (previous, index) in L do
            if locEqual previous location then
              if s.fixedLocations.isNone then
                set { s with fixedLocations := some L }
              return index
          let index := s.variables.size
          set { s with
            variables := s.variables.push { type := Loc.type location, fixed := some location }
            fixedLocations := some (L.push (location, index)) }
          return index : BuildM Nat) := by
    intro L hL
    have hLs : BuildAt pre { s with fixedLocations := some L } :=
      ⟨⟨fun all hall pair hpair => by cases hall; exact hL pair hpair, hs.1.2⟩, hs.2⟩
    refine SOutcome.bind (R := fun (r : Option Nat × PUnit) s' => BuildAt pre s' ∧
        s'.variables = s.variables ∧ ∀ i, r.1 = some i → i < s.variables.size) ?_ fun r => ?_
    · refine SOutcome.mono (SOutcome.forIn_array (fun (r : Option Nat × PUnit) s' => BuildAt pre s' ∧
          s'.variables = s.variables ∧ ∀ i, r.1 = some i → i < s.variables.size) _ L (none, ()) ?_)
        (fun s' h => ⟨h.2, h.1 ▸ rfl, by simp⟩) (fun _ h => h) (fun _ _ h => h)
      intro value hvalue r
      obtain ⟨previous, index⟩ := value
      have hindex : index < s.variables.size := hL _ hvalue
      dsimp only
      refine SOutcome.ite (fun _ => ?_) (fun _ => SOutcome.pure fun s' h => ⟨h.1, h.2.1, by simp⟩)
      refine SOutcome.ite (fun _ => ?_) (fun _ => SOutcome.pure fun s' h => ⟨h.1, h.2.1, by simp [hindex]⟩)
      exact SOutcome.bind (SOutcome.set (Q := fun _ s' => s' = _) fun _ _ => rfl) fun _ =>
        SOutcome.pure fun s' h => by subst h; exact ⟨hLs, rfl, by simp [hindex]⟩
    · obtain ⟨result, _⟩ := r
      cases result with
      | some index => exact SOutcome.pure fun s' h => ⟨h.1, h.2.1 ▸ h.2.2 index rfl⟩
      | none =>
          refine SOutcome.bind (SOutcome.set (Q := fun _ s' => s' = _) fun _ _ => rfl) fun _ => SOutcome.pure fun s' h => ?_
          subst h
          refine ⟨⟨BuildOK.push hs.1 _ _ fun all hall pair hpair => ?_, ?_⟩, by simp⟩
          · cases hall
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hpair
            rcases hpair with hpair | rfl
            · exact Nat.le_of_lt (hL pair hpair)
            · exact Nat.le_refl _
          · exact hs.2.trans (Extends.push _ _)
  refine key _ ?_
  split
  · exact hs.1.1 _ ‹_›
  · exact scanFixed_bound _

/-- Instructions that mention only variables of `vars`, contain no spill code, and are
spill-ready. -/
def CodeWF (vars : Array Variable) (code : List XInstruction) : Prop :=
  ∀ instruction ∈ code, InstrWF vars.size instruction ∧ isSpillCode instruction = false ∧
    Ready vars instruction

theorem CodeWF.mono {a b : Array Variable} {code : List XInstruction} (h : CodeWF a code)
    (he : Extends a b) : CodeWF b code := fun i hi =>
  ⟨(h i hi).1.mono he.1, (h i hi).2.1, (h i hi).2.2.mono he⟩

theorem CodeWF.append {vars : Array Variable} {left right : List XInstruction} (hl : CodeWF vars left)
    (hr : CodeWF vars right) : CodeWF vars (left ++ right) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hl i hi
  · exact hr i hi

theorem CodeWF.nil (vars : Array Variable) : CodeWF vars [] := by simp [CodeWF]

theorem CodeWF.singleton {vars : Array Variable} {instruction : XInstruction}
    (h : InstrWF vars.size instruction) (hno : isSpillCode instruction = false)
    (hready : Ready vars instruction) : CodeWF vars [instruction] := by
  simp [CodeWF, h, hno, hready]

/-- An instruction with no register temporaries that is not an operation is ready. -/
theorem Ready.plain {vars : Array Variable} {instruction : XInstruction}
    (htemps : Provenance.registerTemps instruction = [])
    (hop : ∀ op args result, instruction ≠ .op op args result) : Ready vars instruction := by
  refine ⟨by simp [htemps], fun op args result h => absurd h (hop op args result), ?_⟩
  cases instruction with
  | parmove => simp [Provenance.registerTemps] at htemps
  | op op args result => exact absurd rfl (hop op args result)
  | _ => trivial

theorem moveList_spec (sources destinations : List Nat) (vars : Array Variable)
    (hlen : sources.length = destinations.length) (hsources : ∀ v ∈ sources, v < vars.size)
    (hdestinations : ∀ v ∈ destinations, v < vars.size) :
    Outcome [] (CodeWF vars) (moveList sources destinations) := by
  unfold moveList
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  show CodeWF vars _
  intro i hi
  obtain ⟨⟨source, destination⟩, hpair, hi⟩ := List.mem_filterMap.mp hi
  have hs := hsources _ (List.of_mem_zip hpair).1
  have hd := hdestinations _ (List.of_mem_zip hpair).2
  split at hi
  · cases hi
  · cases hi
    exact ⟨⟨by simp [instrVars, hs, hd], trivial⟩, rfl,
      Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h⟩

theorem SOutcome.and {σ α : Type} {allowed : List String} {P : σ → Prop} {Q R : α → σ → Prop}
    {x : StateT σ (Except String) α} (hq : SOutcome allowed P Q x) (hr : SOutcome allowed P R x) :
    SOutcome allowed P (fun a s => Q a s ∧ R a s) x := by
  intro s hs
  have h1 := hq s hs; have h2 := hr s hs
  revert h1 h2
  cases x.run s with
  | ok value => exact fun h1 h2 => ⟨h1, h2⟩
  | error message => exact fun h1 _ => h1

theorem fresh_exact (type : typ) (s0 : BuildState) :
    SOutcome [] (fun s => s = s0) (fun index state => index = s0.variables.size ∧
      state.variables = s0.variables.push { type }) (fresh type) := by
  intro state hstate
  subst hstate
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    set, StateT.set, Except.bind, Except.pure, StateT.pure]
  exact ⟨rfl, rfl⟩

theorem parallel_spec (sources destinations : List Nat) (pre : Array Variable)
    (hlen : sources.length = destinations.length) (hsources : ∀ v ∈ sources, v < pre.size)
    (hdestinations : ∀ v ∈ destinations, v < pre.size) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (parallel sources destinations) := by
  unfold parallel
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  split
  · exact SOutcome.pure fun s hs => ⟨hs, CodeWF.nil _⟩
  · exact SOutcome.liftM (moveList_spec _ _ pre hlen hsources hdestinations)
      fun s hs code hcode => ⟨hs, hcode.mono hs.2⟩
  · refine SOutcome.of_forall fun s hs => ?_
    refine SOutcome.bind (SOutcome.and (SOutcome.mono (fresh_spec s.variables .Tint)
      (fun _ h => h ▸ hs.self) (fun _ h => h) fun _ _ h => h) (fresh_exact .Tint s)) fun integerTemp => ?_
    refine SOutcome.of_forall fun s1 hs1 => ?_
    refine SOutcome.bind (SOutcome.and (SOutcome.mono (fresh_spec s1.variables .Tfloat)
      (fun _ h => h ▸ hs1.1.1.self) (fun _ h => h) fun _ _ h => h) (fresh_exact .Tfloat s1))
      fun floatTemp => ?_
    refine SOutcome.pure fun s2 hs2 => ?_
    obtain ⟨hs1, hi, hv1⟩ := hs1
    obtain ⟨hs2, hf, hv2⟩ := hs2
    have e1 := hs.2; have e2 := hs1.1.2; have e3 := hs2.1.2
    have g1 := hs1.2.mono e3; have g2 := hs2.2
    have hsrc : ∀ v ∈ sources ++ destinations, v < s.variables.size := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact Nat.lt_of_lt_of_le (hsources v hv) e1.1
      · exact Nat.lt_of_lt_of_le (hdestinations v hv) e1.1
    have hfs : floatTemp = s.variables.size + 1 := by rw [hf, hv1]; simp
    refine ⟨⟨hs2.1.1, e1.trans (e2.trans e3)⟩, CodeWF.singleton ⟨fun v hv => ?_, hlen⟩ rfl
      ⟨fun x hx => ?_, fun _ _ _ h => XInstruction.noConfusion h, ?_⟩⟩
    · have := e1.1; have := e2.1; have := e3.1; have := g1.1; have := g2.1
      simp only [instrVars, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (hv | hv) | rfl | rfl
      · have := hsources v hv; omega
      · have := hdestinations v hv; omega
      · omega
      · omega
    · simp only [Provenance.registerTemps, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact g1
      · exact g2
    · have hvars : s2.variables = (s.variables.push { type := .Tint }).push { type := .Tfloat } := by
        rw [hv2, hv1]
      refine ⟨g1.1, g2.1, fun h => ?_, fun h => ?_, ?_⟩
      · have := hsrc _ h; omega
      · have := hsrc _ h; omega
      · rw [hvars, hi, hfs]
        have h1 : ((s.variables.push { type := .Tint }).push { type := .Tfloat })[s.variables.size]? =
            some { type := .Tint } := by
          rw [Array.getElem?_push]; simp
        have h2 : ((s.variables.push { type := .Tint }).push { type := .Tfloat })[s.variables.size + 1]? =
            some { type := .Tfloat } := by
          rw [Array.getElem?_push]; simp
        rw [h1, h2]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every location pair is a single location (true of the x86-64 conventions). -/
def AllOne (locations : List (rpair loc)) : Prop := ∀ pair ∈ locations, ∃ location, pair = .One location

theorem fixedPairs_spec :
    ∀ (locations : List (rpair loc)) (pre : Array Variable), AllOne locations →
      SOutcome [] (BuildAt pre) (fun results state => BuildAt pre state ∧
        results.length = locations.length ∧ ∀ r ∈ results, r < state.variables.size)
        (fixedPairs locations)
  | [], pre, _ => SOutcome.pure fun s hs => ⟨hs, rfl, by simp⟩
  | pair :: rest, pre, hone => by
      obtain ⟨location, rfl⟩ := hone pair (by simp)
      unfold fixedPairs
      rw [List.mapM_cons]
      refine SOutcome.of_forall fun s hs => ?_
      refine SOutcome.bind (SOutcome.mono (fixed_spec s.variables location)
        (fun _ h => h ▸ hs.self) (fun _ h => h) fun _ _ h => h) fun r => ?_
      refine SOutcome.of_forall fun s1 hs1 => ?_
      refine SOutcome.bind (SOutcome.mono (fixedPairs_spec rest s1.variables
        fun other hother => hone other (by simp [hother]))
        (fun _ h => h ▸ hs1.1.self) (fun _ h => h) fun _ _ h => h) fun rs => ?_
      refine SOutcome.pure fun s2 hs2 => ?_
      have e1 := hs.2; have e2 := hs1.1.2; have e3 := hs2.1.2; have h4 := hs1.2
      refine ⟨⟨hs2.1.1, e1.trans (e2.trans e3)⟩, by simp [hs2.2.1], fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · have := e3.1; omega
      · exact hs2.2.2 v hv

theorem allOne_elf64 : ∀ (types : List typ) ir fr ofs,
    AllOne (X86.Conventions1.loc_arguments_elf64 types ir fr ofs) ∧
      (X86.Conventions1.loc_arguments_elf64 types ir fr ofs).length = types.length
  | [], _, _, _ => ⟨by simp [AllOne, X86.Conventions1.loc_arguments_elf64], rfl⟩
  | type :: types, ir, fr, ofs => by
      simp only [X86.Conventions1.loc_arguments_elf64]
      cases type <;> simp only <;> split <;>
        exact ⟨fun pair hpair => by
          rcases List.mem_cons.mp hpair with rfl | hpair
          · exact ⟨_, rfl⟩
          · exact (allOne_elf64 types _ _ _).1 pair hpair,
          by simp [(allOne_elf64 types _ _ _).2]⟩

theorem allOne_win64 : ∀ (types : List typ) r ofs,
    AllOne (X86.Conventions1.loc_arguments_win64 types r ofs) ∧
      (X86.Conventions1.loc_arguments_win64 types r ofs).length = types.length
  | [], _, _ => ⟨by simp [AllOne, X86.Conventions1.loc_arguments_win64], rfl⟩
  | type :: types, r, ofs => by
      simp only [X86.Conventions1.loc_arguments_win64]
      cases type <;> simp only <;> split <;>
        exact ⟨fun pair hpair => by
          rcases List.mem_cons.mp hpair with rfl | hpair
          · exact ⟨_, rfl⟩
          · exact (allOne_win64 types _ _).1 pair hpair,
          by simp [(allOne_win64 types _ _).2]⟩

theorem loc_arguments_allOne (configuration : Config.CompilerConfig) (sign : signature) :
    AllOne (X86.Conventions1.loc_arguments configuration sign) ∧
      (X86.Conventions1.loc_arguments configuration sign).length = (proj_sig_args sign).length := by
  unfold X86.Conventions1.loc_arguments
  simp only [X86_64.Archi.ptr64, ↓reduceIte]
  split
  · exact allOne_win64 _ _ _
  · exact allOne_elf64 _ _ _ _

theorem loc_parameters_allOne (configuration : Config.CompilerConfig) (sign : signature) :
    AllOne (Conventions.loc_parameters configuration sign) ∧
      (Conventions.loc_parameters configuration sign).length = (proj_sig_args sign).length := by
  obtain ⟨h1, h2⟩ := loc_arguments_allOne configuration sign
  refine ⟨fun pair hpair => ?_, by simp [Conventions.loc_parameters, ← h2]⟩
  simp only [Conventions.loc_parameters, List.mem_map] at hpair
  obtain ⟨original, horiginal, rfl⟩ := hpair
  obtain ⟨location, rfl⟩ := h1 original horiginal
  exact ⟨_, rfl⟩

theorem RangeOK.good {ranges : RangeState} (h : RangeOK ranges) {x : Nat} (hx : x < ranges.variables.size) :
    GoodIn ranges.variables x := by
  refine ⟨hx, ?_⟩
  rw [Array.getElem?_eq_getElem hx]
  exact h.notStack _ (Array.getElem_mem_toList hx)

theorem RangeOK.root_good {ranges : RangeState} (h : RangeOK ranges) {map : IndexMap}
    (hmap : MapBound ranges.variables.size map) (key : Nat) :
    GoodIn ranges.variables (rangeRoot ranges.parents ((map[key]?).getD 0)) := by
  apply h.good
  apply rangeRoot_lt h
  cases hk : map[key]? with
  | none => have := h.machine; simp [X86.Machregs.all_mregs] at this ⊢; omega
  | some value => exact hmap key value hk

theorem machineIndex_lt (register : X86.Machregs.mreg) :
    machineIndex register < X86.Machregs.all_mregs.length := by
  cases register <;> decide

theorem RangeOK.machine_good {ranges : RangeState} (h : RangeOK ranges) (register : X86.Machregs.mreg) :
    GoodIn ranges.variables (machineIndex register) :=
  h.good (Nat.lt_of_lt_of_le (machineIndex_lt register) h.machine)

theorem constrainRegisters_spec : ∀ (values : List Nat) (constraints : List (Option X86.Machregs.mreg)),
    (constrainRegisters values constraints).length = values.length ∧
      ∀ v ∈ constrainRegisters values constraints, v ∈ values ∨ ∃ m, v = machineIndex m
  | [], _ => ⟨by simp [constrainRegisters], by simp [constrainRegisters]⟩
  | value :: rest, [] => ⟨by simp [constrainRegisters], fun v hv => Or.inl (by simpa [constrainRegisters] using hv)⟩
  | value :: rest, constraint :: tail => by
      obtain ⟨h1, h2⟩ := constrainRegisters_spec rest tail
      refine ⟨by simp [constrainRegisters, h1], fun v hv => ?_⟩
      simp only [constrainRegisters, List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases constraint with
        | none => exact Or.inl (by simp)
        | some m => exact Or.inr ⟨m, rfl⟩
      · rcases h2 v hv with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

/-- `v` is one of `values` or a machine register's variable. -/
def FromOrMachine (values : List Nat) (v : Nat) : Prop := v ∈ values ∨ ∃ m, v = machineIndex m

theorem FromOrMachine.append_left {a b : List Nat} {v : Nat} (h : FromOrMachine a v) :
    FromOrMachine (a ++ b) v := h.imp (fun h => List.mem_append_left _ h) id

theorem FromOrMachine.append_right {a b : List Nat} {v : Nat} (h : FromOrMachine b v) :
    FromOrMachine (a ++ b) v := h.imp (fun h => List.mem_append_right _ h) id

theorem constrainBuiltinArg_spec : ∀ (argument : builtin_arg Nat) (constraints : List (Option X86.Machregs.mreg)),
    (params_of_builtin_arg (constrainBuiltinArg argument constraints).1).length =
        (params_of_builtin_arg argument).length ∧
      ∀ v ∈ params_of_builtin_arg (constrainBuiltinArg argument constraints).1,
        FromOrMachine (params_of_builtin_arg argument) v
  | .BA value, [] => ⟨by simp [constrainBuiltinArg], fun v hv => Or.inl (by simpa [constrainBuiltinArg] using hv)⟩
  | .BA value, constraint :: rest => by
      refine ⟨by simp [constrainBuiltinArg, params_of_builtin_arg], fun v hv => ?_⟩
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_singleton] at hv
      subst hv
      cases constraint with
      | none => exact Or.inl (by simp [params_of_builtin_arg])
      | some m => exact Or.inr ⟨m, rfl⟩
  | .BA_splitlong high low, constraints => by
      obtain ⟨h1, h2⟩ := constrainBuiltinArg_spec high constraints
      obtain ⟨l1, l2⟩ := constrainBuiltinArg_spec low (constrainBuiltinArg high constraints).2
      refine ⟨by simp [constrainBuiltinArg, params_of_builtin_arg, h1, l1], fun v hv => ?_⟩
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_append] at hv
      rcases hv with hv | hv
      · exact (h2 v hv).append_left
      · exact (l2 v hv).append_right
  | .BA_addptr left right, constraints => by
      obtain ⟨h1, h2⟩ := constrainBuiltinArg_spec left constraints
      obtain ⟨l1, l2⟩ := constrainBuiltinArg_spec right (constrainBuiltinArg left constraints).2
      refine ⟨by simp [constrainBuiltinArg, params_of_builtin_arg, h1, l1], fun v hv => ?_⟩
      simp only [constrainBuiltinArg, params_of_builtin_arg, List.mem_append] at hv
      rcases hv with hv | hv
      · exact (h2 v hv).append_left
      · exact (l2 v hv).append_right
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack _ _, _
  | .BA_addrstack _, _ | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ =>
      ⟨by simp [constrainBuiltinArg], fun v hv => by simp [constrainBuiltinArg, params_of_builtin_arg] at hv⟩

theorem constrainBuiltinArgs_spec : ∀ (arguments : List (builtin_arg Nat))
    (constraints : List (Option X86.Machregs.mreg)),
    (params_of_builtin_args (constrainBuiltinArgs arguments constraints).1).length =
        (params_of_builtin_args arguments).length ∧
      ∀ v ∈ params_of_builtin_args (constrainBuiltinArgs arguments constraints).1,
        FromOrMachine (params_of_builtin_args arguments) v
  | [], _ => ⟨by simp [constrainBuiltinArgs], fun v hv => by simp [constrainBuiltinArgs, params_of_builtin_args] at hv⟩
  | argument :: rest, constraints => by
      obtain ⟨h1, h2⟩ := constrainBuiltinArg_spec argument constraints
      obtain ⟨r1, r2⟩ := constrainBuiltinArgs_spec rest (constrainBuiltinArg argument constraints).2
      simp only [constrainBuiltinArgs, params_of_builtin_args_cons, List.length_append, List.mem_append]
      refine ⟨by rw [h1, r1], fun v hv => ?_⟩
      rcases hv with hv | hv
      · exact (h2 v hv).append_left
      · exact (r2 v hv).append_right

theorem constrainBuiltinResult_spec : ∀ (result : builtin_res Nat) (constraints : List (Option X86.Machregs.mreg)),
    (params_of_builtin_res (constrainBuiltinResult result constraints).1).length =
        (params_of_builtin_res result).length ∧
      ∀ v ∈ params_of_builtin_res (constrainBuiltinResult result constraints).1,
        FromOrMachine (params_of_builtin_res result) v
  | .BR value, [] => ⟨by simp [constrainBuiltinResult], fun v hv => Or.inl (by simpa [constrainBuiltinResult] using hv)⟩
  | .BR value, constraint :: rest => by
      refine ⟨by simp [constrainBuiltinResult, params_of_builtin_res], fun v hv => ?_⟩
      simp only [constrainBuiltinResult, params_of_builtin_res, List.mem_singleton] at hv
      subst hv
      cases constraint with
      | none => exact Or.inl (by simp [params_of_builtin_res])
      | some m => exact Or.inr ⟨m, rfl⟩
  | .BR_splitlong high low, constraints => by
      obtain ⟨h1, h2⟩ := constrainBuiltinResult_spec high constraints
      obtain ⟨l1, l2⟩ := constrainBuiltinResult_spec low (constrainBuiltinResult high constraints).2
      refine ⟨by simp [constrainBuiltinResult, params_of_builtin_res, h1, l1], fun v hv => ?_⟩
      simp only [constrainBuiltinResult, params_of_builtin_res, List.mem_append] at hv
      rcases hv with hv | hv
      · exact (h2 v hv).append_left
      · exact (l2 v hv).append_right
  | .BR_none, _ => ⟨by simp [constrainBuiltinResult], fun v hv => by simp [constrainBuiltinResult, params_of_builtin_res] at hv⟩

theorem pure_code {pre : Array Variable} {code : List XInstruction} (h : CodeWF pre code) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (pure code) := SOutcome.pure fun _ hs => ⟨hs, h.mono hs.2⟩

theorem pure_single {pre : Array Variable} {instruction : XInstruction} (hwf : InstrWF pre.size instruction)
    (hno : isSpillCode instruction = false) (hready : Ready pre instruction) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (pure [instruction]) := pure_code (CodeWF.singleton hwf hno hready)

theorem lift_moves {pre : Array Variable} (sources destinations : List Nat)
    (hlen : sources.length = destinations.length) (hsources : ∀ v ∈ sources, v < pre.size)
    (hdestinations : ∀ v ∈ destinations, v < pre.size) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (liftM (moveList sources destinations)) :=
  SOutcome.liftT (moveList_spec _ _ pre hlen hsources hdestinations) fun _ hs _ hcode =>
    ⟨hs, hcode.mono hs.2⟩

/-- Sequencing a builder before a code builder. -/
theorem code_bind {pre : Array Variable} {α : Type} {x : BuildM α} {Q : α → BuildState → Prop}
    {f : α → BuildM (List XInstruction)}
    (hx : ∀ pre', Extends pre pre' → SOutcome [] (BuildAt pre') (fun a s => BuildAt pre' s ∧ Q a s) x)
    (hf : ∀ a s1, BuildAt pre s1 → Q a s1 → SOutcome [] (fun s => s = s1)
      (fun code state => BuildAt s1.variables state ∧ CodeWF state.variables code) (f a)) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (x >>= f) := by
  refine SOutcome.of_forall fun s hs => ?_
  refine SOutcome.bind (SOutcome.mono (hx s.variables hs.2) (fun _ h => h ▸ hs.self) (fun _ h => h)
    fun _ _ h => h) fun a => ?_
  refine SOutcome.of_forall fun s1 hs1 => ?_
  exact SOutcome.mono (hf a s1 (hs1.1.mono hs.2) hs1.2) (fun _ h => h) (fun _ h => h)
    fun _ _ h => ⟨h.1.mono (hs.2.trans hs1.1.2), h.2⟩

/-- A builder run from a fixed state. -/
theorem SOutcome.at {pre : Array Variable} {α : Type} {x : BuildM α} {Q : α → BuildState → Prop}
    {s1 : BuildState} (hs1 : BuildAt pre s1) (hx : SOutcome [] (BuildAt s1.variables) Q x) :
    SOutcome [] (fun s => s = s1) Q x :=
  SOutcome.mono hx (fun _ h => h ▸ hs1.self) (fun _ h => h) fun _ _ h => h

theorem params_of_map_builtin_arg {A B : Type} (f : A → B) :
    ∀ argument : builtin_arg A,
      params_of_builtin_arg (map_builtin_arg f argument) = (params_of_builtin_arg argument).map f
  | .BA _ | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _
  | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => rfl
  | .BA_splitlong high low => by
      simp [map_builtin_arg, params_of_builtin_arg, params_of_map_builtin_arg f high,
        params_of_map_builtin_arg f low]
  | .BA_addptr left right => by
      simp [map_builtin_arg, params_of_builtin_arg, params_of_map_builtin_arg f left,
        params_of_map_builtin_arg f right]

theorem params_of_map_builtin_args {A B : Type} (f : A → B) :
    ∀ arguments : List (builtin_arg A),
      params_of_builtin_args (arguments.map (map_builtin_arg f)) =
        (params_of_builtin_args arguments).map f
  | [] => rfl
  | argument :: rest => by
      simp [params_of_builtin_args_cons, params_of_map_builtin_arg, params_of_map_builtin_args f rest]

theorem params_of_map_builtin_res {A B : Type} (f : A → B) :
    ∀ result : builtin_res A,
      params_of_builtin_res (map_builtin_res f result) = (params_of_builtin_res result).map f
  | .BR _ | .BR_none => rfl
  | .BR_splitlong high low => by
      simp [map_builtin_res, params_of_builtin_res, params_of_map_builtin_res f high,
        params_of_map_builtin_res f low]

theorem resultLocation_eq (sign : signature) :
    ∃ register, resultLocation sign = pure (machineIndex register) := by
  unfold resultLocation
  simp only [X86.Conventions1.loc_result, X86_64.Archi.ptr64, ↓reduceIte,
    X86.Conventions1.loc_result_64]
  cases proj_sig_res sign <;> exact ⟨_, rfl⟩

/-- Appending code produced by two well-formed builders. -/
theorem code_append {pre : Array Variable} {x y : BuildM (List XInstruction)}
    (hx : ∀ pre', Extends pre pre' →
      SOutcome [] (BuildAt pre') (fun code s => BuildAt pre' s ∧ CodeWF s.variables code) x)
    (hy : ∀ pre', Extends pre pre' →
      SOutcome [] (BuildAt pre') (fun code s => BuildAt pre' s ∧ CodeWF s.variables code) y)
    (g : List XInstruction → List XInstruction → List XInstruction)
    (hg : ∀ vars a b, Extends pre vars → CodeWF vars a → CodeWF vars b → CodeWF vars (g a b)) :
    SOutcome [] (BuildAt pre) (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (do let a ← x; let b ← y; pure (g a b)) := by
  refine SOutcome.of_forall fun s hs => ?_
  refine SOutcome.bind (SOutcome.mono (hx s.variables hs.2) (fun _ h => h ▸ hs.self) (fun _ h => h)
    fun _ _ h => h) fun a => ?_
  refine SOutcome.of_forall fun s1 hs1 => ?_
  refine SOutcome.bind (SOutcome.mono (hy s1.variables (hs.2.trans hs1.1.2))
    (fun _ h => h ▸ hs1.1.self) (fun _ h => h) fun _ _ h => h) fun b => ?_
  refine SOutcome.pure fun s2 hs2 => ⟨hs2.1.mono (hs.2.trans hs1.1.2),
    hg _ _ _ (hs.2.trans (hs1.1.2.trans hs2.1.2)) (hs1.2.mono hs2.1.2) hs2.2⟩

theorem twoAddress_arguments (op : X86.Op.operation) (h : twoAddress op = true) :
    (X86.Op.type_of_operation op).1 ≠ [] := by
  cases op <;> simp_all [twoAddress, X86.Op.type_of_operation]

theorem makeBlock_spec (configuration : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (instruction : RTL.instruction)
    (hok : RangeOK ranges) (hinfo : InfoBound ranges.variables.size info)
    (huses : ∀ register ∈ RTL.instr_uses instruction, info.before.contains (regKey register) = true)
    (hdefs : ∀ register ∈ (RTL.instr_defs instruction).toList,
      info.definitions.contains (regKey register) = true)
    (hwt : RTLtyping.wt_instr configuration source types instruction)
    (pre : Array Variable) (hpre : Extends ranges.variables pre) :
    SOutcome [] (BuildAt pre)
      (fun code state => BuildAt pre state ∧ CodeWF state.variables code)
      (makeBlock configuration source.fn_sig types ranges info instruction) := by
  unfold makeBlock
  have hcheck : ((RTL.instr_uses instruction).all (fun register => info.before.contains (regKey register)) &&
      (RTL.instr_defs instruction).toList.all
        (fun register => info.definitions.contains (regKey register))) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨huses, hdefs⟩
  simp only [hcheck, ↓reduceIte]
  have huse : ∀ register, GoodIn pre
      (rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) :=
    fun register => (hok.root_good hinfo.1 _).mono hpre
  have hdefine : ∀ register, GoodIn pre
      (rangeRoot ranges.parents ((info.definitions[regKey register]?).getD 0)) :=
    fun register => (hok.root_good hinfo.2.2.2 _).mono hpre
  have hm : ∀ register, GoodIn pre (machineIndex register) := fun register => (hok.machine_good register).mono hpre
  have huses' : ∀ registers : List Registers.reg, ∀ v ∈ registers.map
      (fun register => rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)),
      GoodIn pre v := by
    intro registers v hv
    obtain ⟨register, _, rfl⟩ := List.mem_map.mp hv
    exact huse register
  have hbranch : ∀ successor, CodeWF pre [.branch successor] := fun successor =>
    CodeWF.singleton ⟨by simp [instrVars], trivial⟩ rfl (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)
  cases hwt
  case wt_Inop successor _ =>
    exact pure_code (hbranch successor)
  case wt_Iopmove r1 r successor _ _ =>
    dsimp only
    refine SOutcome.bind (lift_moves _ _ rfl (by simpa using (huse r1).1) (by simpa using (hdefine r).1))
      fun code => SOutcome.pure fun s h => ⟨h.1, h.2.append ((hbranch successor).mono h.1.2)⟩
  case wt_Iload chunk addr args dst successor _ _ _ =>
    dsimp only
    refine pure_code (CodeWF.append (CodeWF.singleton ⟨fun v hv => ?_, ?_⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)) (hbranch successor))
    rotate_left; · trivial
    simp only [instrVars, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact (hdefine dst).1
    · exact (huses' args v hv).1
  case wt_Istore chunk addr args src successor _ _ _ =>
    dsimp only
    refine pure_code (CodeWF.append (CodeWF.singleton ⟨fun v hv => ?_, ?_⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)) (hbranch successor))
    rotate_left; · trivial
    simp only [instrVars, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact (huse src).1
    · exact (huses' args v hv).1
  case wt_Icond cond args s1 s2 _ _ _ =>
    dsimp only
    exact pure_single ⟨fun v hv => (huses' args v hv).1, trivial⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)
  case wt_Ijumptable arg tbl _ _ _ =>
    dsimp only
    refine pure_single ⟨fun v hv => ?_, trivial⟩ rfl (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)
    simp only [instrVars, List.mem_singleton] at hv
    subst hv
    exact (huse arg).1
  case wt_Ireturn_some arg _ _ _ _ =>
    dsimp only
    obtain ⟨m, hm'⟩ := resultLocation_eq source.fn_sig
    rw [hm', pure_bind]
    refine SOutcome.of_forall fun s1 hs1 => SOutcome.at hs1 ?_
    refine SOutcome.bind (parallel_spec _ [machineIndex m] s1.variables rfl (by
      simpa using Nat.lt_of_lt_of_le (huse arg).1 hs1.2.1) (by
      simpa using Nat.lt_of_lt_of_le (hm m).1 hs1.2.1)) fun code => SOutcome.pure fun s h => ?_
    refine ⟨h.1.mono hs1.2, h.2.append (CodeWF.singleton ⟨?_, trivial⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h))⟩
    simpa [instrVars] using Nat.lt_of_lt_of_le (hm m).1 (hs1.2.trans h.1.2).1
  case wt_Itailcall sg ros args _ hargs _ _ =>
    have hlen : (args.map (fun register => rangeRoot ranges.parents
        ((info.before[regKey register]?).getD 0))).length =
        (X86.Conventions1.loc_arguments configuration sg).length := by
      rw [(loc_arguments_allOne configuration sg).2, ← hargs, List.length_map]
      exact (List.length_map (f := fun r => types r) (as := args)).symm
    refine code_bind (Q := fun locations s => locations.length =
        (X86.Conventions1.loc_arguments configuration sg).length ∧
        ∀ r ∈ locations, r < s.variables.size)
      (fun pre' _ => fixedPairs_spec _ pre' (loc_arguments_allOne configuration sg).1) ?_
    intro locations s1 hs1 hq
    refine SOutcome.at hs1 (SOutcome.bind (parallel_spec _ locations s1.variables (hlen.trans hq.1.symm)
      (fun v hv => Nat.lt_of_lt_of_le (huses' args v hv).1 hs1.2.1) hq.2) fun code => ?_)
    refine SOutcome.pure fun s h => ⟨h.1, h.2.append (CodeWF.singleton ⟨fun v hv => ?_, trivial⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h))⟩
    have e := h.1.2
    cases ros with
    | inl r =>
        simp only [instrVars, targetUses, List.mem_append, List.mem_singleton] at hv
        rcases hv with rfl | hv
        · exact Nat.lt_of_lt_of_le (huse r).1 (hs1.2.trans e).1
        · exact Nat.lt_of_lt_of_le (hq.2 v hv) e.1
    | inr i =>
        simp only [instrVars, targetUses, List.nil_append] at hv
        exact Nat.lt_of_lt_of_le (hq.2 v hv) e.1
  case wt_Icall sg ros args res successor _ hargs _ _ =>
    have hlen : (args.map (fun register => rangeRoot ranges.parents
        ((info.before[regKey register]?).getD 0))).length =
        (X86.Conventions1.loc_arguments configuration sg).length := by
      rw [(loc_arguments_allOne configuration sg).2, ← hargs, List.length_map]
      exact (List.length_map (f := fun r => types r) (as := args)).symm
    refine code_bind (Q := fun locations s => locations.length =
        (X86.Conventions1.loc_arguments configuration sg).length ∧
        ∀ r ∈ locations, r < s.variables.size)
      (fun pre' _ => fixedPairs_spec _ pre' (loc_arguments_allOne configuration sg).1) ?_
    intro locations s1 hs1 hq
    obtain ⟨m, hm'⟩ := resultLocation_eq sg
    rw [hm', pure_bind]
    refine SOutcome.at hs1 (code_append (fun pre' he => parallel_spec _ locations pre'
      (hlen.trans hq.1.symm) (fun v hv => Nat.lt_of_lt_of_le (huses' args v hv).1 (hs1.2.trans he).1)
      fun v hv => Nat.lt_of_lt_of_le (hq.2 v hv) he.1)
      (fun pre' he => parallel_spec [machineIndex m]
        [rangeRoot ranges.parents ((info.definitions[regKey res]?).getD 0)] pre' rfl
        (by simpa using Nat.lt_of_lt_of_le (hm m).1 (hs1.2.trans he).1)
        (by simpa using Nat.lt_of_lt_of_le (hdefine res).1 (hs1.2.trans he).1)) _ ?_)
    intro vars a b he ha hb
    refine ((ha.append (CodeWF.singleton ⟨fun v hv => ?_, ?_⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h))).append hb).append
      ((hbranch successor).mono (hs1.2.trans he))
    rotate_left; · cases ros <;> trivial
    cases ros with
    | inl r =>
        simp only [instrVars, targetUses, List.mem_append, List.mem_singleton] at hv
        rcases hv with (rfl | hv) | rfl
        · exact Nat.lt_of_lt_of_le (huse r).1 (hs1.2.trans he).1
        · exact Nat.lt_of_lt_of_le (hq.2 v hv) he.1
        · exact Nat.lt_of_lt_of_le (hm m).1 (hs1.2.trans he).1
    | inr i =>
        simp only [instrVars, targetUses, List.nil_append, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Nat.lt_of_lt_of_le (hq.2 v hv) he.1
        · exact Nat.lt_of_lt_of_le (hm m).1 (hs1.2.trans he).1
  case wt_Ireturn_none =>
    dsimp only
    exact pure_single ⟨by simp [instrVars], trivial⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)
  case wt_Ibuiltin ef args res successor _ _ _ =>
    dsimp only
    have hparams := params_of_map_builtin_args
      (fun register => rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) args
    have hres := params_of_map_builtin_res
      (fun register => rangeRoot ranges.parents ((info.definitions[regKey register]?).getD 0)) res
    obtain ⟨c1, c2⟩ := constrainBuiltinArgs_spec (args.map (map_builtin_arg
      fun register => rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)))
      (builtinConstraints ef).1
    obtain ⟨r1, r2⟩ := constrainBuiltinResult_spec (map_builtin_res
      (fun register => rangeRoot ranges.parents ((info.definitions[regKey register]?).getD 0)) res)
      (builtinConstraints ef).2
    have gargs : ∀ v ∈ params_of_builtin_args (args.map (map_builtin_arg
        fun register => rangeRoot ranges.parents ((info.before[regKey register]?).getD 0))),
        GoodIn pre v := by
      intro v hv; rw [hparams] at hv
      obtain ⟨register, _, rfl⟩ := List.mem_map.mp hv
      exact huse register
    have gres : ∀ v ∈ params_of_builtin_res (map_builtin_res
        (fun register => rangeRoot ranges.parents ((info.definitions[regKey register]?).getD 0)) res),
        GoodIn pre v := by
      intro v hv; rw [hres] at hv
      obtain ⟨register, _, rfl⟩ := List.mem_map.mp hv
      exact hdefine register
    have gcargs := fun v hv => (c2 v hv).elim (gargs v) fun ⟨m, hv⟩ => hv ▸ hm m
    have gcres := fun v hv => (r2 v hv).elim (gres v) fun ⟨m, hv⟩ => hv ▸ hm m
    refine code_append (fun pre' he => lift_moves _ _ c1.symm
      (fun v hv => Nat.lt_of_lt_of_le (gargs v hv).1 he.1)
      (fun v hv => Nat.lt_of_lt_of_le (gcargs v hv).1 he.1))
      (fun pre' he => lift_moves _ _ r1
      (fun v hv => Nat.lt_of_lt_of_le (gcres v hv).1 he.1)
      (fun v hv => Nat.lt_of_lt_of_le (gres v hv).1 he.1)) _ ?_
    intro vars a b he ha hb
    refine ((ha.append (CodeWF.singleton ⟨fun v hv => ?_, ?_⟩ rfl
      (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h))).append hb).append
      ((hbranch successor).mono he)
    rotate_left; · trivial
    simp only [instrVars, List.mem_append] at hv
    rcases hv with hv | hv
    · exact Nat.lt_of_lt_of_le (gcargs v hv).1 he.1
    · exact Nat.lt_of_lt_of_le (gcres v hv).1 he.1
  case wt_Iop op args res successor hop hargs _ _ =>
    split
    case h_3 =>
      rename_i heq
      cases heq
      have hc := constrainRegisters_spec (args.map fun register =>
        rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) (operationConstraints op).1
      have gc : ∀ v ∈ constrainRegisters (args.map fun register =>
          rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) (operationConstraints op).1,
          GoodIn pre v := fun v hv =>
        (hc.2 v hv).elim (huses' args v) fun ⟨m, hv⟩ => hv ▸ hm m
      have gcr : GoodIn pre (((operationConstraints op).2.map machineIndex).getD
          (rangeRoot ranges.parents ((info.definitions[regKey res]?).getD 0))) := by
        cases (operationConstraints op).2 with
        | none => exact hdefine res
        | some m => exact hm m
      have hlen : (constrainRegisters (args.map fun register =>
          rangeRoot ranges.parents ((info.before[regKey register]?).getD 0))
          (operationConstraints op).1).length = args.length := by
        rw [hc.1, List.length_map]
      have hne : twoAddress op = true → args.length ≠ 0 := by
        intro htwo hzero
        apply twoAddress_arguments op htwo
        rw [← hargs, List.eq_nil_of_length_eq_zero hzero]; rfl
      have K : ∀ (p : List Nat × Nat) (s1 : BuildState), BuildAt pre s1 →
          p.1.length = args.length → (∀ v ∈ p.1, GoodIn s1.variables v) → GoodIn s1.variables p.2 →
          (∀ vars, LTLReady.InsShapeIn vars (.op op p.1 p.2)) →
          SOutcome [] (fun s => s = s1)
            (fun code state => BuildAt s1.variables state ∧ CodeWF state.variables code)
            (do
              let a ← (liftM (moveList (args.map fun register =>
                rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) p.1) : BuildM _)
              let b ← (liftM (moveList [p.2]
                [rangeRoot ranges.parents ((info.definitions[regKey res]?).getD 0)]) : BuildM _)
              pure (a ++ [XInstruction.op op p.1 p.2] ++ b ++ [XInstruction.branch successor])) := by
        intro p s1 hs1 q1 q2 q3 q4
        refine SOutcome.at hs1 (code_append (fun pre' he => lift_moves _ _ (by simp [q1])
          (fun v hv => Nat.lt_of_lt_of_le (huses' args v hv).1 (hs1.2.trans he).1)
          (fun v hv => Nat.lt_of_lt_of_le (q2 v hv).1 he.1))
          (fun pre' he => lift_moves [p.2]
            [rangeRoot ranges.parents ((info.definitions[regKey res]?).getD 0)] rfl
          (by simpa using Nat.lt_of_lt_of_le q3.1 he.1)
          (by simpa using Nat.lt_of_lt_of_le (hdefine res).1 (hs1.2.trans he).1)) _ ?_)
        intro vars a b he ha hb
        refine ((ha.append (CodeWF.singleton (instruction := .op op p.1 p.2)
          ⟨fun v hv => ?_, fun htwo hnil => ?_⟩ rfl
          ⟨by simp [Provenance.registerTemps], fun op' args' r' heq _ => ?_, q4 _⟩)).append hb).append
          ((hbranch successor).mono (hs1.2.trans he))
        · simp only [instrVars, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Nat.lt_of_lt_of_le q3.1 he.1
          · exact Nat.lt_of_lt_of_le (q2 v hv).1 he.1
        · rw [hnil] at q1; exact hne htwo q1.symm
        · cases heq; exact q3.mono he
      refine SOutcome.ite (fun hcond => ?_) (fun _ => ?_)
      · refine code_bind (Q := fun t s => GoodIn s.variables t) (fun pre' _ => fresh_spec pre' _) ?_
        intro t s1 hs1 ht
        rw [pure_bind]
        refine K _ s1 hs1 ?_ ?_ ht (fun _ _ => Or.inl rfl)
        · simp only [Bool.and_eq_true] at hcond
          have hne' : (constrainRegisters (args.map fun register =>
              rangeRoot ranges.parents ((info.before[regKey register]?).getD 0))
              (operationConstraints op).1) ≠ [] := by
            intro hnil; rw [hnil] at hcond; simp at hcond
          rw [← hlen]; simp only [List.length_cons, List.length_tail]
          have := List.length_pos_iff.mpr hne'; omega
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ht
          · exact (gc v (List.mem_of_mem_tail hv)).mono hs1.2
      · rename_i hcond
        rw [pure_bind]
        refine SOutcome.of_forall fun s1 hs1 => SOutcome.mono (K _ s1 hs1 hlen
          (fun v hv => (gc v hv).mono hs1.2) (gcr.mono hs1.2) ?_) (fun _ h => h) (fun _ h => h)
          fun _ _ h => ⟨h.1.mono hs1.2, h.2⟩
        intro vars
        generalize constrainRegisters (args.map fun register =>
          rangeRoot ranges.parents ((info.before[regKey register]?).getD 0)) (operationConstraints op).1
          = cargs at hcond ⊢
        cases cargs with
        | nil => trivial
        | cons a rest =>
            intro htwo
            by_cases ha : a = (((operationConstraints op).2.map machineIndex).getD
              (rangeRoot ranges.parents ((info.definitions[regKey res]?).getD 0)))
            · exact Or.inl ha
            · right; intro hmem; apply hcond
              simp [htwo, ha, hmem]
    all_goals rename_i heq
    all_goals first
      | (cases heq; done)
      | (cases heq; exact absurd rfl hop)

/-! ## `buildXTL` -/

theorem splitLiveRanges_eq (source : RTL.function) (types : RTLtyping.regenv) (hclosed : CfgClosed source) :
    ∃ entry, splitLiveRanges source types =
      .ok ((splitRanges source types (PTree.elements source.fn_code).toArray
          (compactIndices (PTree.elements source.fn_code).toArray) entry).1,
        (splitRanges source types (PTree.elements source.fn_code).toArray
          (compactIndices (PTree.elements source.fn_code).toArray) entry).2,
        (PTree.elements source.fn_code).toArray) := by
  unfold splitLiveRanges
  have hresolved := successorsResolved_of_closed source hclosed
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp (entry_resolved source hclosed)
  simp only [hresolved, hentry]
  exact ⟨entry, rfl⟩

/-- The block-building loop of `buildXTL` after `index` iterations. -/
def LoopInv (ranges : RangeState) (index : Nat) (blocks : Array XBlock) (state : BuildState) : Prop :=
  BuildAt ranges.variables state ∧ blocks.size = index ∧ ∀ k (hk : k < blocks.size),
    blocks[k].successors = (entryOf ranges k).successors ∧
    blocks[k].predecessors = (entryOf ranges k).predecessors ∧
    CodeWF state.variables blocks[k].instructions

theorem fixedMachineLocations_bound :
    ∀ pair ∈ fixedMachineLocations.toList, pair.2 < X86.Machregs.all_mregs.length := by
  intro pair hpair
  simp only [fixedMachineLocations, List.toList_toArray, List.mem_map] at hpair
  obtain ⟨⟨register, index⟩, hmem, rfl⟩ := hpair
  have := (List.mem_zipIdx hmem).2.1; simpa using this

theorem instruction_wt (configuration : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (hwt : RTLtyping.wt_function configuration source types)
    (index : Nat) (hindex : index < (PTree.elements source.fn_code).toArray.size) :
    RTLtyping.wt_instr configuration source types (PTree.elements source.fn_code).toArray[index].2 := by
  have hmem := Array.getElem_mem_toList hindex
  revert hmem; generalize (PTree.elements source.fn_code).toArray[index] = pair; intro hmem
  rw [List.toList_toArray] at hmem
  exact hwt.wt_instrs _ _ (PTree.elements_complete_proof source.fn_code pair.1 pair.2 hmem)

open Provenance LivenessSound in
/-- `buildXTL` succeeds on every well-typed function and produces well-formed, spill-free,
spill-ready XTL whose predecessor lists mirror its successor lists. -/
theorem buildXTL_spec (configuration : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (hwt : RTLtyping.wt_function configuration source types) :
    Outcome [] (fun function => XWellFormed function ∧ NoSpillCode function ∧ PredWF function ∧
        SpillReady function ∧ LTLReady.EmitShape function)
      (buildXTL configuration source types) := by
  have hclosed := cfgClosed_of_wt configuration source types hwt
  obtain ⟨entryIndex, hsplit⟩ := splitLiveRanges_eq source types hclosed
  have hfacts := splitRanges_spec source types (PTree.elements source.fn_code).toArray
    (compactIndices (PTree.elements source.fn_code).toArray) entryIndex
  unfold buildXTL
  rw [hsplit]
  have hwtI := instruction_wt configuration source types hwt
  have hsuccI := fun ranges => successor_lt source hclosed _ rfl ranges
  have hentryI := entry_findIdx_isSome source hclosed
  generalize hI : (PTree.elements source.fn_code).toArray = instructions at hfacts hwtI hsuccI hentryI
  generalize hR : (splitRanges source types instructions (compactIndices instructions) entryIndex) = split
    at hfacts
  obtain ⟨ranges, parameters⟩ := split
  simp only at hfacts
  refine Outcome.bind (P := fun r => r = (ranges, parameters, instructions)) rfl fun r hr => ?_
  subst hr
  dsimp only
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range']
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp hentryI
  have hentry_lt : entry < instructions.size := by
    obtain ⟨h, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hentry
    simpa using h
  have hsize : [:instructions.size].size = instructions.size := by
    simp [Std.Legacy.Range.size]
  have hs0 : BuildAt ranges.variables
      { variables := ranges.variables, fixedLocations := some fixedMachineLocations } :=
    ⟨⟨fun locations h pair hpair => by
      cases h; exact Nat.lt_of_lt_of_le (fixedMachineLocations_bound pair hpair) hfacts.ok.machine,
      hfacts.ok.machine⟩, Extends.refl _⟩
  -- The final shape of the block array.
  let FinalOK (blocks : Array XBlock) (state : BuildState) : Prop :=
    blocks.size = instructions.size + 1 ∧
    (∀ k (hk : k < instructions.size), ∃ hk' : k < blocks.size,
      blocks[k].successors = (entryOf ranges k).successors ∧
      (∀ p ∈ (entryOf ranges k).predecessors, p ∈ blocks[k].predecessors) ∧
      (∀ p ∈ blocks[k].predecessors, p ∈ (entryOf ranges k).predecessors ∨ p = instructions.size)) ∧
    (∃ hn : instructions.size < blocks.size, blocks[instructions.size].successors = [entry] ∧
      blocks[instructions.size].predecessors = []) ∧
    (∃ he : entry < blocks.size, instructions.size ∈ blocks[entry].predecessors) ∧
    ∀ block ∈ blocks.toList, CodeWF state.variables block.instructions
  have haction : SOutcome [] (fun s => s = BuildState.mk ranges.variables (some fixedMachineLocations))
      (fun blocks state => FinalOK blocks state) (do
            let __s ←
              forIn' (List.range' 0 [:instructions.size].size) #[] fun a h __s => do
                  let code ←
                    makeBlock configuration source.fn_sig types ranges (ranges.entries[a]?.getD { })
                      (instructions[a]'(by
                        simp only [List.mem_range'] at h; simp [Std.Legacy.Range.size] at h; omega)).snd
                  pure
                      (ForInStep.yield
                        (__s.push
                          { source := (instructions[a]'(by
                              simp only [List.mem_range'] at h; simp [Std.Legacy.Range.size] at h; omega)).fst,
                            instructions := code,
                            successors := (ranges.entries[a]?.getD { }).successors,
                            predecessors := (ranges.entries[a]?.getD { }).predecessors }))
            match List.findIdx? (fun pair => regKey pair.fst == regKey source.fn_entrypoint) instructions.toList with
              | some entry => do
                let locations ← fixedPairs (Conventions.loc_parameters configuration source.fn_sig)
                let code ←
                  parallel locations
                      (List.map (fun register => rangeRoot ranges.parents (parameters[regKey register]?.getD 0))
                        source.fn_params)
                pure
                    ((__s.modify entry fun first =>
                          { source := first.source, instructions := first.instructions, successors := first.successors,
                            predecessors := __s.size :: first.predecessors }).push
                      {
                        source :=
                          Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
                            (1 + Array.foldl (fun highest pair => max highest (regKey pair.fst)) 0 instructions),
                        instructions := code ++ [XInstruction.branch source.fn_entrypoint], successors := [entry] })
              | _ => throw "missing RTL entry point" : BuildM (Array XBlock)) := by
    refine SOutcome.bind (R := fun blocks s => LoopInv ranges instructions.size blocks s) ?_ fun blocks => ?_
    · refine SOutcome.mono (SOutcome.forIn'_range' (LoopInv ranges) [:instructions.size].size 0 #[] _ ?_)
        (fun s h => h ▸ ⟨hs0, rfl, by simp⟩) (fun _ h => h) (fun _ _ h => by
          rw [Nat.zero_add, hsize] at h; exact h)
      intro i hi b
      have hi' : i < instructions.size := by
        simp only [List.mem_range'] at hi; simp [Std.Legacy.Range.size] at hi; omega
      refine SOutcome.of_forall fun s hs => ?_
      have hfact := hfacts.facts i hi'
      refine SOutcome.bind (SOutcome.mono (makeBlock_spec configuration source types ranges (entryOf ranges i)
        instructions[i].2 hfacts.ok (hfacts.ok.entryOf i)
        (fun r hr => hfacts.uses i _ (hfact.1 r hr)) (fun r hr => hfact.2.1 r hr) (hwtI i hi')
        s.variables hs.1.2) (fun _ h => h ▸ hs.1.self) (fun _ h => h) fun _ _ h => h) fun code => ?_
      refine SOutcome.pure fun s' h => ⟨_, rfl, h.1.mono hs.1.2, by simp [hs.2.1], fun k hk => ?_⟩
      rw [Array.getElem_push]
      split
      · rename_i hk'
        obtain ⟨h1, h2, h3⟩ := hs.2.2 k hk'
        exact ⟨h1, h2, h3.mono h.1.2⟩
      · rename_i hk'
        have := hs.2.1
        have : k = i := by simp at hk; omega
        subst this
        exact ⟨rfl, rfl, h.2⟩
    · rw [hentry]
      dsimp only
      refine SOutcome.of_forall fun s1 hs1 => ?_
      obtain ⟨hb1, hb2, hb3⟩ := hs1
      have hparams := loc_parameters_allOne configuration source.fn_sig
      refine SOutcome.bind (SOutcome.mono (fixedPairs_spec _ s1.variables hparams.1)
        (fun _ h => h ▸ hb1.self) (fun _ h => h) fun _ _ h => h) fun locations => ?_
      refine SOutcome.of_forall fun s2 hs2 => ?_
      obtain ⟨hc1, hc2, hc3⟩ := hs2
      have hlen : locations.length = (source.fn_params.map fun register =>
          rangeRoot ranges.parents ((parameters[regKey register]?).getD 0)).length := by
        rw [hc2, hparams.2, ← hwt.wt_params, List.length_map]
        exact List.length_map (f := fun r => types r) (as := source.fn_params)
      refine SOutcome.bind (SOutcome.mono (parallel_spec locations _ s2.variables hlen hc3 fun v hv => ?_)
        (fun _ h => h ▸ hc1.self) (fun _ h => h) fun _ _ h => h) fun code => ?_
      · obtain ⟨register, _, rfl⟩ := List.mem_map.mp hv
        exact Nat.lt_of_lt_of_le (hfacts.ok.root_good hfacts.params_bound _).1 (hb1.2.trans hc1.2).1
      refine SOutcome.pure fun s3 h => ?_
      obtain ⟨hd1, hd2⟩ := h
      have e13 : Extends s1.variables s3.variables := hc1.2.trans hd1.2
      have hbranch : CodeWF s3.variables [.branch source.fn_entrypoint] :=
        CodeWF.singleton ⟨by simp [instrVars], trivial⟩ rfl
          (Ready.plain rfl fun _ _ _ h => XInstruction.noConfusion h)
      refine ⟨by simp [hb2], fun k hk => ⟨by simp [hb2]; omega, ?_⟩, ⟨by simp [hb2], ?_⟩,
        ⟨by simp [hb2]; omega, ?_⟩, fun block hblock => ?_⟩
      · have hkb : k < blocks.size := by omega
        obtain ⟨g1, g2, _⟩ := hb3 k hkb
        rw [Array.getElem_push_lt (by simpa using hkb), Array.getElem_modify]
        split
        · simp only
          refine ⟨g1, fun p hp => List.mem_cons_of_mem _ (g2 ▸ hp), fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr hb2
          · exact Or.inl (g2 ▸ hp)
        · exact ⟨g1, fun p hp => g2 ▸ hp, fun p hp => Or.inl (g2 ▸ hp)⟩
      · rw [Array.getElem_push]
        simp [hb2]
      · rw [Array.getElem_push_lt (by simpa [hb2] using hentry_lt), Array.getElem_modify]
        simp [hb2]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblock
        simp only [Array.length_toList] at hk
        simp only [Array.getElem_toList]
        rw [Array.getElem_push]
        split
        · rename_i hk'
          rw [Array.getElem_modify]
          have hkb : k < blocks.size := by simpa using hk'
          have := (hb3 k hkb).2.2
          split <;> exact this.mono e13
        · exact hd2.append hbranch
  refine Outcome.bind (haction _ rfl) fun result hresult => ?_
  obtain ⟨blocks, st⟩ := result
  simp only [FinalOK] at hresult
  obtain ⟨hsz, hold, ⟨hn, hns, hnp⟩, ⟨he, hep⟩, hcode⟩ := hresult
  have hsz' : blocks.size = instructions.size + 1 := hsz
  have hpreds : ∀ k (hk : k < blocks.size), ∀ p ∈ blocks[k].predecessors, p < blocks.size := by
    intro k hk p hp
    by_cases hkn : k < instructions.size
    · obtain ⟨_, _, _, h3⟩ := hold k hkn
      rcases h3 p hp with h | h
      · have := hfacts.pred_lt k p h; rw [hsz']; exact Nat.lt_succ_of_lt this
      · omega
    · have : k = instructions.size := by omega
      subst this; rw [hnp] at hp; simp at hp
  refine ⟨⟨by show blocks.size - 1 < blocks.size; omega, fun block hblock => ?_⟩,
    fun block hblock i hi => (hcode block hblock i hi).2.1, ?_, ?_,
    fun block hblock i hi => (hcode block hblock i hi).2.2.2.2⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblock
    simp only [Array.length_toList] at hk
    simp only [Array.getElem_toList]
    exact ⟨hpreds k hk, fun i hi => (hcode _ hblock i hi).1⟩
  · intro j b hb successor hsuccessor bs hbs
    show j ∈ bs.predecessors
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨hs, rfl⟩ := Array.getElem?_eq_some_iff.mp hbs
    have hj' : j < blocks.size := hj
    by_cases hjn : j < instructions.size
    · obtain ⟨_, h1, _, _⟩ := hold j hjn
      rw [h1] at hsuccessor
      have hslt := hsuccI ranges j hjn (hfacts.facts j hjn) successor hsuccessor
      obtain ⟨_, _, h2, _⟩ := hold successor hslt
      exact h2 j (hfacts.pred_of_succ j hjn successor hsuccessor hslt)
    · have : j = instructions.size := by omega
      subst this
      rw [hns, List.mem_singleton] at hsuccessor
      subst hsuccessor
      exact hep
  · intro block hblock i hi
    obtain ⟨_, _, hready⟩ := hcode block hblock i hi
    exact ⟨fun x hx => hready.1 x hx, fun op args r h ht => hready.2.1 op args r h ht⟩

end CompCert4Lean.Allocator.Complete
