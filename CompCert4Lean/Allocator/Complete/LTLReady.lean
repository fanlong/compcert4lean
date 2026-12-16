import CompCert4Lean.Allocator.Complete.ErrorsOnly
import CompCert4Lean.Allocator.Complete.SpillShape
import CompCert4Lean.Allocator.Complete.ClassRespect
import CompCert4Lean.Allocator.Complete.EmitEdges
import CompCert4Lean.Allocator.Complete.XTLFixed

/-!
# The LTL emitter's semantic checks cannot fire

`emitLTL` checks four facts about the colouring: no stack-to-stack move remains, the
parallel-move temporaries have the right register class and alias no operand, and a
two-address result overlaps no remaining operand. This file proves they all hold when

* `neededSpills` returned no spill candidates (`InsReady`: moves have a register side,
  reload/spill and parallel-move temporaries are registers, and so is every operand in
  `requiresRegister`);
* the colouring is proper for the interference graph (`Proper`, the statement of
  `findColoring_proper`) and keeps unfixed variables in their register class;
* the graph has the parallel-move and two-address edges (`EmitEdges`);
* the function has fresh, unfixed parallel-move temporaries and two-address results that are
  either the first operand or absent from the rest (`EmitShape`; proved for `buildXTL`,
  dead-code elimination and every spill round).

The first is proved here, class respect in `ClassRespect.lean` and the edges in
`EmitEdges.lean`; properness follows from `findColoring_proper` given slot separation, a
premise (`ColoringFacts`). Under it `emitLTL` cannot fail (`emitLTL_ready`); with
`Provenance.round_spills` neither can `neededSpills`, so `allocate_errors_ready` leaves only the
colouring messages.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend Backend.Locations Backend.LTL X86.Machregs

namespace LTLReady

open InterferenceSound ColoringSound ColoringProper

def IsReg (location : loc) : Prop := ∃ register, location = .R register

/-- What an empty `neededSpills` result guarantees about one instruction. -/
def InsReady (c : Coloring) : XInstruction → Prop
  | .move source destination =>
      IsReg (locOf c source) ∨ IsReg (locOf c destination) ∨
        locEqual (locOf c source) (locOf c destination) = true
  | .reload _ destination => IsReg (locOf c destination)
  | .spill source _ => IsReg (locOf c source)
  | .parmove _ _ integerTemp floatTemp => IsReg (locOf c integerTemp) ∧ IsReg (locOf c floatTemp)
  | instruction => ∀ x ∈ requiresRegister instruction, IsReg (locOf c x)

theorem regEqual_iff {left right : mreg} : regEqual left right = true ↔ left = right := by
  unfold regEqual; cases mreg_eq left right <;> simp_all

theorem locOf_of_lt {c : Coloring} {x : Nat} (h : x < c.locations.size) :
    c.locations[x]? = some (locOf c x) := by
  simp [locOf, Array.getElem?_eq_getElem h]

theorem allocatedLocation_eq {c : Coloring} {x : Nat} (h : x < c.locations.size) :
    allocatedLocation c x = .ok (locOf c x) := by
  simp [allocatedLocation, locOf_of_lt h]

/-- `allocatedRegister` may fail only if its message is allowed or the operand is in a register. -/
def RegOK (allowed : List String) (c : Coloring) (x : Nat) : Prop :=
  registerMessage ∈ allowed ∨ IsReg (locOf c x)

theorem allocatedRegister_spec {allowed : List String} (c : Coloring) (x : Nat)
    (h : x < c.locations.size) (hallowed : RegOK allowed c x) :
    Outcome allowed (fun register => locOf c x = .R register) (allocatedRegister c x) := by
  unfold allocatedRegister
  rw [allocatedLocation_eq h]
  show Outcome _ _ (match locOf c x with | .R register => _ | .S .. => _)
  split
  · rename_i register heq; exact heq
  · rename_i heq
    rcases hallowed with hallowed | ⟨m, hm⟩
    · exact Outcome.throw hallowed
    · rw [hm] at heq; cases heq

theorem allocatedBuiltinResult_ready {allowed : List String} (c : Coloring) :
    ∀ (result : builtin_res Nat), (∀ index ∈ params_of_builtin_res result,
      index < c.locations.size ∧ RegOK allowed c index) →
      Outcome allowed (fun _ => True) (allocatedBuiltinResult c result)
  | .BR index, h => by
      unfold allocatedBuiltinResult
      have hi := h index (by simp [params_of_builtin_res])
      exact Outcome.bind (allocatedRegister_spec c index hi.1 hi.2) fun _ _ => trivial
  | .BR_none, _ => by unfold allocatedBuiltinResult; trivial
  | .BR_splitlong high low, h => by
      unfold allocatedBuiltinResult
      refine Outcome.bind (allocatedBuiltinResult_ready c high fun i hi =>
        h i (by simp [params_of_builtin_res, hi])) fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinResult_ready c low fun i hi =>
        h i (by simp [params_of_builtin_res, hi])) fun _ _ => trivial

theorem allocatedTarget_ready {allowed : List String} (c : Coloring) (target : Sum Nat ident)
    (h : ∀ index ∈ targetUses target, index < c.locations.size ∧ RegOK allowed c index) :
    Outcome allowed (fun _ => True) (allocatedTarget c target) := by
  cases target with
  | inl index =>
      unfold allocatedTarget
      have hi := h index (by simp [targetUses])
      exact Outcome.bind (allocatedRegister_spec c index hi.1 hi.2) fun _ _ => trivial
  | inr _ => unfold allocatedTarget; trivial

theorem builtinResult_requiresRegister (external : external_function) (arguments : List (builtin_arg Nat))
    (result : builtin_res Nat) {x : Nat} (hx : x ∈ params_of_builtin_res result) :
    x ∈ requiresRegister (.builtin external arguments result) := by
  cases external <;> simp [requiresRegister, hx]

theorem emitMove_ok_left (register : mreg) (destination : loc) :
    ∃ code, emitMove (.R register) destination = .ok code := by
  unfold emitMove; split
  · exact ⟨_, rfl⟩
  · cases destination <;> exact ⟨_, rfl⟩

theorem emitMove_ok_right (source : loc) (register : mreg) :
    ∃ code, emitMove source (.R register) = .ok code := by
  unfold emitMove; split
  · exact ⟨_, rfl⟩
  · cases source <;> exact ⟨_, rfl⟩

theorem emitParallelCopy_ok (source destination : loc) (integerTemp floatTemp : mreg) :
    ∃ code, emitParallelCopy source destination integerTemp floatTemp = .ok code := by
  unfold emitParallelCopy
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i hnot
      cases source with
      | R register => exact emitMove_ok_left _ _
      | S =>
          cases destination with
          | R register => exact emitMove_ok_right _ _
          | S => exact (hnot _ _ _ _ _ _ rfl rfl).elim

theorem allocatedRegister_eq {c : Coloring} {x : Nat} {register : mreg} (h : x < c.locations.size)
    (hreg : locOf c x = .R register) : allocatedRegister c x = .ok register := by
  unfold allocatedRegister
  rw [allocatedLocation_eq h]
  show (match locOf c x with | .R register => _ | .S .. => _) = _
  rw [hreg]; rfl

theorem mapM_allocatedLocation_eq (c : Coloring) :
    ∀ (xs : List Nat), (∀ x ∈ xs, x < c.locations.size) →
      xs.mapM (allocatedLocation c) = .ok (xs.map (locOf c))
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.mapM_cons, allocatedLocation_eq (h x (by simp)),
        mapM_allocatedLocation_eq c xs fun y hy => h y (by simp [hy])]
      rfl

theorem locDisjoint_R_comm (register : mreg) (location : loc) :
    locDisjoint location (.R register) = locDisjoint (.R register) location := by
  have : Loc.diff location (.R register) ↔ Loc.diff (.R register) location := by
    cases location <;> simp only [Loc.diff]
    · exact ⟨Ne.symm, Ne.symm⟩
  cases h1 : locDisjoint location (.R register) <;> cases h2 : locDisjoint (.R register) location
  · rfl
  · exact absurd ((locDisjoint_iff _ _).1 h2 |> this.2 |> (locDisjoint_iff _ _).2) (by simp [h1])
  · exact absurd ((locDisjoint_iff _ _).1 h1 |> this.1 |> (locDisjoint_iff _ _).2) (by simp [h2])
  · rfl

theorem emitMove_outcome_left {allowed : List String} (register : mreg) (destination : loc) :
    Outcome allowed (fun _ => True) (emitMove (.R register) destination) := by
  obtain ⟨_, h⟩ := emitMove_ok_left register destination; rw [h]; trivial

theorem emitMove_outcome_right {allowed : List String} (source : loc) (register : mreg) :
    Outcome allowed (fun _ => True) (emitMove source (.R register)) := by
  obtain ⟨_, h⟩ := emitMove_ok_right source register; rw [h]; trivial

/-- The parallel-move resolution succeeds once the temporaries are of the right class and
disjoint from every operand. -/
theorem resolveParallelMoves_ready {allowed : List String} (sources destinations : List loc)
    (integerTemp floatTemp : mreg) (nextSlot : Nat) (hlength : sources.length = destinations.length)
    (hinteger : machineClass integerTemp = 0) (hfloat : machineClass floatTemp = 1)
    (hdisjoint : ∀ location ∈ sources ++ destinations,
      locDisjoint location (.R integerTemp) = true ∧ locDisjoint location (.R floatTemp) = true) :
    Outcome allowed (fun _ => True)
      (resolveParallelMoves sources destinations integerTemp floatTemp nextSlot) := by
  unfold resolveParallelMoves
  simp only [hlength, beq_self_eq_true, ↓reduceIte, hinteger, hfloat, Bool.and_self]
  have hall : ((sources ++ destinations).all fun location =>
      locDisjoint location (.R integerTemp) && locDisjoint location (.R floatTemp)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true]; exact hdisjoint
  rw [dite_eq_left hall]
  exact parallelMoves_outcome_of integerTemp floatTemp (fun _ _ => emitMove_outcome_left _ _)
    (fun _ _ => emitMove_outcome_right _ _)
    (fun _ _ => by obtain ⟨_, h⟩ := emitParallelCopy_ok _ _ integerTemp floatTemp; rw [h]; trivial)
    _ _ _ _

theorem mapM_register_pointwise {allowed : List String} (c : Coloring) (xs : List Nat)
    (h : ∀ x ∈ xs, x < c.locations.size) (hallowed : ∀ x ∈ xs, RegOK allowed c x) :
    Outcome allowed (fun registers => Pointwise (fun x register => locOf c x = .R register) xs registers)
      (xs.mapM (allocatedRegister c)) :=
  Outcome.mapM _ xs fun x hx => allocatedRegister_spec c x (h x hx) (hallowed x hx)

theorem pointwise_mem {xs : List Nat} {registers : List mreg} {P : Nat → mreg → Prop}
    (h : Pointwise P xs registers) {register : mreg} (hr : register ∈ registers) :
    ∃ x ∈ xs, P x register := h.mem register hr

/-- The emitter's semantic checks hold for one instruction. -/
theorem emitInstruction_ready (G : Interference) (f : XFunction) (c : Coloring)
    (source : XInstruction) (nextSlot : Nat) (hwf : InstrWF c.locations.size source)
    (hsize : c.locations.size = f.variables.size) (hproper : Proper G c)
    (hclass : ClassRespecting f c) (hready : InsReady c source) (hedges : InsEdges G source)
    (hshape : InsShapeIn f.variables source) :
    Outcome [] (fun _ => True) (emitInstruction c source nextSlot) := by
  obtain ⟨hbound, hshape'⟩ := hwf
  cases source with
  | parmove sources destinations integerTemp floatTemp =>
      obtain ⟨⟨mi, hmi⟩, ⟨mf, hmf⟩⟩ := hready
      obtain ⟨-, -, hni, hnf, hfi, hti, hff, htf⟩ := hshape
      have hbi : integerTemp < c.locations.size := hbound _ (by simp [instrVars])
      have hbf : floatTemp < c.locations.size := hbound _ (by simp [instrVars])
      simp only [emitInstruction]
      rw [mapM_allocatedLocation_eq c sources fun x hx => hbound x (by simp [instrVars, hx]),
        mapM_allocatedLocation_eq c destinations fun x hx => hbound x (by simp [instrVars, hx]),
        allocatedRegister_eq hbi hmi, allocatedRegister_eq hbf hmf]
      refine resolveParallelMoves_ready _ _ _ _ _ (by simp only [InstrShape] at hshape'; simp [hshape'])
        (by rw [hclass _ _ (hsize ▸ hbi) hfi hmi]; exact hti)
        (by rw [hclass _ _ (hsize ▸ hbf) hff hmf]; exact htf) ?_
      intro location hlocation
      rw [← List.map_append] at hlocation
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hlocation
      simp only [List.mem_append, not_or] at hni hnf
      have hxb : x < c.locations.size := hbound x (List.mem_append_left _ hx)
      obtain ⟨ei, ef⟩ := hedges x hx
      have hx' := List.mem_append.1 hx
      constructor
      · have := hproper _ _ ei (fun h => by subst h; rcases hx' with h | h; exact hni.1 h; exact hni.2 h) hbi hxb
        rw [hmi] at this; rw [locDisjoint_R_comm]; exact this
      · have := hproper _ _ ef (fun h => by subst h; rcases hx' with h | h; exact hnf.1 h; exact hnf.2 h) hbf hxb
        rw [hmf] at this; rw [locDisjoint_R_comm]; exact this
  | move s d =>
      have hs : s < c.locations.size := hbound _ (by simp [instrVars])
      have hd : d < c.locations.size := hbound _ (by simp [instrVars])
      simp only [emitInstruction]
      rw [allocatedLocation_eq hs, allocatedLocation_eq hd]
      change Outcome _ _ (emitMove (locOf c s) (locOf c d) >>= fun code => pure (code, nextSlot))
      refine Outcome.bind (P := fun _ => True) ?_ fun _ _ => trivial
      rcases hready with ⟨m, hm⟩ | ⟨m, hm⟩ | heq
      · rw [hm]; exact emitMove_outcome_left _ _
      · rw [hm]; exact emitMove_outcome_right _ _
      · unfold emitMove; simp only [heq, ↓reduceIte]; trivial
  | reload s d =>
      have hs : s < c.locations.size := hbound _ (by simp [instrVars])
      have hd : d < c.locations.size := hbound _ (by simp [instrVars])
      simp only [emitInstruction]
      rw [allocatedLocation_eq hs, allocatedLocation_eq hd]
      change Outcome _ _ (emitMove (locOf c s) (locOf c d) >>= fun code => pure (code, nextSlot))
      refine Outcome.bind (P := fun _ => True) ?_ fun _ _ => trivial
      obtain ⟨m, hm⟩ := hready; rw [hm]; exact emitMove_outcome_right _ _
  | spill s d =>
      have hs : s < c.locations.size := hbound _ (by simp [instrVars])
      have hd : d < c.locations.size := hbound _ (by simp [instrVars])
      simp only [emitInstruction]
      rw [allocatedLocation_eq hs, allocatedLocation_eq hd]
      change Outcome _ _ (emitMove (locOf c s) (locOf c d) >>= fun code => pure (code, nextSlot))
      refine Outcome.bind (P := fun _ => True) ?_ fun _ _ => trivial
      obtain ⟨m, hm⟩ := hready; rw [hm]; exact emitMove_outcome_left _ _
  | op operation arguments destination =>
      have hd : destination < c.locations.size := hbound _ (by simp [instrVars])
      simp only [emitInstruction]
      refine Outcome.bind (mapM_register_pointwise c arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) fun i hi =>
          Or.inr (hready i (by simp [requiresRegister, hi]))) fun registers hregisters => ?_
      refine Outcome.bind (allocatedRegister_spec c destination hd
        (Or.inr (hready _ (by simp [requiresRegister])))) fun dreg hdreg => ?_
      split
      · rename_i htwo
        split
        · rename_i first rest
          cases hregisters with
          | cons hfirst hrest =>
            rename_i x xs
            split
            · exact Outcome.bind (emitMove_outcome_left _ _) fun _ _ => trivial
            · rename_i hcheck
              exfalso; apply hcheck
              have hx : x < c.locations.size := hbound _ (by simp [instrVars])
              rcases hshape htwo with heq | hnot
              · subst heq
                rw [hfirst] at hdreg; cases hdreg
                simp [regEqual_iff]
              · by_cases hfd : first = dreg
                · simp [regEqual_iff, hfd]
                · simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, regEqual_iff]
                  refine Or.inr fun register hr hdr => ?_
                  subst hdr
                  obtain ⟨y, hy, hyr⟩ := hrest.mem _ hr
                  have hyb : y < c.locations.size := hbound _ (by simp [instrVars, hy])
                  by_cases hyx : y = x
                  · subst hyx; rw [hfirst] at hyr; cases hyr; exact hfd rfl
                  · have hyd : y ≠ destination := fun h => hnot (h ▸ hy)
                    have := hproper _ _ (hedges htwo y hy hyx hyd) (Ne.symm hyd) hd hyb
                    rw [hdreg, hyr] at this
                    simp [locDisjoint_iff, Loc.diff] at this
        · rename_i hnil
          exfalso
          have := hshape' htwo
          cases registers with
          | nil => cases arguments with
            | nil => exact this rfl
            | cons => cases hregisters
          | cons r rest => exact hnil r rest rfl
      · trivial
  | load chunk address arguments destination | store chunk address arguments destination =>
      simp only [emitInstruction]
      refine Outcome.bind (mapM_register_pointwise c arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) fun i hi =>
          Or.inr (hready i (by simp [requiresRegister, hi]))) fun _ _ => ?_
      exact Outcome.bind (allocatedRegister_spec c destination
        (hbound _ (by simp [instrVars])) (Or.inr (hready _ (by simp [requiresRegister]))))
        fun _ _ => trivial
  | call sign target arguments results =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_ready c target fun i hi =>
        ⟨hbound i (by simp [instrVars, hi]), Or.inr (hready i (by simp [requiresRegister, hi]))⟩)
        fun _ _ => trivial
  | tailcall sign target arguments =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_ready c target fun i hi =>
        ⟨hbound i (by simp [instrVars, hi]), Or.inr (hready i (by simp [requiresRegister, hi]))⟩)
        fun _ _ => trivial
  | builtin external arguments result =>
      simp only [emitInstruction]
      refine Outcome.bind (Outcome.mapM (P := fun _ _ => True) _ arguments fun argument hargument =>
        allocatedBuiltinArg_outcome c argument fun i hi =>
          hbound i (List.mem_append_left _ (mem_params_of_builtin_args_of hargument hi)))
        fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinResult_ready c result fun i hi =>
        ⟨hbound i (by simp [instrVars, hi]),
          Or.inr (hready i (builtinResult_requiresRegister external arguments result hi))⟩)
        fun _ _ => trivial
  | cond condition arguments ifTrue ifFalse =>
      simp only [emitInstruction]
      exact Outcome.bind (mapM_register_pointwise c arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) fun i hi =>
          Or.inr (hready i (by simp [requiresRegister, hi]))) fun _ _ => trivial
  | jumptable argument targets =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedRegister_spec c argument
        (hbound _ (by simp [instrVars])) (Or.inr (hready _ (by simp [requiresRegister]))))
        fun _ _ => trivial
  | branch _ | ret _ => simp only [emitInstruction]; trivial

/-- With the colouring facts, `emitLTL` cannot fail. -/
theorem emitLTL_ready (G : Interference) (f : XFunction) (c : Coloring) (hwf : XWellFormed f)
    (hsize : c.locations.size = f.variables.size) (hproper : Proper G c)
    (hclass : ClassRespecting f c) (hedges : EmitEdges G f) (hshape : EmitShape f)
    (hready : ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsReady c instruction) :
    Outcome [] (fun _ => True) (emitLTL f c) := by
  unfold emitLTL
  simp only [← Array.forIn_toList]
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial fun block hblock state _ => ?_)
    fun _ _ => ?_
  · refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial
      fun instruction hinstruction state _ => ?_) fun _ _ => ?_
    · refine Outcome.bind (emitInstruction_ready G f c instruction _
        (((hwf.2 block hblock).2 instruction hinstruction).mono (Nat.le_of_eq hsize.symm)) hsize
        hproper hclass (hready block hblock instruction hinstruction)
        (hedges block hblock instruction hinstruction)
        (hshape block hblock instruction hinstruction)) fun _ _ => ?_
      split <;> (try split) <;> trivial
    · trivial
  · rw [Array.getElem?_eq_getElem hwf.1]
    trivial

theorem Outcome.forIn_hit {allowed : List String} {γ β : Type} (Q : β → Prop) (Bad : γ → Prop)
    (f : γ → β → Except String (ForInStep β)) :
    ∀ (values : List γ) (init : β),
      (∀ value ∈ values, ∀ state, Outcome allowed (fun step =>
        ∃ next, step = .yield next ∧ (Q state ∨ Bad value → Q next)) (f value state)) →
      Outcome allowed (fun result => Q init ∨ (∃ value ∈ values, Bad value) → Q result)
        (ForIn.forIn values init f)
  | [], _, _ => by
      show _ → _
      intro h; rcases h with h | ⟨_, h, _⟩
      · exact h
      · cases h
  | value :: rest, init, h => by
      rw [List.forIn_cons]
      refine Outcome.bind (h value (by simp) init) fun step hstep => ?_
      obtain ⟨next, rfl, hnext⟩ := hstep
      refine (Outcome.forIn_hit Q Bad f rest next fun other hother =>
        h other (by simp [hother])).mono (fun _ h => h) fun result hresult hpre => ?_
      rcases hpre with hq | ⟨v, hv, hbad⟩
      · exact hresult (Or.inl (hnext (Or.inl hq)))
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hresult (Or.inl (hnext (Or.inr hbad)))
        · exact hresult (Or.inr ⟨v, hv, hbad⟩)

theorem isEmpty_insert (set : IndexSet) (x : Nat) : (set.insert x).isEmpty = false :=
  Std.TreeSet.isEmpty_eq_false_of_contains Std.TreeSet.contains_insert_self

/-- An empty `neededSpills` result means every instruction is ready for emission. -/
theorem neededSpills_ready (f : XFunction) (c : Coloring) (hwf : XWellFormed f)
    (hsize : c.locations.size = f.variables.size) (needed : IndexSet)
    (h : neededSpills f c = .ok needed) (hempty : needed.isEmpty = true) :
    ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsReady c instruction := by
  have hout : Outcome [registerMessage] (fun result : IndexSet => (({} : IndexSet).isEmpty = false ∨
      ∃ block ∈ f.blocks.toList, ∃ instruction ∈ block.instructions, ¬ InsReady c instruction) →
        result.isEmpty = false) (neededSpills f c) := by
    unfold neededSpills
    simp only [← Array.forIn_toList]
    refine Outcome.bind (Outcome.forIn_hit (fun s : IndexSet => s.isEmpty = false)
      (fun block => ∃ instruction ∈ block.instructions, ¬ InsReady c instruction) _ _ _
      fun block hblock state => ?_) fun result hresult => Outcome.pure hresult
    refine Outcome.bind (Outcome.forIn_hit (fun s : IndexSet => s.isEmpty = false)
      (fun instruction => ¬ InsReady c instruction) _ _ _
      fun instruction hinstruction state => ?_) fun result hresult => ⟨result, rfl, fun hpre => ?_⟩
    · have hbound : ∀ value ∈ instrVars instruction, value < c.locations.size := fun value h =>
        hsize ▸ ((hwf.2 block hblock).2 instruction hinstruction).1 value h
      have hreg : registerMessage ∈ [registerMessage] := List.mem_singleton_self _
      refine Outcome.bind (Outcome.forIn_hit (fun s : IndexSet => s.isEmpty = false)
        (fun index => ¬ IsReg (locOf c index)) _ _ _ fun index hindex s => ?_) fun s' hs' => ?_
      · rw [allocatedLocation_eq (hbound index (requiresRegister_subset hindex))]
        show Outcome _ _ (match locOf c index with | .S .. => _ | _ => _)
        split
        · exact ⟨_, rfl, fun _ => isEmpty_insert _ _⟩
        · rename_i hnotS
          refine ⟨_, rfl, fun h => h.elim id fun hbad => (hbad ?_).elim⟩
          cases hl : locOf c index with
          | R m => exact ⟨m, rfl⟩
          | S => exact (hnotS _ _ _ hl).elim
      · have hs'' : state.isEmpty = false → s'.isEmpty = false := fun h => hs' (Or.inl h)
        cases instruction with
        | move source destination =>
            have hs : source < c.locations.size := hbound _ (by simp [instrVars])
            have hd : destination < c.locations.size := hbound _ (by simp [instrVars])
            dsimp only
            rw [allocatedLocation_eq hs, allocatedLocation_eq hd]
            show Outcome _ _ (match locOf c source, locOf c destination with
              | .S .., .S .. => _ | _, _ => _)
            split
            · split
              · exact ⟨_, rfl, fun _ => isEmpty_insert _ _⟩
              · rename_i heq1 heq2 hne
                refine ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ?_).elim⟩
                exact Or.inr (Or.inr (by simpa using hne))
            · rename_i hnotSS
              refine ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ?_).elim⟩
              cases hl : locOf c source with
              | R m => exact Or.inl ⟨m, hl⟩
              | S =>
                  cases hr : locOf c destination with
                  | R m => exact Or.inr (Or.inl ⟨m, hr⟩)
                  | S => exact (hnotSS _ _ _ _ _ _ hl hr).elim
        | reload source destination =>
            refine Outcome.bind (allocatedRegister_spec c destination
              (hbound _ (by simp [instrVars])) (Or.inl hreg)) fun m hm => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨m, hm⟩).elim⟩
        | spill source destination =>
            refine Outcome.bind (allocatedRegister_spec c source
              (hbound _ (by simp [instrVars])) (Or.inl hreg)) fun m hm => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨m, hm⟩).elim⟩
        | parmove sources destinations integerTemp floatTemp =>
            refine Outcome.bind (allocatedRegister_spec c integerTemp
              (hbound _ (by simp [instrVars])) (Or.inl hreg)) fun mi hmi => ?_
            refine Outcome.bind (allocatedRegister_spec c floatTemp
              (hbound _ (by simp [instrVars])) (Or.inl hreg)) fun mf hmf => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨⟨mi, hmi⟩, ⟨mf, hmf⟩⟩).elim⟩
        | _ =>
          refine ⟨_, rfl, fun h => h.elim hs'' fun hnot => hs' (Or.inr ?_)⟩
          simp only [InsReady, Classical.not_forall, exists_prop] at hnot
          exact hnot
    · exact hresult hpre
  have := hout.of_ok h
  intro block hblock instruction hinstruction
  refine Classical.byContradiction fun hnot => ?_
  have := this (Or.inr ⟨block, hblock, instruction, hinstruction, hnot⟩)
  rw [hempty] at this; cases this

theorem Outcome.with_eq {α : Type} {allowed : List String} {Q : α → Prop} {x : Except String α}
    (h : Outcome allowed Q x) : Outcome allowed (fun a => Q a ∧ x = .ok a) x := by
  cases x with
  | ok value => exact ⟨h, rfl⟩
  | error message => exact h

/-- The messages left once the colouring facts hold: only the select phase's own failures. The
emitter cannot fail (`emitLTL_ready`), and `neededSpills` cannot fail on a round function
(`Provenance.round_spills`). -/
def readyMessages : List String :=
  colorMessages

/-- The spill rounds' functions for `original`: itself, and every `insertSpills` result. -/
def RoundFunction (original g : XFunction) : Prop :=
  g = original ∨ ∃ spilled round count, insertSpills original spilled round = .ok (g, count)

/-- The colouring fact taken as a premise: on each round function, interfering stack-fixed
variables have disjoint slots (`SlotEdgesSeparated`, the remaining hypothesis of
`findColoring_proper`). Fixed-register separation comes from `XTLFixed`, register classes from
`findColoring_classRespecting`, and the emitter's edges from `buildInterference_emitEdges`. -/
structure ColoringFacts (configuration : Config.CompilerConfig) (original : XFunction) : Prop where
  slots : ∀ g liveness, RoundFunction original g → analyzeLiveness g = .ok liveness →
    SlotEdgesSeparated (buildInterference configuration g liveness) g

theorem allocationRounds_ready (configuration : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (facts : ColoringFacts configuration original) (dead : Nat)
    (hwf : XWellFormed original) (hno : NoSpillCode original) (hfixed : XTLFixed.FixedV original.variables)
    (hready : Provenance.SpillReady original) (hshape : EmitShape original) :
    ∀ (round : Nat) (spilled : IndexSet), SpillLoop.RoundInv original round spilled →
      Outcome readyMessages (fun _ => True)
        (allocationRounds configuration context original dead round spilled)
  | round, spilled, hinv => by
      have hfirst : Outcome [] (fun r : XFunction × Nat => (XWellFormed r.1 ∧ EmitShape r.1 ∧
            RoundFunction original r.1) ∧
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
            (.ok r : Except String (XFunction × Nat)))
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) := by
        split
        · exact ⟨⟨hwf, hshape, Or.inl rfl⟩, rfl⟩
        · have := (SpillShape.insertSpills_spec_shape original spilled round hwf hno hshape).withEq
          refine this.mono (fun _ h => by simp at h) fun r h => ⟨⟨h.1.1.1, h.1.2,
            Or.inr ⟨spilled, round, r.2, h.2⟩⟩, h.2⟩
      rw [allocationRounds]
      split
      rotate_left
      all_goals
        rename_i hround
        simp only [hround, Bool.false_eq_true, ite_true, ite_false] at hfirst
      all_goals
        refine Outcome.bind (hfirst.mono (fun _ h => by simp at h) fun _ h => h) fun r hr => ?_
        obtain ⟨liveness, hliveness⟩ := analyzeLiveness_ok r.1 fun b hb p hp =>
          (hr.1.1.2 b hb).1 p hp
        refine Outcome.bind (P := fun l => analyzeLiveness r.1 = .ok l) (by rw [hliveness]; rfl)
          fun liveness hliveness => ?_
        refine Outcome.bind ((findColoring_outcome configuration context r.1 liveness).withEq.mono
          (fun m hm => hm) fun _ h => h) fun coloring hcoloring => ?_
        have h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
            (.ok (r.1, r.2) : Except String (XFunction × Nat)) := by
          simp only [hround, Bool.false_eq_true, ite_true, ite_false]; exact hr.2
        have hnoreg := (Provenance.round_spills configuration context original dead round spilled
          r.1 r.2 liveness coloring hready h1 hliveness hcoloring.2).1
        have hsize := hcoloring.1
        have hfv : XTLFixed.FixedV r.1.variables := by
          rcases hr.1.2.2 with h | ⟨_, _, _, h⟩
          · rw [h]; exact hfixed
          · exact hfixed.ext (XTLFixed.insertSpills_ext h)
        have hproper := (findColoring_proper configuration context r.1 liveness coloring hcoloring.2
          hfv.separated (facts.slots r.1 liveness hr.1.2.2 hliveness)).2.1
        have hclass := findColoring_classRespecting _ _ _ _ _ hcoloring.2
        have hedges := buildInterference_emitEdges configuration r.1 liveness hr.1.1 hr.1.2.1
        refine Outcome.bind (P := fun needed => neededSpills r.1 coloring = .ok needed) ?_
          fun needed hneeded => ?_
        · have hout := neededSpills_outcome r.1 coloring hr.1.1 (Nat.le_of_eq hsize.symm)
          cases hn : neededSpills r.1 coloring with
          | ok v => rfl
          | error e =>
              rw [hn] at hout
              have he : e ∈ [registerMessage] := hout
              exact absurd (by simpa [registerMessage, Provenance.machineRegisterError] using he)
                (hnoreg e hn)
        split
        · rename_i hempty
          have hreadyI := neededSpills_ready r.1 coloring hr.1.1 hsize needed hneeded hempty
          exact Outcome.bind ((emitLTL_ready _ r.1 coloring hr.1.1 hsize hproper hclass hedges hr.1.2.1
            hreadyI).mono (fun m hm => by simp at hm) fun _ h => h) fun _ _ => trivial
        · rename_i hne
          obtain ⟨⟨v, hv, hvs⟩, hlt, hinv', -⟩ := SpillLoop.allocationRounds_retry configuration
            context original dead round spilled r.1 r.2 liveness coloring needed hready
            hinv h1 hliveness hcoloring.2 hneeded (by simpa using hne)
          have hany : (needed.toList.any fun index => index >= original.variables.size) = false := by
            rw [List.any_eq_false]
            intro x hx
            simpa using hlt x (Std.TreeSet.mem_toList.mp hx)
          have hsize' : spilled.size < (setUnion spilled needed).size ∧
              (setUnion spilled needed).size ≤ original.variables.size :=
            ⟨SpillLoop.size_lt_union hv hvs, SpillLoop.size_le_of_lt fun x hx =>
              hinv'.1 x (Std.TreeSet.mem_iff_contains.mp hx)⟩
          rw [hany]
          simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hsize']
          exact allocationRounds_ready configuration context original facts dead hwf hno hfixed hready hshape
            (round + 1) (setUnion spilled needed) hinv'
termination_by _ spilled => original.variables.size - spilled.size
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- With the slot-separation premise, `allocate` fails only with one of the select phase's own
colouring failures (`colorMessages`): the emitter, `neededSpills` and the spill loop cannot fail. -/
theorem allocate_errors_ready (configuration : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) (env : RTLtyping.regenv)
    (hwin : X86_64.Archi.win64 configuration = false)
    (hreserved : reservedWellFormed context = true)
    (hwt : RTLtyping.wt_function configuration source env)
    (hasm : ∀ types, RTLtyping.type_function configuration source = .OK types →
      builtinFits context types source = true)
    (facts : ∀ types initial liveness, RTLtyping.wt_function configuration source types →
      buildXTL configuration source types = .ok initial →
      analyzeLiveness initial = .ok liveness →
      ColoringFacts configuration (eliminateDeadCode initial liveness).1) :
    Outcome readyMessages (fun _ => True) (allocate configuration context source) := by
  obtain ⟨types, htypes⟩ := RTLtyping.type_function_complete configuration source env hwt
  have hwt' := RTLtyping.type_function_correct configuration source types htypes
  have hfits := hasm types htypes
  simp only [builtinFits, Option.isNone_iff_eq_none] at hfits
  unfold allocate
  simp only [hwin, hreserved, htypes, Bool.false_eq_true, ↓reduceIte]
  refine Outcome.bind (P := fun t => t = types) (Outcome.pure rfl) fun t ht => ?_
  subst ht
  rw [hfits]
  refine Outcome.bind ((buildXTL_spec configuration source t hwt').withEq.mono
    (fun _ h => by simp at h) fun _ h => h) fun initial hinitial' => ?_
  obtain ⟨hinitial, hbuild⟩ := hinitial'
  obtain ⟨liveness, hliveness⟩ := analyzeLiveness_ok initial fun b hb p hp =>
    (hinitial.1.2 b hb).1 p hp
  rw [hliveness]
  obtain ⟨hwf, hno, -⟩ := eliminateDeadCode_wf initial liveness hinitial.1 hinitial.2.1
  exact allocationRounds_ready configuration context _ (facts t initial liveness hwt' hbuild hliveness)
    _ hwf hno (by rw [XTLFixed.eliminateDeadCode_vars]; exact XTLFixed.buildXTL_binv hbuild)
    (eliminateDeadCode_spillReady initial liveness hinitial.2.2.2.1)
    (eliminateDeadCode_emitShape initial liveness hinitial.2.2.2.2) 0 ∅
    (SpillLoop.roundInv_start _)

end LTLReady

end CompCert4Lean.Allocator.Complete
