import CompCert4Lean.Allocator.ErrorsOnly
import CompCert4Lean.Allocator.SpillShape
import CompCert4Lean.Allocator.ColoringProper

/-!
# The LTL emitter's semantic checks cannot fire

`emitLTL` checks four facts about the colouring: no stack-to-stack move remains, the
parallel-move temporaries have the right register class and alias no operand, and a
two-address result overlaps no remaining operand. This file proves they all hold when

* `neededSpills` returned no spill candidates (`InsReady`: moves have a register side,
  reload/spill and parallel-move temporaries are registers);
* the colouring is proper for the interference graph (`Proper`, the statement of
  `findColoring_proper`) and keeps unfixed variables in their register class;
* the graph has the parallel-move and two-address edges (`EmitEdges`);
* the function has fresh, unfixed parallel-move temporaries and two-address results that are
  either the first operand or absent from the rest (`EmitShape`; proved for `buildXTL`,
  dead-code elimination and every spill round).

The first is proved here; the colouring and interference facts are premises
(`ColoringFacts`). Under them `emitLTL` can fail only with "machine register required for
an allocated operand" (an annotation's result on the stack), and `allocate_errors_ready`
drops the four semantic checks from `allocate_errors_only`.
-/

namespace CompCert4Lean.Allocator

open Common.AST Backend Backend.Locations Backend.LTL X86.Machregs

namespace LTLReady

open InterferenceSound ColoringSound

def IsReg (location : loc) : Prop := ∃ register, location = .R register

/-- What an empty `neededSpills` result guarantees about one instruction. -/
def InsReady (c : Coloring) : XInstruction → Prop
  | .move source destination =>
      IsReg (locOf c source) ∨ IsReg (locOf c destination) ∨
        locEqual (locOf c source) (locOf c destination) = true
  | .reload _ destination => IsReg (locOf c destination)
  | .spill source _ => IsReg (locOf c source)
  | .parmove _ _ integerTemp floatTemp => IsReg (locOf c integerTemp) ∧ IsReg (locOf c floatTemp)
  | _ => True

/-- Interference edges the emitter relies on. -/
def InsEdges (G : Interference) : XInstruction → Prop
  | .parmove sources destinations integerTemp floatTemp =>
      ∀ x ∈ sources ++ destinations, Adj G integerTemp x ∧ Adj G floatTemp x
  | .op operation (source :: rest) result =>
      twoAddress operation = true → ∀ x ∈ rest, x ≠ source → x ≠ result → Adj G result x
  | _ => True

def EmitEdges (G : Interference) (f : XFunction) : Prop :=
  ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsEdges G instruction

/-- Unfixed variables coloured with a register get one of their class. -/
def ClassRespecting (f : XFunction) (c : Coloring) : Prop :=
  ∀ x register, x < f.variables.size → (variableInfo f x).fixed = none →
    locOf c x = .R register → machineClass register = registerClass (variableInfo f x).type

theorem regEqual_iff {left right : mreg} : regEqual left right = true ↔ left = right := by
  unfold regEqual; cases mreg_eq left right <;> simp_all

theorem locOf_of_lt {c : Coloring} {x : Nat} (h : x < c.locations.size) :
    c.locations[x]? = some (locOf c x) := by
  simp [locOf, Array.getElem?_eq_getElem h]

theorem allocatedLocation_eq {c : Coloring} {x : Nat} (h : x < c.locations.size) :
    allocatedLocation c x = .ok (locOf c x) := by
  simp [allocatedLocation, locOf_of_lt h]

theorem allocatedRegister_spec {allowed : List String} (c : Coloring) (x : Nat)
    (h : x < c.locations.size) (hallowed : registerMessage ∈ allowed) :
    Outcome allowed (fun register => locOf c x = .R register) (allocatedRegister c x) := by
  unfold allocatedRegister
  rw [allocatedLocation_eq h]
  show Outcome _ _ (match locOf c x with | .R register => _ | .S .. => _)
  split
  · rename_i register heq; exact heq
  · exact Outcome.throw hallowed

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
    (h : ∀ x ∈ xs, x < c.locations.size) (hallowed : registerMessage ∈ allowed) :
    Outcome allowed (fun registers => Pointwise (fun x register => locOf c x = .R register) xs registers)
      (xs.mapM (allocatedRegister c)) :=
  Outcome.mapM _ xs fun x hx => allocatedRegister_spec c x (h x hx) hallowed

theorem pointwise_mem {xs : List Nat} {registers : List mreg} {P : Nat → mreg → Prop}
    (h : Pointwise P xs registers) {register : mreg} (hr : register ∈ registers) :
    ∃ x ∈ xs, P x register := h.mem register hr

/-- The emitter's semantic checks hold for one instruction. -/
theorem emitInstruction_ready (G : Interference) (f : XFunction) (c : Coloring)
    (source : XInstruction) (nextSlot : Nat) (hwf : InstrWF c.locations.size source)
    (hsize : c.locations.size = f.variables.size) (hproper : Proper G c)
    (hclass : ClassRespecting f c) (hready : InsReady c source) (hedges : InsEdges G source)
    (hshape : InsShapeIn f.variables source) :
    Outcome [registerMessage] (fun _ => True) (emitInstruction c source nextSlot) := by
  obtain ⟨hbound, hshape'⟩ := hwf
  have hreg : registerMessage ∈ [registerMessage] := List.mem_singleton_self _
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
        hbound i (by simp [instrVars, hi])) hreg) fun registers hregisters => ?_
      refine Outcome.bind (allocatedRegister_spec c destination hd hreg) fun dreg hdreg => ?_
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
      refine Outcome.bind (mapM_register_outcome c arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) hreg) fun _ _ => ?_
      exact Outcome.bind (allocatedRegister_outcome c destination
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
  | call sign target arguments results =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_outcome c hreg target fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | tailcall sign target arguments =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_outcome c hreg target fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | builtin external arguments result =>
      simp only [emitInstruction]
      refine Outcome.bind (Outcome.mapM (P := fun _ _ => True) _ arguments fun argument hargument =>
        allocatedBuiltinArg_outcome c argument fun i hi =>
          hbound i (List.mem_append_left _ (mem_params_of_builtin_args_of hargument hi)))
        fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinResult_outcome c hreg result fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | cond condition arguments ifTrue ifFalse =>
      simp only [emitInstruction]
      exact Outcome.bind (mapM_register_outcome c arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) hreg) fun _ _ => trivial
  | jumptable argument targets =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedRegister_outcome c argument
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
  | branch _ | ret _ => simp only [emitInstruction]; trivial

/-- With the colouring facts, `emitLTL` fails only on an annotation result left on the stack. -/
theorem emitLTL_ready (G : Interference) (f : XFunction) (c : Coloring) (hwf : XWellFormed f)
    (hsize : c.locations.size = f.variables.size) (hproper : Proper G c)
    (hclass : ClassRespecting f c) (hedges : EmitEdges G f) (hshape : EmitShape f)
    (hready : ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsReady c instruction) :
    Outcome [registerMessage] (fun _ => True) (emitLTL f c) := by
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
      refine Outcome.bind (Outcome.forIn_hit (fun s : IndexSet => s.isEmpty = false) (fun _ => False)
        _ _ _ fun index hindex s => ?_) fun s' hs' => ?_
      · rw [allocatedLocation_eq (hbound index (requiresRegister_subset hindex))]
        show Outcome _ _ (match locOf c index with | .S .. => _ | _ => _)
        split
        · exact ⟨_, rfl, fun _ => isEmpty_insert _ _⟩
        · exact ⟨_, rfl, fun h => h.elim id False.elim⟩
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
              (hbound _ (by simp [instrVars])) hreg) fun m hm => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨m, hm⟩).elim⟩
        | spill source destination =>
            refine Outcome.bind (allocatedRegister_spec c source
              (hbound _ (by simp [instrVars])) hreg) fun m hm => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨m, hm⟩).elim⟩
        | parmove sources destinations integerTemp floatTemp =>
            refine Outcome.bind (allocatedRegister_spec c integerTemp
              (hbound _ (by simp [instrVars])) hreg) fun mi hmi => ?_
            refine Outcome.bind (allocatedRegister_spec c floatTemp
              (hbound _ (by simp [instrVars])) hreg) fun mf hmf => ?_
            exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot ⟨⟨mi, hmi⟩, ⟨mf, hmf⟩⟩).elim⟩
        | _ => exact ⟨_, rfl, fun h => h.elim hs'' fun hnot => (hnot trivial).elim⟩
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

/-- The messages left once the colouring facts hold. -/
def readyMessages : List String :=
  colorMessages ++ [registerMessage]

/-- Colouring facts taken as premises: `findColoring_proper`'s properness, register classes
respected, and the parallel-move and two-address interference edges. -/
structure ColoringFacts (configuration : Config.CompilerConfig) (context : AllocationContext) : Prop where
  proper : ∀ f liveness c, XWellFormed f → findColoring configuration context f liveness = .ok c →
    Proper (buildInterference configuration f liveness) c
  classes : ∀ f liveness c, XWellFormed f → findColoring configuration context f liveness = .ok c →
    ClassRespecting f c
  edges : ∀ f liveness, XWellFormed f → EmitShape f →
    EmitEdges (buildInterference configuration f liveness) f

theorem allocationRounds_ready (configuration : Config.CompilerConfig) (context : AllocationContext)
    (facts : ColoringFacts configuration context)
    (original : XFunction) (dead : Nat) (hwf : XWellFormed original) (hno : NoSpillCode original)
    (hready : Provenance.SpillReady original) (hshape : EmitShape original) :
    ∀ (round : Nat) (spilled : IndexSet), SpillLoop.RoundInv original round spilled →
      Outcome readyMessages (fun _ => True)
        (allocationRounds configuration context original dead round spilled)
  | round, spilled, hinv => by
      have hfirst : Outcome [] (fun r : XFunction × Nat => (XWellFormed r.1 ∧ EmitShape r.1) ∧
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
            (.ok r : Except String (XFunction × Nat)))
          (if round == 0 then pure (original, 0) else insertSpills original spilled round) := by
        refine Outcome.withEq ?_
        split
        · exact ⟨hwf, hshape⟩
        · exact (SpillShape.insertSpills_spec_shape original spilled round hwf hno hshape).mono
            (fun _ h => by simp at h) fun _ h => ⟨h.1.1, h.2⟩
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
          (fun m hm => by simp only [readyMessages, List.mem_append]; exact Or.inl hm)
          fun _ h => h) fun coloring hcoloring => ?_
        have hsize := hcoloring.1
        have hproper := facts.proper _ _ _ hr.1.1 hcoloring.2
        have hclass := facts.classes _ _ _ hr.1.1 hcoloring.2
        have hedges := facts.edges r.1 liveness hr.1.1 hr.1.2
        refine Outcome.bind ((neededSpills_outcome r.1 coloring hr.1.1
          (Nat.le_of_eq hsize.symm)).withEq.mono
          (fun m hm => by simp_all [readyMessages]) fun _ h => h) fun needed hneeded => ?_
        split
        · rename_i hempty
          have hreadyI := neededSpills_ready r.1 coloring hr.1.1 hsize needed hneeded.2 hempty
          exact Outcome.bind ((emitLTL_ready _ r.1 coloring hr.1.1 hsize hproper hclass hedges hr.1.2
            hreadyI).mono (fun m hm => by simp_all [readyMessages]) fun _ h => h) fun _ _ => trivial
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
          have hsize' : spilled.size < (setUnion spilled needed).size ∧
              (setUnion spilled needed).size ≤ original.variables.size :=
            ⟨SpillLoop.size_lt_union hv hvs, SpillLoop.size_le_of_lt fun x hx =>
              hinv'.1 x (Std.TreeSet.mem_iff_contains.mp hx)⟩
          rw [hany]
          simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_left hsize']
          exact allocationRounds_ready configuration context facts original dead hwf hno hready hshape
            (round + 1) (setUnion spilled needed) hinv'
termination_by _ spilled => original.variables.size - spilled.size
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- With the colouring facts as premises, the LTL emitter's four semantic checks never fire:
`allocate` fails only with a colouring failure, an annotation result on the stack, the round
budget, or an unallocatable spill temporary. -/
theorem allocate_errors_ready (configuration : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) (env : RTLtyping.regenv)
    (hwin : X86_64.Archi.win64 configuration = false)
    (hreserved : reservedWellFormed context = true)
    (hwt : RTLtyping.wt_function configuration source env)
    (hasm : ∀ types, RTLtyping.type_function configuration source = .OK types →
      asmFits context types source = true)
    (facts : ColoringFacts configuration context) :
    Outcome readyMessages (fun _ => True) (allocate configuration context source) := by
  obtain ⟨types, htypes⟩ := RTLtyping.type_function_complete configuration source env hwt
  have hwt' := RTLtyping.type_function_correct configuration source types htypes
  have hfits := hasm types htypes
  simp only [asmFits, Option.isNone_iff_eq_none] at hfits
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
  exact allocationRounds_ready configuration context facts _ _ hwf hno
    (eliminateDeadCode_spillReady initial liveness hinitial.2.2.2.1)
    (eliminateDeadCode_emitShape initial liveness hinitial.2.2.2.2) 0 ∅
    (SpillLoop.roundInv_start _)

end LTLReady

end CompCert4Lean.Allocator
