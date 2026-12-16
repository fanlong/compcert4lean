import CompCert4Lean.Allocator.Complete.XTLBuildWF

/-!
# Which errors the LTL emitter can raise

On a well-formed XTL function with one location per variable, `emitLTL` can fail only
with the messages in `ltlMessages`: a stack-to-stack move, a parallel-move temporary of the
wrong class or aliasing an operand, an overlapping two-address result, or a stack location
where a register is required. The parallel-move arity, missing-source and entry checks
cannot fire.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend Backend.Locations Backend.LTL X86.Machregs

def stackMoveMessage : String := "unresolved stack-to-stack move"

theorem emitMove_outcome (source destination : loc) :
    Outcome [stackMoveMessage] (fun _ => True) (emitMove source destination) := by
  unfold emitMove
  split
  · trivial
  · split <;> first | trivial | exact List.mem_singleton_self _

theorem emitParallelCopy_outcome (source destination : loc) (integerTemp floatTemp : mreg) :
    Outcome [stackMoveMessage] (fun _ => True)
      (emitParallelCopy source destination integerTemp floatTemp) := by
  unfold emitParallelCopy
  split
  · trivial
  · split
    · trivial
    · exact emitMove_outcome _ _

/-- `parallelMoves` fails only where its moves through a temporary or its copies fail. -/
theorem parallelMoves_outcome_of {allowed : List String} (integerTemp floatTemp : mreg)
    (hleft : ∀ (register : mreg) destination,
      Outcome allowed (fun _ => True) (emitMove (.R register) destination))
    (hright : ∀ source (register : mreg),
      Outcome allowed (fun _ => True) (emitMove source (.R register)))
    (hcopy : ∀ source destination,
      Outcome allowed (fun _ => True) (emitParallelCopy source destination integerTemp floatTemp))
    (moves : List (loc × loc)) (nextSlot : Nat)
    (code : List instruction) (hsafe : MovesSafe integerTemp floatTemp moves) :
    Outcome allowed (fun _ => True)
      (parallelMoves integerTemp floatTemp moves nextSlot code hsafe) := by
  induction moves, nextSlot, code, hsafe using parallelMoves.induct integerTemp floatTemp
  case case1 moves nextSlot code hsafe h =>
    rw [parallelMoves, dite_eq_left h]; trivial
  case case2 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved message hm =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · (rename_i h; exact (hleft _ _).of_error h)
      · rename_i h; cases h.symm.trans hm
    · rename_i h; rw [hready] at h; cases h
  case case3 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved preceding hpre message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hpre
      · split
        · (rename_i h; exact (hcopy _ _).of_error h)
        · rename_i h; cases h.symm.trans hc
    · rename_i h; rw [hready] at h; cases h
  case case4 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved preceding hpre pending copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hpre
      · rename_i preceding' h
        cases h.symm.trans hpre
        split
        · rename_i h; cases h.symm.trans hc
        · rename_i copy' h
          cases h.symm.trans hc
          exact ih
    · rename_i h; rw [hready] at h; cases h
  case case5 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_right (by exact hsave)]
      split
      · (rename_i h; exact (hcopy _ _).of_error h)
      · rename_i h; cases h.symm.trans hc
    · rename_i h; rw [hready] at h; cases h
  case case6 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_right (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hc
      · rename_i copy' h
        cases h.symm.trans hc
        exact ih
    · rename_i h; rw [hready] at h; cases h
  case case7 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      message hm =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · (rename_i h; exact (hleft _ _).of_error h)
        · rename_i h; cases h.symm.trans hm
  case case8 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      spill hs message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hs
        · split
          · (rename_i h; exact (hright _ _).of_error h)
          · rename_i h; cases h.symm.trans hc
  case case9 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      spill hs saving copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hs
        · rename_i spill' h
          cases h.symm.trans hs
          split
          · rename_i h; cases h.symm.trans hc
          · rename_i copy' h
            cases h.symm.trans hc
            exact ih
  case case10 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_right (by exact hused)]
        split
        · (rename_i h; exact (hright _ _).of_error h)
        · rename_i h; cases h.symm.trans hc
  case case11 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_right (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hc
        · rename_i copy' h
          cases h.symm.trans hc
          exact ih
  case case12 moves nextSlot code hsafe h0 hready source sd hpick hany ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_neg hany]
        exact ih

theorem parallelMoves_outcome (integerTemp floatTemp : mreg) (moves : List (loc × loc)) (nextSlot : Nat)
    (code : List instruction) (hsafe : MovesSafe integerTemp floatTemp moves) :
    Outcome [stackMoveMessage] (fun _ => True)
      (parallelMoves integerTemp floatTemp moves nextSlot code hsafe) :=
  parallelMoves_outcome_of integerTemp floatTemp (fun _ _ => emitMove_outcome _ _)
    (fun _ _ => emitMove_outcome _ _) (fun _ _ => emitParallelCopy_outcome _ _ _ _) moves nextSlot
    code hsafe

def registerMessage : String := "machine register required for an allocated operand"

/-- The messages `emitLTL` can still raise on well-formed XTL. -/
def ltlMessages : List String :=
  [stackMoveMessage, registerMessage, "parallel move temporary has the wrong register class",
    "parallel move temporary aliases an operand", "two-address result overlaps a remaining operand"]

theorem resolveParallelMoves_outcome (sources destinations : List loc) (integerTemp floatTemp : mreg)
    (nextSlot : Nat) (hlength : sources.length = destinations.length) :
    Outcome ltlMessages (fun _ => True)
      (resolveParallelMoves sources destinations integerTemp floatTemp nextSlot) := by
  unfold resolveParallelMoves
  simp only [hlength, beq_self_eq_true, ↓reduceIte]
  split
  · split
    · exact (parallelMoves_outcome _ _ _ _ _ _).mono (by simp [ltlMessages]) fun _ h => h
    · exact Outcome.throw (by simp [ltlMessages])
  · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [ltlMessages])) fun _ h => h.elim

theorem allocatedLocation_outcome {allowed : List String} (coloring : Coloring) (index : Nat)
    (h : index < coloring.locations.size) :
    Outcome allowed (fun _ => True) (allocatedLocation coloring index) := by
  unfold allocatedLocation
  rw [Array.getElem?_eq_getElem h]
  trivial

theorem allocatedRegister_outcome {allowed : List String} (coloring : Coloring) (index : Nat)
    (h : index < coloring.locations.size) (hallowed : registerMessage ∈ allowed) :
    Outcome allowed (fun _ => True) (allocatedRegister coloring index) := by
  unfold allocatedRegister
  refine Outcome.bind (allocatedLocation_outcome coloring index h) fun location _ => ?_
  split
  · trivial
  · exact Outcome.throw hallowed

theorem mapM_location_outcome {allowed : List String} (coloring : Coloring) (indices : List Nat)
    (h : ∀ index ∈ indices, index < coloring.locations.size) :
    Outcome allowed (fun results => results.length = indices.length)
      (indices.mapM (allocatedLocation coloring)) :=
  (Outcome.mapM (P := fun _ _ => True) _ indices fun index hindex =>
    allocatedLocation_outcome coloring index (h index hindex)).mono (fun _ h => h)
    fun _ h => h.length_eq

theorem mapM_register_outcome {allowed : List String} (coloring : Coloring) (indices : List Nat)
    (h : ∀ index ∈ indices, index < coloring.locations.size) (hallowed : registerMessage ∈ allowed) :
    Outcome allowed (fun results => results.length = indices.length)
      (indices.mapM (allocatedRegister coloring)) :=
  (Outcome.mapM (P := fun _ _ => True) _ indices fun index hindex =>
    allocatedRegister_outcome coloring index (h index hindex) hallowed).mono (fun _ h => h)
    fun _ h => h.length_eq

theorem allocatedBuiltinArg_outcome {allowed : List String} (coloring : Coloring) :
    ∀ (argument : builtin_arg Nat), (∀ index ∈ params_of_builtin_arg argument,
      index < coloring.locations.size) →
      Outcome allowed (fun _ => True) (allocatedBuiltinArg coloring argument)
  | .BA index, h => by
      unfold allocatedBuiltinArg
      exact Outcome.bind (allocatedLocation_outcome coloring index (h index (by simp [params_of_builtin_arg])))
        fun _ _ => trivial
  | .BA_splitlong high low, h => by
      unfold allocatedBuiltinArg
      refine Outcome.bind (allocatedBuiltinArg_outcome coloring high fun i hi =>
        h i (by simp [params_of_builtin_arg, hi])) fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinArg_outcome coloring low fun i hi =>
        h i (by simp [params_of_builtin_arg, hi])) fun _ _ => trivial
  | .BA_addptr left right, h => by
      unfold allocatedBuiltinArg
      refine Outcome.bind (allocatedBuiltinArg_outcome coloring left fun i hi =>
        h i (by simp [params_of_builtin_arg, hi])) fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinArg_outcome coloring right fun i hi =>
        h i (by simp [params_of_builtin_arg, hi])) fun _ _ => trivial
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack .., _
  | .BA_addrstack _, _ | .BA_loadglobal .., _ | .BA_addrglobal .., _ => by
      unfold allocatedBuiltinArg; trivial

theorem allocatedBuiltinResult_outcome {allowed : List String} (coloring : Coloring)
    (hallowed : registerMessage ∈ allowed) :
    ∀ (result : builtin_res Nat), (∀ index ∈ params_of_builtin_res result,
      index < coloring.locations.size) →
      Outcome allowed (fun _ => True) (allocatedBuiltinResult coloring result)
  | .BR index, h => by
      unfold allocatedBuiltinResult
      exact Outcome.bind (allocatedRegister_outcome coloring index
        (h index (by simp [params_of_builtin_res])) hallowed) fun _ _ => trivial
  | .BR_none, _ => by unfold allocatedBuiltinResult; trivial
  | .BR_splitlong high low, h => by
      unfold allocatedBuiltinResult
      refine Outcome.bind (allocatedBuiltinResult_outcome coloring hallowed high fun i hi =>
        h i (by simp [params_of_builtin_res, hi])) fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinResult_outcome coloring hallowed low fun i hi =>
        h i (by simp [params_of_builtin_res, hi])) fun _ _ => trivial

theorem allocatedTarget_outcome {allowed : List String} (coloring : Coloring)
    (hallowed : registerMessage ∈ allowed) (target : Sum Nat ident)
    (h : ∀ index ∈ targetUses target, index < coloring.locations.size) :
    Outcome allowed (fun _ => True) (allocatedTarget coloring target) := by
  cases target with
  | inl index =>
      unfold allocatedTarget
      exact Outcome.bind (allocatedRegister_outcome coloring index
        (h index (by simp [targetUses])) hallowed) fun _ _ => trivial
  | inr _ => unfold allocatedTarget; trivial

theorem emitInstruction_outcome (coloring : Coloring) (source : XInstruction) (nextSlot : Nat)
    (h : InstrWF coloring.locations.size source) :
    Outcome ltlMessages (fun _ => True) (emitInstruction coloring source nextSlot) := by
  obtain ⟨hbound, hshape⟩ := h
  have hreg : registerMessage ∈ ltlMessages := by simp [ltlMessages]
  have hstack : ∀ m ∈ [stackMoveMessage], m ∈ ltlMessages := by simp [ltlMessages]
  cases source with
  | parmove sources destinations integerTemp floatTemp =>
      simp only [emitInstruction]
      refine Outcome.bind (mapM_location_outcome coloring sources fun i hi =>
        hbound i (by simp [instrVars, hi])) fun ss hss => ?_
      refine Outcome.bind (mapM_location_outcome coloring destinations fun i hi =>
        hbound i (by simp [instrVars, hi])) fun ds hds => ?_
      refine Outcome.bind (allocatedRegister_outcome coloring integerTemp
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => ?_
      refine Outcome.bind (allocatedRegister_outcome coloring floatTemp
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => ?_
      exact resolveParallelMoves_outcome _ _ _ _ _ (by
        simp only [InstrShape] at hshape; rw [hss, hds, hshape])
  | move s d | reload s d | spill s d =>
      simp only [emitInstruction]
      refine Outcome.bind (allocatedLocation_outcome coloring s
        (hbound _ (by simp [instrVars]))) fun _ _ => ?_
      refine Outcome.bind (allocatedLocation_outcome coloring d
        (hbound _ (by simp [instrVars]))) fun _ _ => ?_
      exact Outcome.bind ((emitMove_outcome _ _).mono hstack fun _ h => h) fun _ _ => trivial
  | op operation arguments destination =>
      simp only [emitInstruction]
      refine Outcome.bind (mapM_register_outcome coloring arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) hreg) fun registers hregisters => ?_
      refine Outcome.bind (allocatedRegister_outcome coloring destination
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => ?_
      split
      · rename_i htwo
        split
        · split
          · exact Outcome.bind ((emitMove_outcome _ _).mono hstack fun _ h => h) fun _ _ => trivial
          · exact Outcome.bind (P := fun _ => False) (Outcome.throw (by simp [ltlMessages]))
              fun _ h => h.elim
        · rename_i hnil
          exfalso
          have := hshape htwo
          cases registers with
          | nil => cases arguments with
            | nil => exact this rfl
            | cons => simp at hregisters
          | cons r rest => exact hnil r rest rfl
      · trivial
  | load chunk address arguments destination | store chunk address arguments destination =>
      simp only [emitInstruction]
      refine Outcome.bind (mapM_register_outcome coloring arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) hreg) fun _ _ => ?_
      exact Outcome.bind (allocatedRegister_outcome coloring destination
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
  | call sign target arguments results =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_outcome coloring hreg target fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | tailcall sign target arguments =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedTarget_outcome coloring hreg target fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | builtin external arguments result =>
      simp only [emitInstruction]
      refine Outcome.bind (Outcome.mapM (P := fun _ _ => True) _ arguments fun argument hargument =>
        allocatedBuiltinArg_outcome coloring argument fun i hi =>
          hbound i (List.mem_append_left _ (mem_params_of_builtin_args_of hargument hi)))
        fun _ _ => ?_
      exact Outcome.bind (allocatedBuiltinResult_outcome coloring hreg result fun i hi =>
        hbound i (by simp [instrVars, hi])) fun _ _ => trivial
  | cond condition arguments ifTrue ifFalse =>
      simp only [emitInstruction]
      exact Outcome.bind (mapM_register_outcome coloring arguments (fun i hi =>
        hbound i (by simp [instrVars, hi])) hreg) fun _ _ => trivial
  | jumptable argument targets =>
      simp only [emitInstruction]
      exact Outcome.bind (allocatedRegister_outcome coloring argument
        (hbound _ (by simp [instrVars])) hreg) fun _ _ => trivial
  | branch _ | ret _ => simp only [emitInstruction]; trivial

theorem emitLTL_outcome (function : XFunction) (coloring : Coloring) (hwf : XWellFormed function)
    (hsize : function.variables.size ≤ coloring.locations.size) :
    Outcome ltlMessages (fun _ => True) (emitLTL function coloring) := by
  unfold emitLTL
  simp only [← Array.forIn_toList]
  refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial fun block hblock state _ => ?_)
    fun _ _ => ?_
  · refine Outcome.bind (Outcome.forIn (fun _ => True) _ _ _ trivial
      fun instruction hinstruction state _ => ?_) fun _ _ => ?_
    · refine Outcome.bind (emitInstruction_outcome coloring instruction _
        (((hwf.2 block hblock).2 instruction hinstruction).mono hsize)) fun _ _ => ?_
      split <;> (try split) <;> trivial
    · trivial
  · rw [Array.getElem?_eq_getElem hwf.1]
    trivial

end CompCert4Lean.Allocator.Complete
