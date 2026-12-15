import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Allocator.Complete.Errors
import CompCert4Lean.Allocator.Complete.SpillProvenance
import CompCert4Lean.Allocator.Complete.LivenessSound

/-!
# XTL well-formedness

`XWellFormed` collects the index and shape facts that the allocator's later phases need
from an XTL function: the entry and every predecessor name a block, and every instruction
mentions only existing variables and has the shape the emitters expect. The completeness
proofs show it is established by `buildXTL` and preserved by dead-code elimination and
every spill round.
-/

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend.Locations

/-- Every variable index an instruction mentions. -/
def instrVars : XInstruction → List Nat
  | .move source destination | .reload source destination | .spill source destination =>
      [source, destination]
  | .parmove sources destinations integerTemp floatTemp =>
      sources ++ destinations ++ [integerTemp, floatTemp]
  | .op _ arguments destination | .load _ _ arguments destination => destination :: arguments
  | .store _ _ arguments source => source :: arguments
  | .call _ target arguments results => targetUses target ++ arguments ++ results
  | .tailcall _ target arguments => targetUses target ++ arguments
  | .builtin _ arguments result => params_of_builtin_args arguments ++ params_of_builtin_res result
  | .branch _ => []
  | .cond _ arguments _ _ => arguments
  | .jumptable argument _ => [argument]
  | .ret arguments => arguments

/-- Shape facts the emitters rely on. -/
def InstrShape : XInstruction → Prop
  | .parmove sources destinations _ _ => sources.length = destinations.length
  | .op operation arguments _ => twoAddress operation = true → arguments ≠ []
  | _ => True

def InstrWF (bound : Nat) (instruction : XInstruction) : Prop :=
  (∀ value ∈ instrVars instruction, value < bound) ∧ InstrShape instruction

/-- XTL well-formedness: the entry and every predecessor name a block, and every
instruction mentions only existing variables and has the expected shape. -/
def XWellFormed (function : XFunction) : Prop :=
  function.entry < function.blocks.size ∧
    ∀ block ∈ function.blocks.toList,
      (∀ predecessor ∈ block.predecessors, predecessor < function.blocks.size) ∧
      ∀ instruction ∈ block.instructions, InstrWF function.variables.size instruction

theorem InstrWF.mono {small large : Nat} {instruction : XInstruction}
    (h : InstrWF small instruction) (hle : small ≤ large) : InstrWF large instruction :=
  ⟨fun value hvalue => Nat.lt_of_lt_of_le (h.1 value hvalue) hle, h.2⟩

def isSpillCode : XInstruction → Bool
  | .reload .. | .spill .. => true
  | _ => false

/-- No reload or spill instructions: the function is an original XTL function. -/
def NoSpillCode (function : XFunction) : Prop :=
  ∀ block ∈ function.blocks.toList, ∀ instruction ∈ block.instructions, isSpillCode instruction = false

theorem foldl_queue_mem (predecessors pending : List Nat) (queued : IndexSet) :
    ∀ index ∈ (predecessors.foldl (fun (accumulated : List Nat × IndexSet) predecessor =>
      match accumulated with
      | (pending, queued) =>
        if _ : queued.contains predecessor then (pending, queued)
        else (predecessor :: pending, queued.insert predecessor)) (pending, queued)).1,
      index ∈ pending ∨ index ∈ predecessors := by
  induction predecessors generalizing pending queued with
  | nil => intro index h; exact Or.inl h
  | cons head tail ih =>
      intro index h
      simp only [List.foldl_cons] at h
      split at h
      · rcases ih _ _ index h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · rcases ih _ _ index h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (by simp)
          · exact Or.inl h
        · exact Or.inr (by simp [h])

theorem livenessWorklist_ok (function : XFunction)
    (hpred : ∀ block ∈ function.blocks.toList, ∀ predecessor ∈ block.predecessors,
      predecessor < function.blocks.size) :
    ∀ pending queued state hinv, (∀ index ∈ pending, index < function.blocks.size) →
      ∃ result, livenessWorklist function pending queued state hinv = .ok result := by
  intro pending queued state hinv
  induction pending, queued, state, hinv using livenessWorklist.induct (function := function) with
  | case1 => intro _; exact ⟨_, by rw [livenessWorklist]⟩
  | case2 _ _ _ index _ hblock =>
      intro h
      have := h index (by simp)
      rw [Array.getElem?_eq_none_iff] at hblock
      omega
  | case3 queued state hinv index pending block hblock after previous before next hnext queued' hsame ih =>
      intro h
      obtain ⟨result, hresult⟩ := ih fun other hother => h other (by simp [hother])
      refine ⟨result, ?_⟩
      rw [livenessWorklist]
      split
      · rename_i heq; rw [heq] at hblock; cases hblock
      · rename_i block' heq
        rw [heq] at hblock; cases hblock
        rw [dite_eq_left_of_eq_true (eq_true hsame)]; exact hresult
  | case4 queued state hinv index pending block hblock after previous before next hnext queued'
      hsame pending' queued'' hfold ih =>
      intro h
      have hmem := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
      obtain ⟨result, hresult⟩ := ih fun other hother => by
        have := foldl_queue_mem block.predecessors pending queued' other (by rw [hfold]; exact hother)
        rcases this with h' | h'
        · exact h other (by simp [h'])
        · exact hpred block hmem other h'
      refine ⟨result, ?_⟩
      rw [livenessWorklist]
      split
      · rename_i heq; rw [heq] at hblock; cases hblock
      · rename_i block' heq
        rw [heq] at hblock; cases hblock
        rw [dite_eq_right_of_eq_false (eq_false hsame)]
        have hfold' : List.foldl (fun (x : List Nat × IndexSet) predecessor =>
            if x.2.contains predecessor = true then (x.1, x.2)
            else (predecessor :: x.1, x.2.insert predecessor)) (pending, queued') block.predecessors =
            (pending', queued'') := by
          rw [← hfold]; congr 1
        rw [hfold']
        exact hresult

theorem analyzeLiveness_ok (function : XFunction)
    (hpred : ∀ block ∈ function.blocks.toList, ∀ predecessor ∈ block.predecessors,
      predecessor < function.blocks.size) :
    ∃ result, analyzeLiveness function = .ok result := by
  unfold analyzeLiveness
  exact livenessWorklist_ok function hpred _ _ _ _ (by simp)

/-! ## Dead-code elimination preserves well-formedness -/

theorem params_of_builtin_args_cons {A : Type} (argument : builtin_arg A)
    (arguments : List (builtin_arg A)) :
    params_of_builtin_args (argument :: arguments) =
      params_of_builtin_arg argument ++ params_of_builtin_args arguments := rfl

theorem mem_params_of_builtin_args {A : Type} {value : A} :
    ∀ {arguments : List (builtin_arg A)}, value ∈ params_of_builtin_args arguments →
      ∃ argument ∈ arguments, value ∈ params_of_builtin_arg argument
  | [], h => by simp [params_of_builtin_args] at h
  | argument :: arguments, h => by
      have h' : value ∈ params_of_builtin_arg argument ++ params_of_builtin_args arguments := h
      rcases List.mem_append.mp h' with h | h
      · exact ⟨argument, by simp, h⟩
      · obtain ⟨other, hother, hv⟩ := mem_params_of_builtin_args h
        exact ⟨other, by simp [hother], hv⟩

theorem mem_params_of_builtin_args_of {A : Type} {value : A} {argument : builtin_arg A} :
    ∀ {arguments : List (builtin_arg A)}, argument ∈ arguments →
      value ∈ params_of_builtin_arg argument → value ∈ params_of_builtin_args arguments
  | [], h, _ => by simp at h
  | first :: arguments, h, hv => by
      show value ∈ params_of_builtin_arg first ++ params_of_builtin_args arguments
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (mem_params_of_builtin_args_of h hv)

theorem keepDebugArguments_go_subset (keep : builtin_arg Nat → Bool) :
    ∀ (arguments dropped : List (builtin_arg Nat)) argument,
      argument ∈ keepDebugArguments.go keep dropped arguments → argument ∈ arguments
  | [], _, _, h => by simp [keepDebugArguments.go] at h
  | first :: rest, dropped, argument, h => by
      simp only [keepDebugArguments.go] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (keepDebugArguments_go_subset keep rest [] argument h)
      · exact List.mem_cons_of_mem _ (keepDebugArguments_go_subset keep rest _ argument h)

theorem eliminateInstruction_wf (function : XFunction) (bound : Nat) (instruction : XInstruction)
    (after : IndexSet) (hwf : InstrWF bound instruction) (hno : isSpillCode instruction = false) :
    ∀ result ∈ eliminateInstruction function instruction after,
      InstrWF bound result ∧ isSpillCode result = false := by
  intro result hresult
  cases instruction with
  | parmove sources destinations integerTemp floatTemp =>
      simp only [eliminateInstruction] at hresult
      have hpair : ∀ pair ∈ (sources.zip destinations).filter (fun (source, destination) =>
          after.contains destination || fixedStack function source),
          pair.1 < bound ∧ pair.2 < bound := by
        intro pair hpair
        have hzip := (List.mem_filter.mp hpair).1
        exact ⟨hwf.1 _ (by simp [instrVars, List.of_mem_zip hzip |>.1]),
          hwf.1 _ (by simp [instrVars, List.of_mem_zip hzip |>.2])⟩
      split at hresult
      · simp at hresult
      · rename_i heq
        simp only [List.mem_singleton] at hresult
        subst hresult
        have := hpair _ (heq ▸ List.mem_singleton_self _)
        exact ⟨⟨by simp [instrVars, this.1, this.2], trivial⟩, rfl⟩
      · simp only [List.mem_singleton] at hresult
        subst hresult
        refine ⟨⟨fun value hvalue => ?_, by simp [InstrShape]⟩, rfl⟩
        simp only [instrVars, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hvalue
        rcases hvalue with (⟨pair, hp, rfl⟩ | ⟨pair, hp, rfl⟩) | rfl | rfl
        · exact (hpair pair hp).1
        · exact (hpair pair hp).2
        · exact hwf.1 _ (by simp [instrVars])
        · exact hwf.1 _ (by simp [instrVars])
  | builtin external arguments builtinResult =>
      cases external with
      | EF_debug kind text types =>
          simp only [eliminateInstruction, List.mem_singleton] at hresult
          subst hresult
          refine ⟨⟨fun value hvalue => ?_, trivial⟩, rfl⟩
          simp only [instrVars, List.mem_append] at hvalue
          rcases hvalue with hvalue | hvalue
          · obtain ⟨argument, hargument, hv⟩ := mem_params_of_builtin_args hvalue
            exact hwf.1 _ (List.mem_append_left _ (mem_params_of_builtin_args_of
              (keepDebugArguments_go_subset _ _ _ _ hargument) hv))
          · exact hwf.1 _ (List.mem_append_right _ hvalue)
      | _ =>
          simp only [eliminateInstruction, List.mem_singleton] at hresult
          subst hresult; exact ⟨hwf, hno⟩
  | move source destination =>
      simp only [eliminateInstruction] at hresult
      split at hresult
      · simp only [List.mem_singleton] at hresult; subst hresult; exact ⟨hwf, hno⟩
      · simp at hresult
  | op operation arguments destination =>
      simp only [eliminateInstruction] at hresult
      split at hresult
      · simp only [List.mem_singleton] at hresult; subst hresult; exact ⟨hwf, hno⟩
      · simp at hresult
  | load chunk address arguments destination =>
      simp only [eliminateInstruction] at hresult
      split at hresult
      · simp only [List.mem_singleton] at hresult; subst hresult; exact ⟨hwf, hno⟩
      · simp at hresult
  | _ =>
      simp only [eliminateInstruction, List.mem_singleton] at hresult
      subst hresult; exact ⟨hwf, hno⟩

theorem mem_set!_toList {α : Type} (array : Array α) (index : Nat) (value item : α)
    (h : item ∈ (array.set! index value).toList) : item ∈ array.toList ∨ item = value := by
  simp only [Array.set!, Array.toList_setIfInBounds] at h
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem eliminate_foldr_mem (function : XFunction) (instructions : List XInstruction)
    (start : IndexSet) (result : XInstruction)
    (h : result ∈ (instructions.foldr (fun instruction (after, code) =>
      (liveBefore function instruction after,
        eliminateInstruction function instruction after ++ code)) (start, [])).2) :
    ∃ instruction ∈ instructions, ∃ after,
      result ∈ eliminateInstruction function instruction after := by
  induction instructions with
  | nil => simp at h
  | cons first rest ih =>
      simp only [List.foldr_cons, List.mem_append] at h
      rcases h with h | h
      · exact ⟨first, by simp, _, h⟩
      · obtain ⟨instruction, hi, after, ha⟩ := ih h
        exact ⟨instruction, by simp [hi], after, ha⟩

theorem forIn_id_invariant {γ β : Type} (invariant : β → Prop) (f : γ → β → Id (ForInStep β)) :
    ∀ (values : List γ) (init : β), invariant init →
      (∀ value ∈ values, ∀ state, invariant state → invariant (f value state).run.value) →
      invariant (ForIn.forIn values init f).run
  | [], _, hinit, _ => hinit
  | value :: rest, init, hinit, h => by
      rw [List.forIn_cons]
      have hstep := h value (by simp) init hinit
      cases hf : f value init with
      | done result => rw [hf] at hstep; exact hstep
      | yield result =>
          rw [hf] at hstep
          exact forIn_id_invariant invariant f rest result hstep fun other hother =>
            h other (by simp [hother])

/-- Dead-code elimination keeps the function well-formed and free of spill code. -/
theorem eliminateDeadCode_wf (function : XFunction) (liveness : Liveness)
    (hwf : XWellFormed function) (hno : NoSpillCode function) :
    XWellFormed (eliminateDeadCode function liveness).1 ∧
      NoSpillCode (eliminateDeadCode function liveness).1 ∧
      (eliminateDeadCode function liveness).1.variables = function.variables ∧
      (eliminateDeadCode function liveness).1.entry = function.entry ∧
      (eliminateDeadCode function liveness).1.blocks.size = function.blocks.size := by
  let Good (blocks : Array XBlock) : Prop := blocks.size = function.blocks.size ∧
    ∀ block ∈ blocks.toList,
      (∀ predecessor ∈ block.predecessors, predecessor < function.blocks.size) ∧
      ∀ instruction ∈ block.instructions,
        InstrWF function.variables.size instruction ∧ isSpillCode instruction = false
  suffices hgood : Good (eliminateDeadCode function liveness).1.blocks by
    obtain ⟨hsize, hblocks⟩ := hgood
    refine ⟨⟨?_, fun block hblock => ?_⟩, fun block hblock instruction hi => ?_, rfl, rfl, hsize⟩
    · simp only [eliminateDeadCode] at hsize ⊢; rw [hsize]; exact hwf.1
    · simp only [eliminateDeadCode] at hsize hblock ⊢
      rw [hsize]
      exact ⟨(hblocks block hblock).1, fun i hi => ((hblocks block hblock).2 i hi).1⟩
    · exact ((hblocks block hblock).2 instruction hi).2
  unfold eliminateDeadCode
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run_bind, Id.run_pure]
  refine forIn_id_invariant (fun (state : Array XBlock × Nat) => Good state.1) _ _ _ ?_ ?_
  · exact ⟨rfl, fun block hblock => ⟨(hwf.2 block hblock).1, fun i hi =>
      ⟨(hwf.2 block hblock).2 i hi, hno block hblock i hi⟩⟩⟩
  intro index _ state hstate
  obtain ⟨hsize, hblocks⟩ := hstate
  split
  · rename_i block hblock
    have hmem : block ∈ state.1.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
    refine ⟨by simp [hsize], fun other hother => ?_⟩
    rcases mem_set!_toList _ _ _ _ hother with hother | rfl
    · exact hblocks other hother
    · refine ⟨(hblocks block hmem).1, fun instruction hi => ?_⟩
      obtain ⟨original, horiginal, after, hafter⟩ := eliminate_foldr_mem function _ _ _ hi
      have := (hblocks block hmem).2 original horiginal
      exact eliminateInstruction_wf function _ original after this.1 this.2 instruction hafter
  · exact ⟨hsize, hblocks⟩

/-- Any instruction property kept by `eliminateInstruction` holds after dead-code
elimination. -/
theorem eliminateDeadCode_preserves (function : XFunction) (liveness : Liveness)
    (P : XInstruction → Prop)
    (hP : ∀ instruction after, P instruction →
      ∀ result ∈ eliminateInstruction function instruction after, P result)
    (h : ∀ block ∈ function.blocks.toList, ∀ instruction ∈ block.instructions, P instruction) :
    ∀ block ∈ (eliminateDeadCode function liveness).1.blocks.toList,
      ∀ instruction ∈ block.instructions, P instruction := by
  unfold eliminateDeadCode
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run_bind, Id.run_pure]
  refine forIn_id_invariant (fun (state : Array XBlock × Nat) =>
    ∀ block ∈ state.1.toList, ∀ instruction ∈ block.instructions, P instruction) _ _ _ h ?_
  intro index _ state hstate
  split
  · rename_i block hblock
    have hmem : block ∈ state.1.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hblock)
    intro other hother
    rcases mem_set!_toList _ _ _ _ hother with hother | rfl
    · exact hstate other hother
    · intro instruction hi
      obtain ⟨original, horiginal, after, hafter⟩ := eliminate_foldr_mem function _ _ _ hi
      exact hP original after (hstate block hmem original horiginal) instruction hafter
  · exact hstate

open Provenance in
/-- Dead-code elimination keeps the original function spill-ready. -/
theorem eliminateDeadCode_spillReady (function : XFunction) (liveness : Liveness)
    (h : SpillReady function) : SpillReady (eliminateDeadCode function liveness).1 := by
  have hvars : (eliminateDeadCode function liveness).1.variables = function.variables := rfl
  have hgood : ∀ x, GoodOrig (eliminateDeadCode function liveness).1 x ↔ GoodOrig function x := by
    intro x; simp only [GoodOrig, variableInfo, hvars]
  intro block hblock instruction hi
  refine eliminateDeadCode_preserves function liveness (OrigReady (eliminateDeadCode function liveness).1)
    ?_ ?_ block hblock instruction hi
  · intro original after hready result hresult
    refine ⟨fun x hx => ?_, fun op args res hres htwo => ?_⟩
    · cases original with
      | parmove sources destinations integerTemp floatTemp =>
          simp only [eliminateInstruction] at hresult
          split at hresult
          · simp at hresult
          · simp only [List.mem_singleton] at hresult; subst hresult; simp [registerTemps] at hx
          · simp only [List.mem_singleton] at hresult; subst hresult
            exact hready.1 x (by simpa [registerTemps] using hx)
      | builtin external arguments builtinResult =>
          cases external <;> simp only [eliminateInstruction, List.mem_singleton] at hresult <;>
            subst hresult <;> first | (simp [registerTemps] at hx) | exact hready.1 x hx
      | move | op | load =>
          simp only [eliminateInstruction] at hresult
          split at hresult
          · simp only [List.mem_singleton] at hresult; subst hresult; exact hready.1 x hx
          · simp at hresult
      | _ =>
          simp only [eliminateInstruction, List.mem_singleton] at hresult
          subst hresult; exact hready.1 x hx
    · subst hres
      cases original with
      | op op' args' res' =>
          simp only [eliminateInstruction] at hresult
          split at hresult
          · simp only [List.mem_singleton] at hresult
            exact hready.2 op args res hresult.symm htwo
          · simp at hresult
      | parmove =>
          simp only [eliminateInstruction] at hresult
          split at hresult <;> simp at hresult
      | builtin external =>
          cases external <;> simp [eliminateInstruction] at hresult
      | move | load =>
          simp only [eliminateInstruction] at hresult
          split at hresult <;> simp at hresult
      | _ => simp [eliminateInstruction] at hresult
  · intro block hblock instruction hi
    exact ⟨fun x hx => (hgood x).mpr (h block hblock instruction hi |>.1 x hx),
      fun op args res hres htwo => (hgood res).mpr (h block hblock instruction hi |>.2 op args res hres htwo)⟩

namespace LTLReady

/-- Shape facts the LTL emitter's semantic checks rely on, relative to a variable table: the
parallel-move temporaries are unfixed variables of the integer and float classes that are not
operands, and a two-address result is its first operand or absent from the rest. -/
def InsShapeIn (vars : Array Variable) : XInstruction → Prop
  | .parmove sources destinations integerTemp floatTemp =>
      integerTemp < vars.size ∧ floatTemp < vars.size ∧
        integerTemp ∉ sources ++ destinations ∧ floatTemp ∉ sources ++ destinations ∧
        (vars[integerTemp]?.getD { type := .Tint }).fixed = none ∧
        registerClass (vars[integerTemp]?.getD { type := .Tint }).type = 0 ∧
        (vars[floatTemp]?.getD { type := .Tint }).fixed = none ∧
        registerClass (vars[floatTemp]?.getD { type := .Tint }).type = 1
  | .op operation (source :: rest) result =>
      twoAddress operation = true → source = result ∨ result ∉ rest
  | _ => True

def EmitShape (f : XFunction) : Prop :=
  ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsShapeIn f.variables instruction

theorem mem_zip_filter_fst {α β : Type} {p : α × β → Bool} {xs : List α} {ys : List β} {x : α}
    (h : x ∈ ((xs.zip ys).filter p).map Prod.fst) : x ∈ xs := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip (List.mem_filter.1 hab).1).1

theorem mem_zip_filter_snd {α β : Type} {p : α × β → Bool} {xs : List α} {ys : List β} {y : β}
    (h : y ∈ ((xs.zip ys).filter p).map Prod.snd) : y ∈ ys := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip (List.mem_filter.1 hab).1).2

/-- Dead-code elimination keeps the emitter's shape facts. -/
theorem eliminateDeadCode_emitShape (function : XFunction) (liveness : Liveness)
    (h : EmitShape function) : EmitShape (eliminateDeadCode function liveness).1 := by
  have hvars : (eliminateDeadCode function liveness).1.variables = function.variables := rfl
  intro block hblock instruction hi
  rw [hvars]
  refine eliminateDeadCode_preserves function liveness (InsShapeIn function.variables)
    ?_ h block hblock instruction hi
  intro original after hshape result hresult
  cases original with
  | parmove sources destinations integerTemp floatTemp =>
      simp only [eliminateInstruction] at hresult
      split at hresult
      · simp at hresult
      · simp only [List.mem_singleton] at hresult; subst hresult; trivial
      · simp only [List.mem_singleton] at hresult; subst hresult
        obtain ⟨h1, h2, h3, h4, h5⟩ := hshape
        refine ⟨h1, h2, fun hmem => h3 ?_, fun hmem => h4 ?_, h5⟩
        · rcases List.mem_append.1 hmem with hmem | hmem
          · exact List.mem_append_left _ (mem_zip_filter_fst hmem)
          · exact List.mem_append_right _ (mem_zip_filter_snd hmem)
        · rcases List.mem_append.1 hmem with hmem | hmem
          · exact List.mem_append_left _ (mem_zip_filter_fst hmem)
          · exact List.mem_append_right _ (mem_zip_filter_snd hmem)
  | builtin external =>
      cases external <;> simp only [eliminateInstruction, List.mem_singleton] at hresult <;>
        subst hresult <;> trivial
  | move | op | load =>
      simp only [eliminateInstruction] at hresult
      split at hresult
      · simp only [List.mem_singleton] at hresult; subst hresult; exact hshape
      · simp at hresult
  | _ =>
      simp only [eliminateInstruction, List.mem_singleton] at hresult
      subst hresult; exact hshape

end LTLReady

end CompCert4Lean.Allocator.Complete
