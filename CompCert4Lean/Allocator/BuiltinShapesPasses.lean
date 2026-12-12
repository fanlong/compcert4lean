import CompCert4Lean.Allocator.BuiltinReadiness
import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.Constprop
import CompCert4Lean.Backend.CSE
import CompCert4Lean.Backend.Deadcode
import CompCert4Lean.Backend.RTLSupportedOpsPreserve
import CompCert4Lean.Backend.SelectionSupportedOps

/-!
# The RTL passes keep builtin shapes ready

`BuiltinReadiness.ShapesReady` mentions only the builtin, its operand shapes
and the function's signature, so passes that keep a builtin, drop it, or
rewrite it into another instruction keep it. Constprop also strengthens
builtin operands (`builtin_strength_reduction`), but it keeps a rewritten
operand only when it meets Selection's constraint for that position
(`builtin_arg_ok`), and every operand that does so has the shape the
constraint asks for (P5).
-/

namespace CompCert4Lean.Allocator.BuiltinShapesPasses

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.X86.Op
open CompCert4Lean.Allocator.BridgeAllocation
open CompCert4Lean.Allocator.BuiltinReadiness

private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-- Every builtin `i` is, satisfies `P`. -/
def BuiltinIn (P : external_function → List (builtin_arg Reg) → builtin_res Reg → Prop)
    (i : instruction) : Prop :=
  ∀ ef args res s, i = .Ibuiltin ef args res s → P ef args res

/-- The shape facts `ShapesReady` asks of one builtin, for a function with
variadic flag `v`. -/
def Ready (v : Bool) (ef : external_function) (args : List (builtin_arg Reg))
    (res : builtin_res Reg) : Prop :=
  ShapeReady v ef args res = true ∧ SigReady ef = true

theorem shapesReady_iff (f : RTLFun) :
    ShapesReady f ↔ ∀ pc i, PTree.get pc f.fn_code = some i →
      BuiltinIn (Ready f.fn_sig.sig_cc.cc_vararg.isSome) i := by
  constructor
  · intro h pc i hi ef args res s he
    subst he; exact h pc ef args res s hi
  · intro h pc ef args res s hi
    exact h pc _ hi ef args res s rfl

theorem transf_function_ready (tr : node → instruction → instruction) (f : RTLFun)
    (htr : ∀ pc i, PTree.get pc f.fn_code = some i →
      BuiltinIn (Ready f.fn_sig.sig_cc.cc_vararg.isSome) i →
      BuiltinIn (Ready f.fn_sig.sig_cc.cc_vararg.isSome) (tr pc i))
    (h : ShapesReady f) : ShapesReady (RTL.transf_function tr f) := by
  rw [shapesReady_iff] at h ⊢
  intro pc i' hi'
  have hi' := (CompCert4Lean.Backend.RTLtyping.get_transf tr f pc).symm.trans hi'
  cases hi : PTree.get pc f.fn_code with
  | none => simp [hi] at hi'
  | some i =>
      simp only [hi, Option.map_some, Option.some.injEq] at hi'
      subst hi'
      exact htr pc i hi (h pc i hi)

/-! ## Constprop's operand strengthening (P5) -/

theorem shapeOK_reduction (cfg ae) (c : builtin_arg_constraint) (a : builtin_arg Reg)
    (h : shapeOK c a = true) :
    shapeOK c (Constprop.builtin_arg_strength_reduction cfg ae a c) = true := by
  unfold Constprop.builtin_arg_strength_reduction
  dsimp only
  split
  · rename_i hok
    cases c with
    | OK_all | OK_const => rfl
    | OK_default =>
        cases a <;> simp [shapeOK, isBA] at h
        simp only [Constprop.builtin_arg_reduction] at hok ⊢
        split <;> (try split) <;> simp_all [builtin_arg_ok, builtin_arg_ok_1, shapeOK, isBA]
    | OK_addrstack | OK_addressing =>
        cases a with
        | BA r =>
            simp only [Constprop.builtin_arg_reduction] at hok ⊢
            split <;> (try split) <;> simp_all [builtin_arg_ok, builtin_arg_ok_1, shapeOK, addrShape0]
        | BA_addptr a1 a2 =>
            simp only [Constprop.builtin_arg_reduction] at hok ⊢
            revert hok
            generalize Constprop.builtin_arg_reduction cfg ae a1 = b1
            generalize Constprop.builtin_arg_reduction cfg ae a2 = b2
            intro hok
            cases b1 <;> cases b2 <;> simp_all [builtin_arg_ok, builtin_arg_ok_1, shapeOK, addrShape0]
        | _ => simp_all [Constprop.builtin_arg_reduction, shapeOK, addrShape0]
  · exact h

theorem shapesOK_reduction (cfg ae) :
    ∀ (al : List (builtin_arg Reg)) (cl : List builtin_arg_constraint), shapesOK cl al = true →
      shapesOK cl (Constprop.builtin_args_strength_reduction cfg ae al cl) = true
  | [], _, _ => rfl
  | a :: al, cl, h => by
      simp only [shapesOK, Constprop.builtin_args_strength_reduction, Bool.and_eq_true] at h ⊢
      exact ⟨shapeOK_reduction cfg ae _ a h.1, shapesOK_reduction cfg ae al cl.tail h.2⟩

theorem length_reduction (cfg ae) :
    ∀ (al : List (builtin_arg Reg)) (cl : List builtin_arg_constraint),
      (Constprop.builtin_args_strength_reduction cfg ae al cl).length = al.length
  | [], _ => rfl
  | _ :: al, cl => by
      simp [Constprop.builtin_args_strength_reduction, length_reduction cfg ae al cl.tail]

theorem isEmpty_reduction (cfg ae) (al : List (builtin_arg Reg)) (cl : List builtin_arg_constraint) :
    (Constprop.builtin_args_strength_reduction cfg ae al cl).isEmpty = al.isEmpty := by
  cases al <;> rfl

theorem allBA_reduction (cfg ae) :
    ∀ (al : List (builtin_arg Reg)), al.all isBA = true →
      shapesOK [] al = true →
      (Constprop.builtin_args_strength_reduction cfg ae al []).all isBA = true
  | [], _, _ => rfl
  | a :: al, h, hs => by
      simp only [shapesOK, List.all_cons, Constprop.builtin_args_strength_reduction,
        Bool.and_eq_true] at h hs ⊢
      have := shapeOK_reduction cfg ae _ a hs.1
      exact ⟨by simpa [shapeOK] using this, allBA_reduction cfg ae al h.2 (by simpa using hs.2)⟩

theorem shape_bsr (cfg ae) (v : Bool) (ef : external_function) (args : List (builtin_arg Reg))
    (res : builtin_res Reg) (h : ShapeReady v ef args res = true) :
    ShapeReady v ef (Constprop.builtin_strength_reduction cfg ae ef args) res = true := by
  cases ef with
  | EF_debug _ _ _ => simpa [ShapeReady, needsShapes] using h
  | EF_annot _ _ _ | EF_inline_asm _ _ _ => simpa [ShapeReady, needsShapes] using h
  | EF_external _ _ | EF_runtime _ _ | EF_malloc | EF_free => simp [ShapeReady] at h
  | EF_builtin name sg =>
      simp only [ShapeReady, needsShapes, Constprop.builtin_strength_reduction, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, length_reduction] at h ⊢
      obtain ⟨⟨hr, hs⟩, hm⟩ := h
      refine ⟨⟨hr, shapesOK_reduction cfg ae _ _ hs⟩, ?_⟩
      simp only [CompCert4Lean.X86.Machregs.builtin_constraints] at hs ⊢
      by_cases hv : stringEqual name "__builtin_va_start" = true
      · simp only [hv, ite_true, Bool.and_eq_true] at hm ⊢
        exact ⟨⟨hm.1.1, allBA_reduction cfg ae _ hm.1.2 hs⟩, hm.2⟩
      · simp only [hv, ite_false, Bool.false_eq_true] at hm ⊢
        unfold inlineShape at hm ⊢
        simp only [Bool.and_eq_true, length_reduction, isEmpty_reduction] at hm ⊢
        exact ⟨allBA_reduction cfg ae _ hm.1 hs, hm.2⟩
  | EF_annot_val _ _ _ =>
      simp only [ShapeReady, needsShapes, Constprop.builtin_strength_reduction, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, length_reduction] at h ⊢
      obtain ⟨⟨hr, hs⟩, hm⟩ := h
      refine ⟨⟨hr, shapesOK_reduction cfg ae _ _ hs⟩, ?_⟩
      simp only [CompCert4Lean.X86.Machregs.builtin_constraints] at hs ⊢
      exact ⟨⟨hm.1.1, allBA_reduction cfg ae _ hm.1.2 hs⟩, hm.2⟩
  | EF_memcpy _ _ | EF_vload _ | EF_vstore _ =>
      simp only [ShapeReady, needsShapes, Constprop.builtin_strength_reduction, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, length_reduction] at h ⊢
      obtain ⟨⟨hr, hs⟩, hm⟩ := h
      exact ⟨⟨hr, shapesOK_reduction cfg ae _ _ hs⟩, hm⟩

/-! ## Constprop -/

theorem constprop_instr_ready
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg f an rm pc) (v : Bool) (i : instruction) (h : BuiltinIn (Ready v) i) :
    BuiltinIn (Ready v) (Constprop.transf_instr cfg f an rm pc i) := by
  unfold Constprop.transf_instr
  split
  · exact h
  · rename_i ae am _
    intro ef' a' r' s' he
    cases i with
    | Ibuiltin ef args res s =>
        have hr := h ef args res s rfl
        dsimp only at he
        repeat' split at he
        all_goals first
          | (cases he; done)
          | (cases he; exact ⟨shape_bsr _ _ _ _ _ _ hr.1, hr.2⟩)
    | Iop op args res s =>
        dsimp only at he
        split at he
        · cases he
        · revert he
          cases CompCert4Lean.X86.ConstpropOp.op_strength_reduction cfg op args (ValueAnalysis.aregs ae args)
          intro he; cases he
    | Iload chunk addr args dst s =>
        dsimp only at he
        split at he
        · cases he
        · revert he
          cases CompCert4Lean.X86.ConstpropOp.addr_strength_reduction addr args (ValueAnalysis.aregs ae args)
          intro he; cases he
    | Istore chunk addr args src s =>
        dsimp only at he
        revert he
        cases CompCert4Lean.X86.ConstpropOp.addr_strength_reduction addr args (ValueAnalysis.aregs ae args)
        intro he; cases he
    | Icond cond args s1 s2 =>
        dsimp only at he
        split at he
        · split at he <;> cases he
        · revert he
          cases CompCert4Lean.X86.ConstpropOp.cond_strength_reduction cond args (ValueAnalysis.aregs ae args)
          intro he; cases he
    | _ =>
        dsimp only at he
        repeat' split at he
        all_goals cases he

theorem constprop_function_ready
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg rm hs) (f : RTLFun) (h : ShapesReady f) :
    ShapesReady (Constprop.transf_function cfg rm hs f) := by
  have : Constprop.transf_function cfg rm hs f =
      RTL.transf_function (Constprop.transf_instr_checked cfg f
        (ValueAnalysis.analyze cfg rm f) rm hs (Constprop.type_env cfg f)) f := rfl
  rw [this]
  refine transf_function_ready _ f (fun pc i _ hi => ?_) h
  unfold Constprop.transf_instr_checked
  dsimp only
  split
  · exact constprop_instr_ready cfg f _ rm pc _ i hi
  · exact hi

/-! ## Programs -/

/-- Every internal function of `p` has ready builtin shapes. -/
def ShapesReadyProgram (p : RTL.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → ShapesReady f

theorem transform_program_internal (tf : RTLFun → RTLFun) (p : RTL.program) :
    ∀ i f', (i, Gfun (Internal f')) ∈ (transform_program (transf_fundef tf) p).prog_defs →
      ∃ f, (i, Gfun (Internal f)) ∈ p.prog_defs ∧ f' = tf f := by
  intro i f' hin
  obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
  cases gd with
  | Gfun fd0 =>
      cases fd0 with
      | Internal f0 => cases heq; exact ⟨f0, hin', rfl⟩
      | External ef => cases heq
  | Gvar v => cases heq

theorem transform_program_ready (tf : RTLFun → RTLFun)
    (htf : ∀ f, ShapesReady f → ShapesReady (tf f)) (p : RTL.program)
    (h : ShapesReadyProgram p) : ShapesReadyProgram (transform_program (transf_fundef tf) p) := by
  intro i f' hin
  obtain ⟨f, hf, rfl⟩ := transform_program_internal tf p i f' hin
  exact htf f (h i f hf)

theorem transform_partial_program_ready (tf : RTLFun → CompCert4Lean.Common.Errors.res RTLFun)
    (htf : ∀ f f', tf f = .OK f' → ShapesReady f → ShapesReady f') (p p' : RTL.program)
    (ht : transform_partial_program (transf_partial_fundef tf) p = .OK p')
    (h : ShapesReadyProgram p) : ShapesReadyProgram p' := by
  intro i f' hin
  obtain ⟨f, hf, hff⟩ :=
    CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal tf p p' ht i f' hin
  exact htf f f' hff (h i f hf)

theorem constprop_program_ready
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg) (p : RTL.program) (h : ShapesReadyProgram p) :
    ShapesReadyProgram (Constprop.transf_program cfg p) :=
  transform_program_ready _ (fun f hf => constprop_function_ready cfg _ _ f hf) p h

/-! ## CSE and Deadcode: builtins are kept or replaced by other instructions -/

theorem cse_instr_ready (dm n) (v : Bool) (i : instruction) (h : BuiltinIn (Ready v) i) :
    BuiltinIn (Ready v) (CSE.transf_instr dm n i) := by
  intro ef' a' r' s' he
  cases i with
  | Ibuiltin ef args res s =>
      unfold CSE.transf_instr at he
      repeat' (first | (dsimp only at he) | split at he)
      all_goals first | (cases he; done) | exact h _ _ _ _ he
  | _ =>
      unfold CSE.transf_instr at he
      repeat' (first | (dsimp only at he) | split at he)
      all_goals first | (cases he; done) | exact h _ _ _ _ he

theorem cse_program_ready
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg) (p p' : RTL.program) (ht : CSE.transf_program cfg p = .OK p')
    (h : ShapesReadyProgram p) : ShapesReadyProgram p' := by
  refine transform_partial_program_ready _ ?_ p p' ht h
  intro f f' hf hok
  unfold CSE.transf_function at hf
  dsimp only at hf
  split at hf
  · cases hf
  · rename_i approxs _
    cases hf
    rw [shapesReady_iff] at hok ⊢
    intro pc i' hi'
    have hmap := @PTree.gmap instruction instruction
      (fun pc instr => CSE.transf_instr (prog_defmap p) (PMap.get pc approxs) instr)
      (show positive from pc) f.fn_code
    change PTree.get pc (PTree.map _ f.fn_code) = _ at hi'
    rw [hmap] at hi'
    cases hget : PTree.get pc f.fn_code with
    | none => rw [hget] at hi'; cases hi'
    | some i =>
        rw [hget] at hi'
        simp only [Option.map, Option.some.injEq] at hi'
        subst hi'
        exact cse_instr_ready _ _ _ i (hok pc i hget)

theorem deadcode_program_ready
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg) (p p' : RTL.program) (ht : Deadcode.transf_program cfg p = .OK p')
    (h : ShapesReadyProgram p) : ShapesReadyProgram p' := by
  refine transform_partial_program_ready _ ?_ p p' ht h
  intro f f' hf hok
  unfold Deadcode.transf_function at hf
  dsimp only at hf
  split at hf
  · rename_i an _
    cases hf
    refine transf_function_ready _ f (fun pc i _ hi => ?_) hok
    intro ef' a' r' s' he
    simp only [Deadcode.transf_instr] at he
    repeat' (first | (dsimp only at he) | split at he)
    all_goals first | (cases he; done) | exact hi _ _ _ _ he
  · cases hf

/-! ## Tailcall, Renumber and Unusedglob -/

theorem tailcall_program_ready (cfg) (p : RTL.program) (h : ShapesReadyProgram p) :
    ShapesReadyProgram (Tailcall.transf_program cfg p) := by
  refine transform_program_ready _ (fun f hf => ?_) p h
  unfold Tailcall.transf_function
  split
  · refine transf_function_ready _ f (fun pc i _ hi => ?_) hf
    intro ef' a' r' s' he
    cases i with
    | Icall sig ros args res s =>
        simp only [Tailcall.transf_instr] at he
        split at he <;> cases he
    | _ => exact hi _ _ _ _ he
  · exact hf

theorem renumber_program_ready (p : RTL.program) (h : ShapesReadyProgram p) :
    ShapesReadyProgram (Renumber.transf_program p) := by
  refine transform_program_ready _ (fun f hf => ?_) p h
  intro pc' ef args res s' hi'
  obtain ⟨pc, i, hi, _, he⟩ :=
    CompCert4Lean.Backend.RTLtyping.renum_cfg_origin _ f.fn_code pc' _ hi'
  cases i <;> simp only [Renumber.renum_instr] at he <;> try cases he
  exact hf pc _ _ _ _ hi

theorem unusedglob_program_ready (p p' : RTL.program) (h : ShapesReadyProgram p)
    (ht : Unusedglob.transform_program p = .OK p') : ShapesReadyProgram p' := by
  unfold Unusedglob.transform_program at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
      intro i f hm
      rcases CompCert4Lean.Backend.RTLtyping.filter_globdefs_mem _ [] _ _ hm with h' | h'
      · cases h'
      · exact h i f (List.mem_reverse.mp h')
    · cases ht

end CompCert4Lean.Allocator.BuiltinShapesPasses