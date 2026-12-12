import CompCert4Lean.Allocator.NoAny32Pipeline
import CompCert4Lean.Allocator.ColorabilityProof
import CompCert4Lean.Allocator.Allocator
import CompCert4Lean.Allocator.BuiltinFitsStrict

/-!
# Builtins other than inline assembly fit in the register file

`builtinFits` asks that every builtin other than an annotation or debug builtin has
`max (argument registers) (result registers) + |destroyed ∩ pool| ≤ |pool|` in each
class. The builtins that reach allocation are those `BuiltinReadiness.ShapesReady` admits:
`memcpy`, volatile loads and stores, `va_start`, the inline builtins of the bridge table,
`annot_val`, annotations, debug builtins and inline assembly. Each of the ones other than
inline assembly has at most three operands, each operand at most one register (Selection's
operand constraints and `shapesOK`), at most one result register and at most three
destroyed registers, so it needs at most six registers; every admissible reservation leaves
nine integer and sixteen float registers (`builtin_fits_of_shapes`).

Inline assembly is not bounded this way: its operand count and clobber list come from
the source. `inlineAsmFits` is the inline assembly part of `builtinFits` (what `asmFits`
checked before it was widened), and `builtinFits_of_ready` reduces `builtinFits` to it.
`pipeline_builtinFits` states this for every function reaching allocation.
-/

namespace CompCert4Lean.Allocator.BuiltinFitsPipeline

open CompCert4Lean
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator
open CompCert4Lean.Allocator.BuiltinReadiness
open CompCert4Lean.Allocator.Colorability (reservedAdmissible)
open CompCert4Lean.Allocator.AsmgenReady (InternalIn)

/-! ## Counting -/

theorem length_eraseDups_le {α : Type} [BEq α] : ∀ l : List α, l.eraseDups.length ≤ l.length
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: l => by
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have := length_eraseDups_le (l.filter fun b => !b == a)
      have := List.length_filter_le (fun b => !b == a) l
      omega
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) l
  omega

theorem classDemand_le (types : RTLtyping.regenv) (c : Nat) (regs : List Registers.reg) :
    classDemand types c regs ≤ regs.length :=
  Nat.le_trans (length_eraseDups_le _) (List.length_filter_le _ _)

theorem clobbered_le (context : AllocationContext) (c : Nat) (hc : c ≠ 2) (d : List mreg) :
    ((registerPool context c).filter fun r => d.any (regEqual r)).length ≤ d.length := by
  have hnd : (registerPool context c).Nodup := by
    have := Colorability.selectPool_nodup context c
    simpa [Colorability.selectPool, hc] using this
  refine List.Nodup.length_le_of_subset (hnd.filter _) ?_
  intro r hr
  obtain ⟨y, hy, hry⟩ := List.any_eq_true.mp (List.mem_filter.mp hr).2
  rw [(Colorability.regEqual_iff r y).mp hry]
  exact hy

theorem unpinned_pinned_length :
    ∀ (regs : List Registers.reg) (cs : List (Option mreg)),
      (unpinnedRegisters regs cs).length + (pinnedRegisters regs cs).length ≤ regs.length
  | [], [] => by simp [unpinnedRegisters, pinnedRegisters]
  | [], _ :: _ => by simp [unpinnedRegisters, pinnedRegisters]
  | _ :: _, [] => by simp [unpinnedRegisters, pinnedRegisters]
  | _ :: rs, none :: cs => by
      have := unpinned_pinned_length rs cs
      simp only [unpinnedRegisters, pinnedRegisters, Option.toList_none, List.nil_append,
        List.length_cons]
      omega
  | _ :: rs, some _ :: cs => by
      have := unpinned_pinned_length rs cs
      simp only [unpinnedRegisters, pinnedRegisters, Option.toList_some, List.cons_append,
        List.nil_append, List.length_cons]
      omega

/-- A class's operand demand is at most the number of operands. -/
theorem operandDemand_le (context : AllocationContext) (types : RTLtyping.regenv) (c : Nat)
    (hc : c ≠ 2) (regs : List Registers.reg) (cs : List (Option mreg)) :
    operandDemand context types c regs cs ≤ regs.length := by
  have h1 := classDemand_le types c (unpinnedRegisters regs cs)
  have h2 := clobbered_le context c hc (pinnedRegisters regs cs)
  have h3 := unpinned_pinned_length regs cs
  unfold operandDemand
  omega

theorem pool_length (context : AllocationContext) (hres : reservedAdmissible context) (c : Nat)
    (hc : c = 0 ∨ c = 1) : 9 ≤ (registerPool context c).length := by
  have h := Colorability.registerPool_length_of_reservedWellFormed context hres
  rcases hc with rfl | rfl
  · simpa [Colorability.selectPool] using h.1
  · have := h.2
    simp [Colorability.selectPool] at this
    omega

/-! ## Operand counts of ready builtins -/

theorem params_arg_le {A : Type} {c : builtin_arg_constraint} {a : builtin_arg A}
    (hc : c ≠ .OK_all ∧ c ≠ .OK_const) (h : shapeOK c a = true) :
    (params_of_builtin_arg a).length ≤ 1 := by
  cases c with
  | OK_all => exact absurd rfl hc.1
  | OK_const => exact absurd rfl hc.2
  | OK_default =>
      cases a <;> simp_all [shapeOK, isBA, params_of_builtin_arg]
  | OK_addressing | OK_addrstack =>
      simp only [shapeOK] at h
      unfold addrShape0 at h
      split at h <;> simp_all [params_of_builtin_arg]

theorem params_args_le {A : Type} :
    ∀ (cl : List builtin_arg_constraint) (args : List (builtin_arg A)),
      (∀ c ∈ cl, c ≠ .OK_all ∧ c ≠ .OK_const) → shapesOK cl args = true →
      (params_of_builtin_args args).length ≤ args.length
  | _, [], _, _ => by simp [params_of_builtin_args]
  | cl, a :: al, hcl, h => by
      simp only [shapesOK, Bool.and_eq_true] at h
      have hhead : cl.headD .OK_default ≠ .OK_all ∧ cl.headD .OK_default ≠ .OK_const := by
        cases cl with
        | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
        | cons c _ => exact hcl c (List.mem_cons_self ..)
      have ha := params_arg_le hhead h.1
      have hl := params_args_le cl.tail al
        (fun c hc => hcl c (List.mem_of_mem_tail hc)) h.2
      simp only [params_of_builtin_args, List.foldr_cons, List.length_append,
        List.length_cons] at hl ⊢
      omega

theorem params_res_le {res : builtin_res Registers.reg}
    (h : BridgeAllocation.simpleRes res = true) : (params_of_builtin_res res).length ≤ 1 := by
  cases res <;> simp_all [BridgeAllocation.simpleRes, params_of_builtin_res]

theorem inlineShape_length {A : Type} {name} {args : List (builtin_arg A)} {res}
    (h : inlineShape name args res = true) : args.length ≤ 3 := by
  simp only [inlineShape, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff_length_eq_zero] at h
  omega

/-- A ready builtin other than an annotation, a debug builtin or inline assembly has at most
three operand registers, one result register and three destroyed registers. -/
theorem ready_bounds {v : Bool} {ef : external_function} {args : List (builtin_arg Registers.reg)}
    {res : builtin_res Registers.reg} (h : ShapeReady v ef args res = true)
    (hn : builtinNeedsRegisters ef = true) (ha : ∀ t sg cl, ef ≠ .EF_inline_asm t sg cl) :
    (params_of_builtin_args args).length ≤ 3 ∧ (params_of_builtin_res res).length ≤ 1 ∧
      (destroyed_by_builtin ef).length ≤ 3 := by
  unfold ShapeReady at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hr, hs⟩, hm⟩ := h
  refine ⟨?_, params_res_le hr, ?_⟩
  · have hshapes : shapesOK (builtin_constraints ef) args = true := by
      cases ef <;> simp_all [needsShapes, builtinNeedsRegisters]
    have hcl : ∀ c ∈ builtin_constraints ef, c ≠ .OK_all ∧ c ≠ .OK_const := by
      cases ef <;> simp_all [builtin_constraints, builtinNeedsRegisters]
    have hp := params_args_le _ args hcl hshapes
    have hlen : args.length ≤ 3 := by
      cases ef with
      | EF_memcpy _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hm; omega
      | EF_vload _ => simp only [Bool.and_eq_true, beq_iff_eq] at hm; omega
      | EF_vstore _ => simp only [Bool.and_eq_true, beq_iff_eq] at hm; omega
      | EF_builtin name _ =>
          dsimp only at hm
          split at hm
          · simp only [Bool.and_eq_true, beq_iff_eq] at hm; omega
          · exact inlineShape_length hm
      | EF_annot_val _ _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hm; omega
      | EF_inline_asm t sg cl => exact absurd rfl (ha t sg cl)
      | EF_annot _ _ _ => simp [builtinNeedsRegisters] at hn
      | EF_debug _ _ _ => simp [builtinNeedsRegisters] at hn
      | EF_external _ _ => simp at hm
      | EF_runtime _ _ => simp at hm
      | EF_malloc => simp at hm
      | EF_free => simp at hm
    omega
  · unfold destroyed_by_builtin
    split
    all_goals first | exact absurd rfl (ha _ _ _) | skip
    all_goals (repeat' split) <;> simp

/-! ## `builtinFits` -/

/-- The inline assembly part of `builtinFitsStrict`: every inline assembly statement fits in
each class, counting every unreserved register it clobbers (`strictClobbered`, which includes
`FP0` for an `"ST0"` clobber). -/
def inlineAsmFits (context : AllocationContext) (types : RTLtyping.regenv)
    (function : RTL.function) : Bool :=
  (PTree.elements function.fn_code).all fun
    | (_, .Ibuiltin (.EF_inline_asm t sg cl) arguments result _) =>
        BuiltinFitsStrict.builtinFitsStrictAt context types (.EF_inline_asm t sg cl) arguments result
    | _ => true

/-- **Ready builtins fit in the strict sense, except possibly inline assembly.** -/
theorem builtinFitsStrict_of_ready (context : AllocationContext) (hres : reservedAdmissible context)
    (types : RTLtyping.regenv) (f : RTL.function) (hshapes : ShapesReady f)
    (hasm : inlineAsmFits context types f = true) :
    BuiltinFitsStrict.builtinFitsStrict context types f = true := by
  unfold BuiltinFitsStrict.builtinFitsStrict
  rw [List.all_eq_true]
  rintro ⟨node, i⟩ hmem
  have hget : PTree.get node f.fn_code = some i :=
    PTree.elements_complete_proof f.fn_code node i hmem
  cases i with
  | Ibuiltin ef args res s =>
      dsimp only
      by_cases hia : ∃ t sg cl, ef = .EF_inline_asm t sg cl
      · obtain ⟨t, sg, cl, rfl⟩ := hia
        exact List.all_eq_true.mp hasm _ hmem
      · have ha : ∀ t sg cl, ef ≠ .EF_inline_asm t sg cl := fun t sg cl he =>
          hia ⟨t, sg, cl, he⟩
        unfold BuiltinFitsStrict.builtinFitsStrictAt
        cases hn : builtinNeedsRegisters ef
        · rfl
        · simp only [Bool.not_true, Bool.false_or, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true, decide_eq_true_eq]
          obtain ⟨hpa, hpr, hd⟩ := ready_bounds (hshapes node ef args res s hget).1 hn ha
          have key : ∀ c, c = 0 ∨ c = 1 → BuiltinFitsStrict.strictDemand context types c args res
              (builtinConstraints ef) (destroyed_by_builtin ef) ≤ (registerPool context c).length := by
            intro c hc'
            have hcne : c ≠ 2 := by omega
            have hpool := pool_length context hres c hc'
            have hcl := BuiltinFitsStrict.strictClobbered_le context c (destroyed_by_builtin ef)
            have h1 := operandDemand_le context types c hcne (params_of_builtin_args args)
              (builtinConstraints ef).1
            have h2 := operandDemand_le context types c hcne (params_of_builtin_res res)
              (builtinConstraints ef).2
            simp only [BuiltinFitsStrict.strictDemand]
            omega
          exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩
  | _ => rfl

/-- **Ready builtins fit, except possibly inline assembly.** -/
theorem builtinFits_of_ready (context : AllocationContext) (hres : reservedAdmissible context)
    (types : RTLtyping.regenv) (f : RTL.function) (hshapes : ShapesReady f)
    (hasm : inlineAsmFits context types f = true) : builtinFits context types f = true :=
  BuiltinFitsStrict.builtinFits_of_strict (builtinFitsStrict_of_ready context hres types f hshapes hasm)

/-! ## The pipeline -/

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

/-- **`builtinFitsStrict` reduces to `inlineAsmFits` on the functions reaching allocation.**
Given the builtin source premise `CsyntaxReadyProgram` and an admissible reservation, every
builtin of a function reaching allocation fits, except that inline assembly fits exactly when
`inlineAsmFits` says so. -/
theorem pipeline_builtinFitsStrict (cfg : Config.CompilerConfig) (selOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    (context : AllocationContext) (hres : reservedAdmissible context)
    {p : Cfrontend.Csyntax.program} {p0 p1 : Cfrontend.Clight.program}
    {p2 : Cfrontend.Csharpminor.program} {p3 : Cminor.program} {p4 : CminorSel.program}
    {src q : RTL.program}
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p)
    (h0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p0)
    (h1 : Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hvar : BuiltinShapesInlining.VariadicNoinline inlineCfg src)
    (hq : Driver.CompilerTyping.rtlPrefix cfg inlineCfg src = .OK q) :
    ∀ f, InternalIn q f → ∀ types, inlineAsmFits context types f = true →
      BuiltinFitsStrict.builtinFitsStrict context types f = true := by
  obtain ⟨hcr, hcok⟩ :=
    BuiltinShapesSimplExpr.csyntax_cminor_ready ctx cfg p p0 p1 p2 p3 h0 h1 h2 h3 hready
  have hshapes := BuiltinShapesPipeline.rtlPrefix_ready cfg inlineCfg src q
    (BuiltinShapesSelection.sel_transl_program_ready cfg selOracle p3 p4 src hcok hcr h4 h5) hvar hq
  rintro f ⟨i, hin⟩ types hasm
  exact builtinFitsStrict_of_ready context hres types f (hshapes i f hin) hasm

end CompCert4Lean.Allocator.BuiltinFitsPipeline
