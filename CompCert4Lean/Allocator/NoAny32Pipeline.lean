import CompCert4Lean.Allocator.AsmgenNoAny32
import CompCert4Lean.Allocator.SupportedOpsPipeline
import CompCert4Lean.Allocator.BuiltinShapesPipeline
import CompCert4Lean.Allocator.BuiltinShapesSimplExpr
import CompCert4Lean.Cfrontend.CminorSigsNA
import CompCert4Lean.Cfrontend.CsyntaxTy

/-!
# `NoAny32` holds for every function reaching allocation

`noAny32_of` derives `AsmgenNoAny32.NoAny32` from three per-function facts:
* `RTLSupportedOps.NoUnsupportedOps` (no `Many32` chunk, `Osel` only on `Tint`/`Tlong`),
* `RTLtypingNoAny32.SigsNA` (no `Xany32` in the function's signature, in call and tail call
  signatures, or in builtin argument types),
* `RTLtypingNoAny32.BuiltinResNA` (no builtin with a register result declared `Xany32`).

The first comes from `SupportedOpsPipeline.rtlPrefix_supported`. The second comes from C
types: Cshmgen builds every signature from them (`CminorSigsNA.cminor_na`), and Selection,
RTLgen and the RTL passes keep them (`rtlPrefix_sigsNA`). The third comes from the source
builtin premise `CsyntaxReadyProgram`, whose `BuiltinReadiness.SigReady` asks that a builtin's
declared result is not `Xany32`. This check is needed: a CompCert C builtin evaluated for its
effects has an unchecked result type, and RTLgen gives it a fresh result register when that
type is not `Xvoid`, so `Xany32` there would give a register type `Tany32`.

`pipeline_noAny32` states the result for the frontend of `pipeline_complete_source`.
-/

namespace CompCert4Lean.Allocator.NoAny32Pipeline

open CompCert4Lean
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.Backend.RTLSupportedOps (sigNA xtypeNA NoUnsupportedOps NoUnsupportedOpsProgram)
open CompCert4Lean.Backend.RTLtypingNoAny32
open CompCert4Lean.Allocator.BuiltinShapesPipeline
open CompCert4Lean.Allocator.AsmgenReady (InternalIn)

private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat

/-! ## Per function -/

theorem sigNoAny32_of {sg : signature} (h : sigNA sg = true) : AsmgenNoAny32.SigNoAny32 sg := by
  simp only [sigNA, Bool.and_eq_true, List.all_eq_true] at h
  intro t ht he
  have := h.1 t ht
  subst he
  cases this

theorem builtinResNA_of_shapes {f : RTL.function} (h : BuiltinReadiness.ShapesReady f) :
    BuiltinResNA f := by
  intro pc ef args res s hi
  have hs := (h pc ef args res s hi).2
  simp only [BuiltinReadiness.SigReady, Bool.and_eq_true] at hs
  cases res <;> simp [builtinResNA, hs.2]

/-- **`NoAny32` from supported operations and `Xany32`-free signatures.** -/
theorem noAny32_of (cfg : Config.CompilerConfig) (f : RTL.function) (hok : NoUnsupportedOps f)
    (hna : SigsNA f) (hres : BuiltinResNA f) : AsmgenNoAny32.NoAny32 cfg f := by
  refine ⟨fun env h => type_function_noAny32 cfg f hok hna hres h, sigNoAny32_of hna.1, ?_⟩
  intro pc sg ros args h
  rcases h with ⟨res, s, hi⟩ | hi
  · exact sigNoAny32_of (hna.2 pc _ hi)
  · exact sigNoAny32_of (hna.2 pc _ hi)

/-! ## The RTL passes before allocation -/

section

variable [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]

theorem rtlPrefix_sigsNA (cfg) (inlineCfg : Inlining.InliningConfig) (f q : RTL.program)
    (hf : SigsNAProgram f)
    (h : CompCert4Lean.Driver.CompilerTyping.rtlPrefix cfg inlineCfg f = .OK q) :
    SigsNAProgram q := by
  unfold CompCert4Lean.Driver.CompilerTyping.rtlPrefix at h
  refine total_P (print_P _) _ ?_ q h
  refine partial_P (fun p p' h hp => unusedglob_transf_program_na p p' hp h) _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => deadcode_transf_program_na cfg p p' h hp)) _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => cse_transf_program_na cfg p p' h hp)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ renumber_transf_program_na) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ (constprop_transf_program_na cfg)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P renumber_transf_program_na _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (fun p p' h hp => inlining_transf_program_na inlineCfg p p' hp h) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ (tailcall_transf_program_na cfg)) _ ?_
  refine total_P (print_P _) _ ?_
  intro p hp
  cases hp
  exact hf

end

/-! ## From the source -/

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (zOfNat 53) (zOfNat 1024)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (zOfNat 24) (zOfNat 128)]

/-- **No `Tany32` reaches allocation.** For a CompCert C program passing the source checks
`programOk`, `programTy`, `FreshIdents` and `CsyntaxReadyProgram`, every function the RTL
passes hand to register allocation satisfies `NoAny32`. -/
theorem pipeline_noAny32 (cfg : Config.CompilerConfig) (selOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    {p : Cfrontend.Csyntax.program} {p0 p1 : Cfrontend.Clight.program}
    {p2 : Cfrontend.Csharpminor.program} {p3 : Cminor.program} {p4 : CminorSel.program}
    {src q : RTL.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p)
    (h0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p0)
    (h1 : Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hvar : BuiltinShapesInlining.VariadicNoinline inlineCfg src)
    (hq : Driver.CompilerTyping.rtlPrefix cfg inlineCfg src = .OK q) :
    ∀ f, InternalIn q f → AsmgenNoAny32.NoAny32 cfg f := by
  obtain ⟨hcr, hcok⟩ :=
    BuiltinShapesSimplExpr.csyntax_cminor_ready ctx cfg p p0 p1 p2 p3 h0 h1 h2 h3 hready
  have hshapes := rtlPrefix_ready cfg inlineCfg src q
    (BuiltinShapesSelection.sel_transl_program_ready cfg selOracle p3 p4 src hcok hcr h4 h5) hvar hq
  have hops := SupportedOpsPipeline.rtlPrefix_supported cfg inlineCfg src q
    (RTLgenSupportedOps.sel_transl_program_ok cfg selOracle p3 p4 src hcok h4 h5) hq
  have hclight : Cfrontend.ClightTy.programTy p1 = true :=
    Cfrontend.SimplLocalsTy.transf_program_ty
      (Cfrontend.CsyntaxTy.transl_program_ty hok hty h0
        (Cfrontend.CsyntaxTy.transl_program_tempsFresh hok hty hfi h0)) h1
  have hsel := SelectionSupportedOps.sel_program_ok cfg selOracle p3 p4 hcok h4
  have hna := rtlPrefix_sigsNA cfg inlineCfg src q
    (RTLgenSigsNA.transl_program_na p4 src hsel
      (SelectionSigsNA.sel_program_na cfg selOracle p3 p4
        (Cfrontend.CminorSigsNA.cminor_na hclight h2 h3) h4) h5) hq
  rintro f ⟨i, hin⟩
  exact noAny32_of cfg f (hops i _ hin) (hna i f hin) (builtinResNA_of_shapes (hshapes i f hin))

end CompCert4Lean.Allocator.NoAny32Pipeline
