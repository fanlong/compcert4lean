import CompCert4Lean.Allocator.RoundDegenerate
import CompCert4Lean.Allocator.AsmgenComplete

set_option autoImplicit false

/-!
# Completeness without the `Obligations` premise

`regalloc_complete_final`, `regalloc_complete_driver_final`, `pipeline_complete_final` and
`pipeline_complete_csyntax_final` are `RegallocComplete.regalloc_complete`,
`regalloc_complete_driver`, `pipeline_complete` and `AsmgenComplete.pipeline_complete_csyntax`
with `Obligations` discharged by `RoundDegenerate.obligations`. Their premises are those of the
originals, without `Obligations`.

The D1 kinds `hall : D1Kinds.D1For (fun _ => True)` are, for now, the section variable below.
Once `D1Kinds.d1_all` lands, replace the two lines `variable (hall …)` and `include hall` by
`theorem hall : D1Kinds.D1For fun _ => True := D1Kinds.d1_all`, and every theorem of this file
drops the hypothesis.
-/

namespace CompCert4Lean.Allocator.FinalComplete

open CompCert4Lean.Allocator CompCert4Lean.Allocator.RegallocComplete CompCert4Lean.Allocator.AsmgenComplete
open CompCert4Lean.Allocator.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Backend.RTLtyping (regenv wt_function wt_program)
open CompCert4Lean.Config (CompilerConfig)
open CompCert4Lean.Driver.Compiler CompCert4Lean.Driver.CompilerTyping
open CompCert4Lean.Allocator.AsmgenReady (InternalIn)

variable (hall : D1Kinds.D1For fun _ => True)
include hall

/-- **Register allocation is complete**: `regalloc_complete` without `Obligations`. -/
theorem regalloc_complete_final (cfg : CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧ regalloc cfg context f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK () :=
  regalloc_complete cfg context f hwin hres hwt hasm hsimple
    (RoundDegenerate.obligations cfg context f hall hres hasm hsimple)

/-- `regalloc_complete_driver` without `Obligations`. -/
theorem regalloc_complete_driver_final (cfg : CompilerConfig)
    (hcfg : cfg = Prototype.cfg ∨ cfg = Prototype.optimizedCfg) (f : RTL.function)
    (hwt : ∃ env, wt_function cfg f env)
    (hasm : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict AllocationContext.empty env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    ∃ env tf, RTLtyping.type_function cfg f = .OK env ∧
      regalloc cfg AllocationContext.empty f = .OK tf ∧
      Allocation.check_function cfg f tf env = .OK () :=
  regalloc_complete_driver cfg hcfg f hwt hasm hsimple
    (RoundDegenerate.obligations cfg _ f hall reservedAdmissible_empty hasm hsimple)

/-- **Pipeline completeness** (`pipeline_complete`) without `Obligations`. -/
theorem pipeline_complete_final (cfg : CompilerConfig) (inlineCfg : Inlining.InliningConfig)
    (context : AllocationContext) (service : Linearize.EnumerationService)
    (src q : RTL.program) (hwin : X86_64.Archi.win64 cfg = false)
    (hres : reservedAdmissible context) (hwt : wt_program cfg src)
    (hagree : RuntimeCalls.RuntimeCallsAgree src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : ∀ f, InternalIn q f → KeyFinish.SimpleBuiltins f)
    (A : AsmgenObligation cfg context service q) :
    ∃ asm, transf_rtl_program cfg inlineCfg (regalloc cfg context) service src = .OK asm ∧
      BridgeCompat.asmProgramCompatible asm = true :=
  pipeline_complete cfg inlineCfg context service src q hwin hres hwt hagree hq hasm hsimple
    (fun f hf => RoundDegenerate.obligations cfg context f hall hres (hasm f hf) (hsimple f hf)) A

/-- **End-to-end completeness from C abstract syntax** (`pipeline_complete_csyntax`) without
`Obligations`. -/
theorem pipeline_complete_csyntax_final (cfg : CompilerConfig)
    (selOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig) (context : AllocationContext)
    (service : Linearize.EnumerationService) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    (p : Cfrontend.Csyntax.program) (p0 p1 : Cfrontend.Clight.program)
    (p2 : Cfrontend.Csharpminor.program) (p3 : Cminor.program) (p4 : CminorSel.program)
    (src q : RTL.program)
    (h0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p0)
    (h1 : Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p)
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hvar : BuiltinShapesInlining.VariadicNoinline inlineCfg src)
    (hsel : Selectiontyping.SelectionPremises selOracle p3)
    (hbases : ∀ f env, InternalIn q f → RTLtyping.type_function cfg f = .OK env →
      BuiltinReadiness.basesReadyB f env = true)
    (hwin : X86_64.Archi.win64 cfg = false) (hres : reservedAdmissible context)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsPipeline.inlineAsmFits context env f = true)
    (hfun : ∀ f tf, InternalIn q f → regalloc cfg context f = .OK tf →
      FunctionPremises cfg service tf) :
    ∃ asm, transf_c_program cfg selOracle inlineCfg (regalloc cfg context) service ctx p =
        .OK asm ∧ BridgeCompat.asmProgramCompatible asm = true := by
  obtain ⟨hcr, hcok⟩ :=
    BuiltinShapesSimplExpr.csyntax_cminor_ready ctx cfg p p0 p1 p2 p3 h0 h1 h2 h3 hready
  have hsrc := BuiltinShapesSelection.sel_transl_program_ready cfg selOracle p3 p4 src hcok hcr
    h4 h5
  have hsq := BuiltinShapesPipeline.rtlPrefix_ready cfg inlineCfg src q hsrc hvar hq
  exact pipeline_complete_csyntax cfg selOracle inlineCfg context service ctx p p0 p1 p2 p3 p4 src
    q h0 h1 h2 h3 h4 h5 hq hready hok hty hfi hvar hsel hbases hwin hres hasm
    (fun f hf => RoundDegenerate.obligations cfg context f hall hres
      (fun env henv => BuiltinFitsPipeline.pipeline_builtinFitsStrict cfg selOracle inlineCfg ctx
        context hres hready h0 h1 h2 h3 h4 h5 hvar hq f hf env (hasm f hf env henv))
      (simpleBuiltins_of_shapes hsq f hf)) hfun

end CompCert4Lean.Allocator.FinalComplete
