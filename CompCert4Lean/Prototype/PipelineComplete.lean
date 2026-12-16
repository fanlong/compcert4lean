import CompCert4Lean.Allocator.Complete.FinalComplete
import CompCert4Lean.Prototype.Pipeline

set_option autoImplicit false

/-!
# Completeness of the pipeline `--allocator=complete` runs

`pipeline_complete` is `FinalComplete.pipeline_complete_csyntax_final` stated about
`Prototype.pipeline true`, the function the command-line compiler calls under
`--allocator=complete` (`Prototype.compileDecoded`). The Selection oracle is fixed to the
completeness pipeline's `selectionForComplete`, the allocation context to the empty one,
and the enumeration premise is discharged as in
`FinalComplete.pipeline_complete_csyntax_driver_final`. The ABI premise `hwin` is stated
directly, so the theorem covers every configuration the CLI decodes: those are a
driver configuration with its relocation facts replaced (`win64_with_relocation`).
-/

namespace CompCert4Lean.Prototype.PipelineComplete

open CompCert4Lean
open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.RegallocComplete
open CompCert4Lean.Allocator.Complete.AsmgenComplete CompCert4Lean.Allocator.Complete.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Config (CompilerConfig)
open CompCert4Lean.Driver.Compiler CompCert4Lean.Driver.CompilerTyping
open CompCert4Lean.Allocator.Complete.AsmgenReady (InternalIn)

/-- The configurations the CLI decodes keep the ABI of the driver configuration they
start from. -/
theorem win64_with_relocation (cfg : CompilerConfig) (r : Config.RelocationContext) :
    X86_64.Archi.win64 { cfg with relocation := r } = X86_64.Archi.win64 cfg := rfl

/-- **End-to-end completeness of `--allocator=complete`.** Under the premises of
`FinalComplete.pipeline_complete_csyntax_driver_final`, the pipeline the CLI runs with
`--allocator=complete` and no `allocationContext` succeeds, and the bridge accepts its
output. -/
theorem pipeline_complete (cfg : CompilerConfig)
    (hwin : X86_64.Archi.win64 cfg = false)
    (inlineCfg : Inlining.InliningConfig) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    (p : Cfrontend.Csyntax.program) (p0 p1 : Cfrontend.Clight.program)
    (p2 : Cfrontend.Csharpminor.program) (p3 : Cminor.program) (p4 : CminorSel.program)
    (src q : RTL.program)
    (h0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p0)
    (h1 : Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg (selectionForComplete cfg) p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q)
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p)
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hvar : BuiltinShapesInlining.VariadicNoinline inlineCfg src)
    (hsel : Selectiontyping.SelectionPremises (selectionForComplete cfg) p3)
    (hbases : ∀ f env, InternalIn q f → RTLtyping.type_function cfg f = .OK env →
      BuiltinReadiness.basesReadyB f env = true)
    (hasm : ∀ f, InternalIn q f →
      ∀ env, RTLtyping.type_function cfg f = .OK env →
        BuiltinFitsPipeline.inlineAsmFits Allocator.AllocationContext.empty env f = true)
    (hframe : ∀ f tf, InternalIn q f →
      Allocator.Complete.regalloc cfg Allocator.AllocationContext.empty f = .OK tf →
      ∀ lf', AsmgenReady.ReachesStacking cfg Prototype.enumeration tf lf' →
        AsmgenReady.FrameFits cfg lf')
    (hcode : ∀ f tf, InternalIn q f →
      Allocator.Complete.regalloc cfg Allocator.AllocationContext.empty f = .OK tf →
      ∀ lf' mf, AsmgenReady.ReachesStacking cfg Prototype.enumeration tf lf' →
        Stacking.transf_function cfg lf' = .OK mf → AsmgenReady.CodeFits mf) :
    ∃ asm, Prototype.pipeline true cfg Allocator.AllocationContext.empty inlineCfg ctx p =
        .OK asm ∧ BridgeCompat.asmProgramCompatible asm = true := by
  rw [Prototype.pipeline_complete_eq]
  exact FinalComplete.pipeline_complete_csyntax_final cfg (selectionForComplete cfg) inlineCfg
    Allocator.AllocationContext.empty Prototype.enumeration ctx p p0 p1 p2 p3 p4 src q
    h0 h1 h2 h3 h4 h5 hq hready hok hty hfi hvar hsel hbases hwin reservedAdmissible_empty hasm
    (fun f tf hf htf => ⟨enumerate_prototype tf, hframe f tf hf htf, hcode f tf hf htf⟩)

end CompCert4Lean.Prototype.PipelineComplete
