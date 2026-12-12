import CompCert4Lean.Prototype.FrontendSuccess
import CompCert4Lean.Backend.SelectionReady
import CompCert4Lean.Allocator.AsmgenComplete

/-!
# The frontend inputs of `pipeline_complete_csyntax` from the source checks

`frontend_inputs` derives the frontend hypotheses of
`AsmgenComplete.pipeline_complete_csyntax` from checks on the CompCert C
program: SimplExpr through RTLgen succeed (`h0`–`h5`) and the Cminor program
satisfies `SelectionPremises` for the prototype switch oracle (`hsel`). The
source checks are `CsyntaxOk.programOk`, `CsyntaxTy.programTy`,
`FrontendFresh.FreshIdents`, `FrontendForms.StackFits`,
`FrontendHelpers.HelpersDeclared`, `FrontendHelpers.NoHelperRefs` and
`FrontendHelpers.HelperUnique`. One premise is still stated on the Cminor
program: `CmReadyOut`, the Cminor form of RTLgen's `FunReady` (variables
declared, exits in range, `return e` only in non-void functions, labels
distinct and defined), whose preservation from the source is pending; the
frontend corpus test checks it (`cmFunReadyB`).

`pipeline_complete_source` then states end-to-end completeness with these
frontend premises, the builtin premise `CsyntaxReadyProgram` (a genuine
source check, `csyntaxReadyB`), and the premises of the RTL and allocation
stages.
-/

namespace CompCert4Lean.Prototype.FrontendInputs

open CompCert4Lean
open Common.AST Common.Errors
open Foundation.Numbers.Rocq.Coq

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- Every internal function of the Cminor program the frontend produces from `p`
is `CmFunReady`. -/
def CmReadyOut (cfg : Config.CompilerConfig) (ctx : Cfrontend.SimplExpr.FreshIdentContext)
    (p : Cfrontend.Csyntax.program) : Prop :=
  ∀ p1 p2 p3 p4, Cfrontend.SimplExpr.transl_program ctx p = .OK p1 →
    Cfrontend.SimplLocals.transf_program cfg p1 = .OK p2 →
    Cfrontend.Cshmgen.transl_program p2 = .OK p3 →
    Cfrontend.Cminorgen.transl_program p3 = .OK p4 →
    ∀ i f, (i, Gfun (Internal f)) ∈ p4.prog_defs → Backend.SelectionReady.CmFunReady f

/-- The frontend hypotheses of `pipeline_complete_csyntax` from the source checks. -/
theorem frontend_inputs (cfg : Config.CompilerConfig)
    (ctx : Cfrontend.SimplExpr.FreshIdentContext) {p : Cfrontend.Csyntax.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hst : Cfrontend.FrontendForms.StackFits p)
    (hhd : Cfrontend.FrontendHelpers.HelpersDeclared p)
    (hn : Cfrontend.FrontendHelpers.NoHelperRefs p)
    (hu : Cfrontend.FrontendHelpers.HelperUnique p)
    (hcm : CmReadyOut cfg ctx p) :
    ∃ p0 p1 p2 p3 p4 src, Cfrontend.SimplExpr.transl_program ctx p = .OK p0 ∧
      Cfrontend.SimplLocals.transf_program cfg p0 = .OK p1 ∧
      Cfrontend.Cshmgen.transl_program p1 = .OK p2 ∧
      Cfrontend.Cminorgen.transl_program p2 = .OK p3 ∧
      Backend.Selection.sel_program cfg (selectionFor cfg) p3 = .OK p4 ∧
      Backend.RTLgen.transl_program p4 = .OK src ∧
      Backend.Selectiontyping.SelectionPremises (selectionFor cfg) p3 := by
  obtain ⟨p0, p1, p2, p3, p4, e0, e1, e2, e3, e4⟩ :=
    FrontendSuccess.frontend_succeeds_source cfg cfg ctx hok hty hfi hst hhd
  obtain ⟨src, e5⟩ :=
    Backend.SelectionReady.rtlgen_succeeds cfg e4 (hcm p0 p1 p2 p3 e0 e1 e2 e3)
  exact ⟨p0, p1, p2, p3, p4, src, e0, e1, e2, e3, e4, e5,
    Cfrontend.FrontendHelpers.selectionPremises_of_source_prototype cfg hn hu e0 e1 e2 e3⟩

open Allocator Allocator.AsmgenComplete Allocator.RegallocComplete Allocator.Colorability
open Driver.Compiler Driver.CompilerTyping

/-- **End-to-end completeness from the source checks.** The frontend reaches an RTL
program `src`, and whenever the RTL passes before allocation succeed on it (`q`) and
the RTL and allocation premises hold, `transf_c_program` succeeds and the bridge
accepts its output. -/
theorem pipeline_complete_source (cfg : Config.CompilerConfig)
    (inlineCfg : Backend.Inlining.InliningConfig) (context : AllocationContext)
    (service : Backend.Linearize.EnumerationService)
    (ctx : Cfrontend.SimplExpr.FreshIdentContext) {p : Cfrontend.Csyntax.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hst : Cfrontend.FrontendForms.StackFits p)
    (hhd : Cfrontend.FrontendHelpers.HelpersDeclared p)
    (hn : Cfrontend.FrontendHelpers.NoHelperRefs p)
    (hu : Cfrontend.FrontendHelpers.HelperUnique p)
    (hcm : CmReadyOut cfg ctx p)
    (hready : BuiltinShapesSimplExpr.CsyntaxReadyProgram p) :
    ∃ src : Backend.RTL.program, ∀ q, rtlPrefix cfg inlineCfg src = .OK q →
      BuiltinShapesInlining.VariadicNoinline inlineCfg src →
      (∀ f env, CompCert4Lean.Allocator.AsmgenReady.InternalIn q f → Backend.RTLtyping.type_function cfg f = .OK env →
        BuiltinReadiness.basesReadyB f env = true) →
      X86_64.Archi.win64 cfg = false → reservedAdmissible context →
      (∀ f, CompCert4Lean.Allocator.AsmgenReady.InternalIn q f →
        ∀ env, Backend.RTLtyping.type_function cfg f = .OK env → builtinFits context env f = true) →
      (∀ f, CompCert4Lean.Allocator.AsmgenReady.InternalIn q f → Obligations cfg context f) →
      (∀ f, CompCert4Lean.Allocator.AsmgenReady.InternalIn q f → OpenReady cfg context f) →
      (∀ f tf, CompCert4Lean.Allocator.AsmgenReady.InternalIn q f → regalloc cfg context f = .OK tf →
        FunctionPremises cfg service tf) →
      ∃ asm, transf_c_program cfg (selectionFor cfg) inlineCfg (regalloc cfg context) service ctx
          p = .OK asm ∧ BridgeCompat.asmProgramCompatible asm = true := by
  obtain ⟨p0, p1, p2, p3, p4, src, e0, e1, e2, e3, e4, e5, hsel⟩ :=
    frontend_inputs cfg ctx hok hty hfi hst hhd hn hu hcm
  exact ⟨src, fun q hq hvar hbases hwin hres hasm O hrp hfun =>
    pipeline_complete_csyntax cfg (selectionFor cfg) inlineCfg context service ctx p p0 p1 p2 p3
      p4 src q e0 e1 e2 e3 e4 e5 hq hready hvar hsel hbases hwin hres hasm O hrp hfun⟩

end CompCert4Lean.Prototype.FrontendInputs
