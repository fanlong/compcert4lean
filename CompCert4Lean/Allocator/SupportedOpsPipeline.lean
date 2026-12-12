import CompCert4Lean.Allocator.AsmgenSupport
import CompCert4Lean.Allocator.AsmgenProgram
import CompCert4Lean.Allocator.BuiltinShapesPipeline
import CompCert4Lean.Backend.RTLSupportedOpsPasses
import CompCert4Lean.Backend.RTLSupportedOpsPreserve
import CompCert4Lean.Backend.InliningSupportedOps
import CompCert4Lean.Backend.RTLgenSupportedOps
import CompCert4Lean.Cfrontend.CminorgenSupportedOps
import CompCert4Lean.Cfrontend.CshmgenSupportedOps

/-!
# Supported operations along the pipeline

`RTLSupportedOps.NoUnsupportedOps` holds on every RTL function that reaches
register allocation. Cshmgen and Cminorgen give `CminorProgramOK`, Selection
and RTLgen give `NoUnsupportedOpsProgram`, and Tailcall, Inlining, Renumber,
Constprop, CSE, Deadcode and Unusedglob keep it (`rtlPrefix_supported`). So
the allocator's `RTLSupported` hypothesis, including `NoCondOrSel`, holds with
no premise (`rtlSupported_clight`).
-/

namespace CompCert4Lean.Allocator.SupportedOpsPipeline

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Backend
open CompCert4Lean.Backend.RTLSupportedOps
open CompCert4Lean.Driver.Compiler
open CompCert4Lean.Allocator.BuiltinShapesPipeline
open CompCert4Lean.Allocator.AsmgenReady (InternalIn NoCondOrSel RTLSupported)

private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-- `NoCondOrSel` of every internal function. -/
def NoCondOrSelProgram (p : RTL.program) : Prop :=
  ∀ f, InternalIn p f → NoCondOrSel f

theorem noCondOrSelProgram_of_ok (p : RTL.program) (h : NoUnsupportedOpsProgram p) :
    NoCondOrSelProgram p := by
  rintro f ⟨i, hin⟩
  exact AsmgenReady.noCondOrSel_of_noUnsupportedOps f (h i _ hin)

theorem rtlSupported_of_program_ok (p : RTL.program) (h : NoUnsupportedOpsProgram p) :
    ∀ f, InternalIn p f → RTLSupported f = true := by
  rintro f ⟨i, hin⟩
  exact AsmgenReady.rtlSupported_of_ok f (h i _ hin)

section

variable [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]

/-- **Supported operations reach register allocation.** -/
theorem rtlPrefix_supported (cfg) (inlineCfg : Inlining.InliningConfig) (f q : RTL.program)
    (hf : NoUnsupportedOpsProgram f)
    (h : CompCert4Lean.Driver.CompilerTyping.rtlPrefix cfg inlineCfg f = .OK q) :
    NoUnsupportedOpsProgram q := by
  unfold CompCert4Lean.Driver.CompilerTyping.rtlPrefix at h
  refine total_P (print_P _) _ ?_ q h
  refine partial_P (fun p p' h hp => unusedglob_transf_program_ok p p' hp h) _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => deadcode_transf_program_ok cfg p p' h hp))
    _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => cse_transf_program_ok cfg p p' h hp)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ renumber_transf_program_ok) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ (constprop_transf_program_ok cfg)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P renumber_transf_program_ok _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (fun p p' h hp =>
    InliningSupportedOps.inlining_transf_program_ok inlineCfg p p' hp h) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ (tailcall_transf_program_ok cfg)) _ ?_
  refine total_P (print_P _) _ ?_
  intro p hp
  cases hp
  exact hf

end

section Csyntax

variable [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
  [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
  [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (zOfNat 53) (zOfNat 1024)]
  [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (zOfNat 24) (zOfNat 128)]

/-- **`RTLSupported` of every function reaching register allocation**, from Clight, with no
premise. -/
theorem rtlSupported_clight (cfg : CompCert4Lean.Config.CompilerConfig)
    (selOracle : Selection.SelectionOracle) (inlineCfg : Inlining.InliningConfig)
    (p1 : Cfrontend.Clight.program) (p2 : Cfrontend.Csharpminor.program) (p3 : Cminor.program)
    (p4 : CminorSel.program) (src q : RTL.program)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hq : CompCert4Lean.Driver.CompilerTyping.rtlPrefix cfg inlineCfg src = .OK q) :
    ∀ f, InternalIn q f → RTLSupported f = true :=
  rtlSupported_of_program_ok q
    (rtlPrefix_supported cfg inlineCfg src q
      (RTLgenSupportedOps.sel_transl_program_ok cfg selOracle p3 p4 src
        (Cfrontend.CminorgenSupportedOps.transl_program_ok p2 p3 h3
          (Cfrontend.CshmgenSupportedOps.transl_program_ok p1 p2 h2))
        h4 h5)
      hq)

end Csyntax

end CompCert4Lean.Allocator.SupportedOpsPipeline
