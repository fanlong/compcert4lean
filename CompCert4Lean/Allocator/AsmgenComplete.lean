import CompCert4Lean.Allocator.RegallocComplete
import CompCert4Lean.Allocator.BuiltinEmission
import CompCert4Lean.Allocator.BuiltinShapesSimplExpr
import CompCert4Lean.Allocator.BuiltinShapesPipeline
import CompCert4Lean.Allocator.SupportedOpsPipeline
import CompCert4Lean.Allocator.FunctionChecks
import CompCert4Lean.Allocator.AsmgenFinal
import CompCert4Lean.Allocator.NoAny32Pipeline
import CompCert4Lean.Allocator.BuiltinFitsPipeline
import CompCert4Lean.Prototype.EnumerateValid

/-!
# The Asmgen obligation of the allocator (plan §5.11)

`RegallocComplete.AsmgenObligation` has two fields:

* `bridge`: the bridge's builtin check accepts the Asm program. This is proved here
  (`bridge_of_ready`) from the builtin-readiness chain. `CsyntaxReadyProgram` is carried
  through the frontend to Cminor (`csyntax_cminor_ready`), through Selection and RTLgen
  (`sel_transl_program_ready`) and through the RTL passes before allocation
  (`rtlPrefix_ready`). The allocator then emits builtins that pass the bridge's check
  (`ltlBuiltinsOK_of_allocate`, `bridgeAccepts_of_builtinsOK`). The `BA_addptr` base
  registers are integers under the inferred typing: this is `basesReadyB`, an executable
  check on the RTL reaching allocation.
* `functionHyps`: `AsmgenReady.FunctionHyps` of each allocated function. Its `ready` part is
  `AsmgenFinal.regalloc_asmgenReady`, from `RTLSupported` and `NoAny32` of the source; the
  other parts are the named premises of `FunctionPremises`, each an executable check on the
  allocator's output.

`pipeline_complete_csyntax` is the end-to-end statement. From a Csyntax program, if the
frontend succeeds and the listed premises hold, `Compiler.transf_c_program` succeeds and the
bridge accepts its output.
-/

namespace CompCert4Lean.Allocator.AsmgenComplete

open CompCert4Lean.Allocator CompCert4Lean.Allocator.RegallocComplete
open CompCert4Lean.Allocator.Colorability
open Backend Common.AST Common.Errors
open CompCert4Lean.Backend.RTLtyping (regenv wt_function wt_program)
open CompCert4Lean.Config (CompilerConfig)
open CompCert4Lean.Allocator.AsmgenReady (InternalIn FunctionHyps BridgeAccepts Succeeds
  ReachesStacking FrameFits CodeFits AsmgenReady)

/-! ## Allocated functions -/

/-- Each internal function of the allocator's program is `allocate` of a typed internal
function of its source. -/
theorem allocated_of {cfg : CompilerConfig} {context : AllocationContext} {q : RTL.program}
    {p' : LTL.program} (h : Allocation.transf_program cfg (regalloc cfg context) q = .OK p')
    {g : LTL.function} (hg : InternalIn p' g) :
    ∃ f env stats, InternalIn q f ∧ RTLtyping.type_function cfg f = .OK env ∧
      allocate cfg context f = .ok (g, stats) := by
  obtain ⟨i, hm⟩ := hg
  unfold Allocation.transf_program CompCert4Lean.Common.AST.transform_partial_program
    CompCert4Lean.Common.AST.transform_partial_program2 at h
  split at h
  · cases h
  rename_i defs hd
  cases h
  obtain ⟨fd, hin, hfd⟩ := CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  cases fd with
  | External ef =>
      simp only [Allocation.transf_fundef, transf_partial_fundef] at hfd
      cases hfd
  | Internal f =>
      simp only [Allocation.transf_fundef, transf_partial_fundef] at hfd
      split at hfd
      · cases hfd
      rename_i g' hg'
      cases hfd
      unfold Allocation.transf_function at hg'
      split at hg'
      · cases hg'
      rename_i env henv
      split at hg'
      · cases hg'
      rename_i tf htf
      split at hg'
      · cases hg'
      cases hg'
      unfold regalloc at htf
      simp only [Allocation.regalloc] at htf
      split at htf
      · rename_i res stats ha
        cases htf
        exact ⟨f, env, stats, ⟨i, hin⟩, henv, ha⟩
      · cases htf

/-! ## The bridge field -/

/-- **The bridge accepts the allocator's output** when every builtin reaching allocation has a
ready shape and integer address bases under the inferred typing. -/
theorem bridge_of_ready (cfg : CompilerConfig) (context : AllocationContext)
    (service : Linearize.EnumerationService) (q : RTL.program)
    (hs : BuiltinShapesPasses.ShapesReadyProgram q)
    (hb : ∀ f env, InternalIn q f → RTLtyping.type_function cfg f = .OK env →
      BuiltinReadiness.basesReadyB f env = true) :
    ∀ p', Allocation.transf_program cfg (regalloc cfg context) q = .OK p' →
      BridgeAccepts cfg service p' := by
  intro p' hp'
  refine BridgeLTL.bridgeAccepts_of_builtinsOK cfg service p' fun g hg => ?_
  obtain ⟨f, env, stats, ⟨i, hin⟩, henv, ha⟩ := allocated_of hp' hg
  exact BuiltinEmission.ltlBuiltinsOK_of_allocate cfg context f ha env henv
    (BuiltinReadiness.rtlBuiltinsReady_of (RTLtyping.type_function_correct cfg f env henv)
      (hs i f hin) (BuiltinReadiness.basesReady_of_check f env (hb f env ⟨i, hin⟩ henv)))

/-! ## The function field -/

/-- The parts of `FunctionHyps` not derived here, each an executable check on the allocated
function `tf`. (`ready` is derived: `AsmgenFinal.regalloc_asmgenReady`.) -/
structure FunctionPremises (cfg : CompilerConfig) (service : Linearize.EnumerationService)
    (tf : LTL.function) : Prop where
  /-- The enumeration service orders the tunnelled CFG (checker: run it). -/
  enumerate : Succeeds (Linearize.enumerate service (Tunneling.tunnel_function tf))
  /-- The frame fits (`FrameFits`, checked on the Linear function reaching Stacking). -/
  frame : ∀ lf', ReachesStacking cfg service tf lf' → FrameFits cfg lf'
  /-- The code fits (`CodeFits`, checked on the Mach function Stacking produces). -/
  code : ∀ lf' mf, ReachesStacking cfg service tf lf' →
    Stacking.transf_function cfg lf' = .OK mf → CodeFits mf

/-- `FunctionPremises` from its executable checks: the enumeration oracle (`enumerateB`), and
the frame and code size limits (`frameB`, `codeB`). -/
theorem functionPremises_of_checks {cfg : CompilerConfig}
    {service : Linearize.EnumerationService} {tf : LTL.function}
    (henum : AsmgenReady.enumerateB service tf = true)
    (hframe : AsmgenReady.frameB cfg service tf = true)
    (hcode : AsmgenReady.codeB cfg service tf = true) : FunctionPremises cfg service tf :=
  ⟨AsmgenReady.enumerateB_sound henum, AsmgenReady.frameB_sound hframe,
    AsmgenReady.codeB_sound hcode⟩

/-- With the prototype's enumeration service, the enumeration premise follows from the
convergence of Linearize's reachability analysis (`EnumerateValid.enumerateBlocks_valid`). -/
theorem enumerate_of_converges {tf : LTL.function}
    (h : AsmgenReady.reachableConvergesB tf = true) :
    Succeeds (Linearize.enumerate Prototype.enumeration (Tunneling.tunnel_function tf)) :=
  Prototype.EnumerateValid.enumerateBlocks_valid _ (AsmgenReady.reachableConvergesB_sound h)

/-- `FunctionPremises` for the prototype's enumeration service: the convergence check and the
resource limits only. -/
theorem functionPremises_prototype {cfg : CompilerConfig} {tf : LTL.function}
    (hconv : AsmgenReady.reachableConvergesB tf = true)
    (hframe : AsmgenReady.frameB cfg Prototype.enumeration tf = true)
    (hcode : AsmgenReady.codeB cfg Prototype.enumeration tf = true) :
    FunctionPremises cfg Prototype.enumeration tf :=
  ⟨enumerate_of_converges hconv, AsmgenReady.frameB_sound hframe,
    AsmgenReady.codeB_sound hcode⟩

theorem functionHyps_of {cfg : CompilerConfig} {service : Linearize.EnumerationService}
    {tf : LTL.function} (hr : AsmgenReady cfg tf = true) (h : FunctionPremises cfg service tf) :
    FunctionHyps cfg service tf :=
  ⟨hr, h.enumerate, h.frame, h.code⟩

/-- The allocator-input premises `regalloc_asmgenReady` needs of a function reaching allocation:
`RTLSupported` and `NoAny32`. -/
structure ReadyPremises (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop where
  supported : AsmgenReady.RTLSupported f = true
  noAny32 : AsmgenNoAny32.NoAny32 cfg f

/-- **`AsmgenObligation`** from the builtin-readiness chain and the per-function premises. -/
theorem asmgenObligation_of (cfg : CompilerConfig) (context : AllocationContext)
    (service : Linearize.EnumerationService) (q : RTL.program)
    (hs : BuiltinShapesPasses.ShapesReadyProgram q)
    (hb : ∀ f env, InternalIn q f → RTLtyping.type_function cfg f = .OK env →
      BuiltinReadiness.basesReadyB f env = true)
    (hrp : ∀ f, InternalIn q f → ReadyPremises cfg context f)
    (hfun : ∀ f tf, InternalIn q f → regalloc cfg context f = .OK tf →
      FunctionPremises cfg service tf) :
    AsmgenObligation cfg context service q := by
  refine ⟨fun f tf hf h => functionHyps_of ?_ (hfun f tf hf h), bridge_of_ready cfg context service q hs hb⟩
  obtain ⟨i, hin⟩ := hf
  have P := hrp f ⟨i, hin⟩
  exact AsmgenFinal.regalloc_asmgenReady h P.supported (fun env henv =>
    BuiltinReadiness.rtlBuiltinsReady_of (RTLtyping.type_function_correct cfg f env henv)
      (hs i f hin) (BuiltinReadiness.basesReady_of_check f env (hb f env ⟨i, hin⟩ henv)))
    P.noAny32

/-! ## From C abstract syntax -/

section Csyntax

open CompCert4Lean.Driver.Compiler CompCert4Lean.Driver.CompilerTyping

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
  [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
    (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

/-- `RTLSupported` (including `NoCondOrSel`) of every function reaching allocation on the
`pipeline_complete_csyntax` path, with no premise: the hypothesis `allocate_asmgenReady`
consumes. -/
theorem rtlSupported_of_csyntax (cfg : CompilerConfig) (selOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig) (p1 : Cfrontend.Clight.program)
    (p2 : Cfrontend.Csharpminor.program) (p3 : Cminor.program) (p4 : CminorSel.program)
    (src q : RTL.program)
    (h2 : Cfrontend.Cshmgen.transl_program p1 = .OK p2)
    (h3 : Cfrontend.Cminorgen.transl_program p2 = .OK p3)
    (h4 : Selection.sel_program cfg selOracle p3 = .OK p4)
    (h5 : RTLgen.transl_program p4 = .OK src)
    (hq : rtlPrefix cfg inlineCfg src = .OK q) :
    ∀ f, InternalIn q f → AsmgenReady.RTLSupported f = true :=
  SupportedOpsPipeline.rtlSupported_clight cfg selOracle inlineCfg p1 p2 p3 p4 src q
    h2 h3 h4 h5 hq

/-- Builtins reaching allocation on the Csyntax path have register or no results: `ShapeReady`
includes `simpleRes` (Selection never emits `BR_splitlong`). -/
theorem simpleBuiltins_of_shapes {q : RTL.program} (hs : BuiltinShapesPasses.ShapesReadyProgram q)
    (f : RTL.function) (hf : InternalIn q f) : KeyFinish.SimpleBuiltins f := by
  obtain ⟨i, hin⟩ := hf
  intro pc ef args res s hget
  have h := (hs i f hin pc ef args res s hget).1
  simp only [BuiltinReadiness.ShapeReady, Bool.and_eq_true] at h
  have hr := h.1.1
  cases res <;> simp_all [BridgeAllocation.simpleRes, KeyFinish.SimpleRes]

/-- **End-to-end completeness from C abstract syntax.** If the frontend reaches RTL (`src`)
and the RTL passes before allocation succeed (`q`), then `transf_c_program` succeeds with the
allocator and the bridge accepts its output, given:

* `CsyntaxReadyProgram p` (checker `csyntaxReadyB`), and the Csyntax checks `programOk`,
  `programTy` and `FreshIdents`, from which `ReadyPremises` follows (`rtlSupported_of_csyntax`,
  `NoAny32Pipeline.pipeline_noAny32`);
* `VariadicNoinline inlineCfg src` (checker `variadicNoinlineB`);
* `SelectionPremises selOracle p3` on the Cminor program, from which
  `selection_rtlgen_wt` gives a well-typed RTL program with agreeing runtime calls;
* `basesReadyB` on each function reaching allocation, under its inferred typing
  (`SimpleBuiltins` is `simpleBuiltins_of_shapes`);
* the allocator premises of `pipeline_complete`: the System V profile, an admissible
  reservation context, `inlineAsmFits` (from which `builtinFits` follows,
  `BuiltinFitsPipeline.pipeline_builtinFits`), and `Obligations`;
* `FunctionPremises` of each allocated function. -/
theorem pipeline_complete_csyntax (cfg : CompilerConfig) (selOracle : Selection.SelectionOracle)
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
    (O : ∀ f, InternalIn q f → Obligations cfg context f)
    (hfun : ∀ f tf, InternalIn q f → regalloc cfg context f = .OK tf →
      FunctionPremises cfg service tf) :
    ∃ asm, transf_c_program cfg selOracle inlineCfg (regalloc cfg context) service ctx p =
        .OK asm ∧ BridgeCompat.asmProgramCompatible asm = true := by
  obtain ⟨hcr, hcok⟩ :=
    BuiltinShapesSimplExpr.csyntax_cminor_ready ctx cfg p p0 p1 p2 p3 h0 h1 h2 h3 hready
  have hsrc := BuiltinShapesSelection.sel_transl_program_ready cfg selOracle p3 p4 src hcok hcr
    h4 h5
  have hsq := BuiltinShapesPipeline.rtlPrefix_ready cfg inlineCfg src q hsrc hvar hq
  obtain ⟨hwt, hagree⟩ := Selectiontyping.selection_rtlgen_wt cfg hsel h4 h5
  obtain ⟨asm, hrun, hcompat⟩ := pipeline_complete cfg inlineCfg context service src q hwin hres
    hwt hagree hq (fun f hf env henv => BuiltinFitsPipeline.pipeline_builtinFitsStrict cfg selOracle
      inlineCfg ctx context hres hready h0 h1 h2 h3 h4 h5 hvar hq f hf env (hasm f hf env henv))
    (simpleBuiltins_of_shapes hsq) O (asmgenObligation_of cfg context service q hsq hbases
      (fun f hf => ⟨rtlSupported_of_csyntax cfg selOracle inlineCfg p1 p2 p3 p4 src q h2 h3 h4 h5 hq
        f hf, NoAny32Pipeline.pipeline_noAny32 cfg selOracle inlineCfg ctx hok hty hfi hready h0 h1 h2
        h3 h4 h5 hvar hq f hf⟩) hfun)
  refine ⟨asm, ?_, hcompat⟩
  simp only [transf_c_program, transf_clight_program, transf_cminor_program, apply_partial,
    apply_total, time, print, h0, h1, h2, h3, h4, h5, hrun]

end Csyntax

end CompCert4Lean.Allocator.AsmgenComplete
