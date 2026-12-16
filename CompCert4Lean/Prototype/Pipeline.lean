import CompCert4Lean.Prototype.Services
import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Driver.Compiler
import CompCert4Lean.Driver.Diagnostics

/-!
# The pipelines the prototype runs

The command-line compiler runs one of two pipelines, chosen by
`--allocator=default` (the default) or `--allocator=complete`:

* the default pipeline, `pipeline false`: `Driver.Compiler.transf_c_program`
  with the flag `false`, the switch oracle `selectionFor` and the allocator
  `Allocator.regalloc`;
* the completeness pipeline, `pipeline true`: the flag `true` (guarded
  Constprop rewrites and fuel-free Allocation, Linearize and Debugvar
  analyses), the oracle `selectionForComplete` and the allocator
  `Allocator.Complete.regalloc`. This is the pipeline of the completeness
  theorem (`Prototype.PipelineComplete.pipeline_complete`).

Neither falls back to the other. `pipeline_default` and `pipeline_complete`
spell out each by `rfl`.
-/

namespace CompCert4Lean.Prototype

open CompCert4Lean

/-- The Selection oracle of each pipeline. -/
def selectionOf (complete : Bool) (configuration : Config.CompilerConfig) :
    Backend.Selection.SelectionOracle :=
  if complete then selectionForComplete configuration else selectionFor configuration

/-- The register allocator of each pipeline. -/
def regallocOf (complete : Bool) (configuration : Config.CompilerConfig)
    (context : Allocator.AllocationContext) : Backend.Allocation.RegallocOracle :=
  if complete then Allocator.Complete.regalloc configuration context
  else Allocator.regalloc configuration context

/-- A pipeline with its register allocator given explicitly (used to test that the
allocation validator rejects a corrupted proposal). -/
def pipelineWith (complete : Bool) (configuration : Config.CompilerConfig)
    (inlining : Backend.Inlining.InliningConfig) (regalloc : Backend.Allocation.RegallocOracle)
    (fresh : Cfrontend.SimplExpr.FreshIdentContext) (source : Cfrontend.Csyntax.program) :
    Common.Errors.res X86.Asm.program :=
  Driver.Compiler.transf_c_program complete configuration (selectionOf complete configuration)
    inlining regalloc enumeration fresh source

/-- The pipeline the command-line compiler runs. -/
def pipeline (complete : Bool) (configuration : Config.CompilerConfig)
    (context : Allocator.AllocationContext) (inlining : Backend.Inlining.InliningConfig)
    (fresh : Cfrontend.SimplExpr.FreshIdentContext) (source : Cfrontend.Csyntax.program) :
    Common.Errors.res X86.Asm.program :=
  pipelineWith complete configuration inlining (regallocOf complete configuration context)
    fresh source

/-- The diagnostic companion of `pipeline`, reporting each stage to `sink`. -/
def diagnosticPipeline (complete : Bool) (sink : Driver.Diagnostics.DiagnosticSink)
    (configuration : Config.CompilerConfig)
    (context : Allocator.AllocationContext) (inlining : Backend.Inlining.InliningConfig)
    (fresh : Cfrontend.SimplExpr.FreshIdentContext) (source : Cfrontend.Csyntax.program) :
    IO (Common.Errors.res X86.Asm.program) :=
  Driver.Diagnostics.transf_c_program sink complete configuration (selectionOf complete configuration)
    inlining (regallocOf complete configuration context) enumeration fresh source

theorem pipeline_default (configuration : Config.CompilerConfig)
    (context : Allocator.AllocationContext) (inlining : Backend.Inlining.InliningConfig)
    (fresh : Cfrontend.SimplExpr.FreshIdentContext) (source : Cfrontend.Csyntax.program) :
    pipeline false configuration context inlining fresh source =
      Driver.Compiler.transf_c_program false configuration (selectionFor configuration) inlining
        (Allocator.regalloc configuration context) enumeration fresh source := rfl

theorem pipeline_complete_eq (configuration : Config.CompilerConfig)
    (context : Allocator.AllocationContext) (inlining : Backend.Inlining.InliningConfig)
    (fresh : Cfrontend.SimplExpr.FreshIdentContext) (source : Cfrontend.Csyntax.program) :
    pipeline true configuration context inlining fresh source =
      Driver.Compiler.transf_c_program true configuration (selectionForComplete configuration)
        inlining (Allocator.Complete.regalloc configuration context) enumeration fresh source := rfl

end CompCert4Lean.Prototype
