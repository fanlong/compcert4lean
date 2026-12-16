import CompCert4Lean.Prototype.AllocationReport
import CompCert4Lean.Allocator.Complete.Demand
import CompCert4Lean.Backend.AllocationComplete
import CompCert4Lean.Allocator.Complete.BudgetAnnotation
import CompCert4Lean.Allocator.Complete.AsmgenReady
import CompCert4Lean.Allocator.Complete.AsmgenSupport
import CompCert4Lean.Allocator.Complete.FunctionChecks
import CompCert4Lean.Allocator.Complete.BridgeCompat
import CompCert4Lean.Allocator.Complete.BuiltinReadiness
import CompCert4Lean.Allocator.Complete.BuiltinShapesPipeline
import CompCert4Lean.Allocator.Complete.BuiltinShapesSimplExpr

/-! `--allocator-report` and `--unspillable-demand` for the completeness pipeline
(`--allocator=complete`): the allocator of `Allocator/Complete`, the fuel-free
validator, and per-function probes of the completeness premises. -/

namespace CompCert4Lean.Prototype.Complete

open Lean Backend Common.AST Cfrontend

/-- Per-function frontend premises of the builtin-readiness chain:
`cminorReady` (`FrontReady`), `cminorOK` (`CminorProgramOK`), `variadicNoinline` and
`csyntaxReady` (`CsyntaxReadyProgram`). -/
abbrev FrontFlags := Lib.Maps.PTree.t (Bool × Bool × Bool × Bool)

def reportPipeline (configuration : Config.CompilerConfig) (inlining : Inlining.InliningConfig)
    (source : Csyntax.program) (fresh : SimplExpr.FreshIdentContext) :
    Except String (RTL.program × FrontFlags) := do
  let options := configuration.options
  let clight ← reportResult (SimplExpr.transl_program fresh source)
  let clight ← reportResult (SimplLocals.transf_program configuration clight)
  let csharp ← reportResult (Cshmgen.transl_program clight)
  let cminor ← reportResult (Cminorgen.transl_program csharp)
  let selected ← reportResult (Selection.sel_program configuration (selectionForComplete configuration) cminor)
  let rtl ← reportResult (RTLgen.transl_program selected)
  let defmap := prog_defmap cminor
  let sourceDefmap := prog_defmap (Ctypes.program_of_program source)
  let flags : FrontFlags := cminor.prog_defs.foldl (fun flags (identifier, definition) =>
    match definition with
    | .Gfun (.Internal function) =>
        let variadic := match Lib.Maps.PTree.get identifier (prog_defmap rtl) with
          | some (.Gfun (.Internal rtlFunction)) =>
              Allocator.Complete.BuiltinShapesPipeline.variadicNoinlineFun inlining identifier rtlFunction
          | _ => true
        let csyntax := match Lib.Maps.PTree.get identifier sourceDefmap with
          | some (.Gfun (.Internal sourceFunction)) =>
              Allocator.Complete.BuiltinShapesSimplExpr.cyStmtReady sourceDefmap
                sourceFunction.fn_callconv.cc_vararg.isSome sourceFunction.fn_body
          | _ => true
        Lib.Maps.PTree.set identifier
          (Allocator.Complete.BuiltinShapesPipeline.cminorFunReady defmap function,
            SelectionSupportedOps.cminorStmtOK function.fn_body, variadic, csyntax) flags
    | _ => flags) (Lib.Maps.PTree.empty _)
  let rtl := if options.optimTailcalls then Tailcall.transf_program configuration rtl else rtl
  let rtl ← reportResult (Inlining.transf_program inlining rtl)
  let rtl := Renumber.transf_program rtl
  let rtl := if options.optimConstprop then
    Renumber.transf_program (Constprop.transf_program true configuration rtl) else rtl
  let rtl ← reportResult (if options.optimCSE then CSE.transf_program configuration rtl else .OK rtl)
  let rtl ← reportResult (if options.optimRedundancy then Deadcode.transf_program configuration rtl else .OK rtl)
  let rtl ← reportResult (Unusedglob.transform_program rtl)
  pure (rtl, flags)

def reportRTL (configuration : Config.CompilerConfig) (inlining : Inlining.InliningConfig)
    (source : Csyntax.program) (fresh : SimplExpr.FreshIdentContext) : Except String RTL.program :=
  Prod.fst <$> reportPipeline configuration inlining source fresh

/-- Diagnostic: per-function, per-round unspillable register demand (no allocation change). -/
def demandReport (configuration : Config.CompilerConfig) (inlining : Inlining.InliningConfig)
    (context : Allocator.AllocationContext)
    (source : Csyntax.program) (fresh : SimplExpr.FreshIdentContext) : Except String Json := do
  let rtl ← reportRTL configuration inlining source fresh
  let mut reports := #[]
  for (identifier, definition) in rtl.prog_defs do
    if let .Gfun (.Internal function) := definition then
      let rounds := match Allocator.Complete.Demand.measure configuration context function with
        | .ok rounds => .arr (rounds.map Allocator.Complete.Demand.roundJson)
        | .error message => .str message
      reports := reports.push (.mkObj [
        ("identifier", toJson (Allocator.Complete.regKey identifier)), ("rounds", rounds)])
  return .arr reports

def allocationReport (configuration : Config.CompilerConfig) (inlining : Inlining.InliningConfig)
    (context : Allocator.AllocationContext)
    (source : Csyntax.program) (fresh : SimplExpr.FreshIdentContext) : Except String Json := do
  let (rtl, flags) ← reportPipeline configuration inlining source fresh
  let mut reports := #[]
  for (identifier, definition) in rtl.prog_defs do
    if let .Gfun (.Internal function) := definition then
      let front := match Lib.Maps.PTree.get identifier flags with
        | some (ready, ok, variadic, csyntax) => [("cminorReady", toJson ready),
            ("cminorOK", toJson ok), ("variadicNoinline", toJson variadic),
            ("csyntaxReady", toJson csyntax)]
        | none => [("cminorReady", Json.null), ("cminorOK", Json.null),
            ("variadicNoinline", Json.null), ("csyntaxReady", Json.null)]
      let (target, stats) ← Allocator.Complete.allocate configuration context function
      let types ← reportResult (RTLtyping.type_function configuration function)
      let _ ← reportResult (Allocation.check_function true configuration function target types)
      let probe := AllocationComplete.monotonicityProbe configuration function target types
      let budget := match Allocator.Complete.BudgetAnnotation.checkAllocation configuration context function with
        | .ok problems => problems
        | .error message => [message]
      let ready := Allocator.Complete.AsmgenReady.AsmgenReady configuration target
      let supported := Allocator.Complete.AsmgenReady.RTLSupported function
      let enumerateOK := Allocator.Complete.AsmgenReady.enumerateB enumeration target
      let frameFits := Allocator.Complete.AsmgenReady.frameB configuration enumeration target
      let codeFits := Allocator.Complete.AsmgenReady.codeB configuration enumeration target
      let codeSize := match Allocator.Complete.AsmgenReady.stackingInput configuration enumeration target with
        | some linear => match Stacking.transf_function configuration linear with
          | .OK mach => match X86.Asmgen.transl_function mach with
            | .OK asm => toJson asm.fn_code.length
            | .Error _ => Json.null
          | .Error _ => Json.null
        | none => Json.null
      let frameSize := match Allocator.Complete.AsmgenReady.stackingInput configuration enumeration target with
        | some linear => toJson (Foundation.Numbers.Rocq.Coq.intOfZ
            (X86.Stacklayout.make_env configuration
              (Bounds.function_bounds configuration linear)).fe_size)
        | none => Json.null
      let builtinsOK := Allocator.Complete.BridgeLTL.LTLBuiltinsOK target
      let builtinsReady := Allocator.Complete.BridgeAllocation.rtlBuiltinsReadyB function types
      let shapesReady := Allocator.Complete.BuiltinReadiness.shapesReadyB function
      let basesReady := Allocator.Complete.BuiltinReadiness.basesReadyB function types
      let unready := match Allocator.Complete.AsmgenReady.firstUnready configuration target with
        | some (pc, _) => toJson (Allocator.Complete.regKey pc)
        | none => Json.null
      let downstream : Except String Bool := do
        let linear ← reportResult (Linearize.transf_function true enumeration
          (Tunneling.tunnel_function target))
        let linear := CleanupLabels.transf_function linear
        let mach ← reportResult (Stacking.transf_function configuration linear)
        let asm ← reportResult (X86.Asmgen.transf_function mach)
        pure (Allocator.Complete.BridgeCompat.asmFunctionCompatible asm)
      let (downstream, bridge) := match downstream with
        | .ok compatible => (Json.str "ok", toJson compatible)
        | .error message => (Json.str message, Json.null)
      let moves := (Lib.Maps.PTree.elements target.fn_code).foldl (fun count (_, block) =>
        block.foldl (fun count instruction => match instruction with
          | .Lop .Omove _ _ => count + 1
          | _ => count) count) 0
      reports := reports.push (Json.mkObj ([
        ("identifier", toJson (Allocator.Complete.regKey identifier)),
        ("spills", toJson stats.spills), ("reloads", toJson stats.reloads),
        ("moves", toJson moves), ("stackWords", toJson stats.stackWords),
        ("rounds", toJson stats.rounds), ("reloadsReused", toJson stats.reloadsReused),
        ("coalesced", toJson stats.coalesced), ("movesRemoved", toJson stats.movesRemoved),
        ("monotonicityProblems", toJson probe), ("budgetProblems", toJson budget),
        ("asmgenReady", toJson ready), ("rtlSupported", toJson supported), ("firstUnready", unready), ("downstream", downstream),
        ("enumerateOK", toJson enumerateOK), ("frameFits", toJson frameFits),
        ("frameSize", frameSize), ("codeFits", toJson codeFits), ("codeSize", codeSize),
        ("bridgeCompatible", bridge), ("ltlBuiltinsOK", toJson builtinsOK),
        ("rtlBuiltinsReady", toJson builtinsReady),
        ("builtinShapesReady", toJson shapesReady), ("builtinBasesOK", toJson basesReady)] ++ front))
  return .arr reports

end CompCert4Lean.Prototype.Complete
