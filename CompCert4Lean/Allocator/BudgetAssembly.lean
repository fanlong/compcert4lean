import CompCert4Lean.Allocator.ShapeProof
import CompCert4Lean.Allocator.EmissionObligations
import CompCert4Lean.Allocator.XTLEdgeProof
import CompCert4Lean.Allocator.MoveSideProof
import CompCert4Lean.Allocator.IncomingProof
import CompCert4Lean.Allocator.DstsNodupProof
import CompCert4Lean.Allocator.TempsDeadProof
import CompCert4Lean.Allocator.MoveBlockProof
import CompCert4Lean.Allocator.CallKeysProof
import CompCert4Lean.Allocator.KeyFinishProof
import CompCert4Lean.Allocator.StartChainsProof
import CompCert4Lean.Allocator.KeyFinishLive
import CompCert4Lean.Allocator.MoveKeysProof
import CompCert4Lean.Allocator.CoreFactsProof
import CompCert4Lean.Allocator.MoveRootsProof
import CompCert4Lean.Allocator.MoveChainProof
import CompCert4Lean.Allocator.KilledDeadProof
import CompCert4Lean.Allocator.CallShapesProof
import CompCert4Lean.Allocator.KeyTypesShapes
import CompCert4Lean.Allocator.KeyTypesEnd

/-!
# `BudgetObligation` from the proved fields and the remaining premises

`budget_of_open` assembles `BudgetObligations.BudgetObligation` from

* `EmissionObligations.pairs`, `XTLEdge.xtl_edge` and `EmissionObligations.split_long`;
* `MoveBlock.move_ok` for `BSmove` and the thirteen `ShapeProof` `_field` theorems, with
  `MoveStepFacts` from `MoveStep`, and
  `MoveSideFacts` from `MoveSideProof` (`TempsDead` for I-c, `DstsNodup` for I-d);
* `MoveKeysProof.moveKeys_of` for the `Omove` key trace, with `MoveRootsProof.moveRoots` and
  `MoveChainProof.moveChain`;
* `keysFit` (`KeyFinish.KeysFit`) from `KeyTypesShapes.terminalAll`, `KeyTypesEnd.endTypedAll` and
  `OpenBudget.slotFlow`;
* the open premises collected in `OpenBudget`.
-/

namespace CompCert4Lean.Allocator.BudgetAssembly

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Allocator.BudgetObligations
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- The premises `BudgetObligation` still rests on. -/
structure OpenBudget (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop where
  /-- An operation's or load's destination is live after it in the final liveness
  (`CoreFactsProof.LiveDest`, the open part of `KeyFinish.CoreFacts`; the rest is
  `CoreFactsProof.coreArgs`). Owner: aa078b6, pending the coordinator's choice between a
  lower-bound proof and an allocator change. -/
  liveDest : CoreFactsProof.LiveDest cfg context f
  /-- A move into a slot-coloured variable carries a value of the variable's own type
  (`KeyTypesStart.SlotFlowAll`, the open part of `KeyFinish.KeysFit`; `keysFit` proves the rest).
  Owner: af511b (alloc-webs). -/
  slotFlow : KeyFinish.SimpleBuiltins f → KeyTypesStart.SlotFlowAll cfg context f env
  /-- Debug-annotation operands keep their keys (`KeyFinish.DebugKeys`). Owner: alloc-shapes
  (aad2534). -/
  debugKeys : KeyFinish.DebugKeys cfg context f env

/-- **`KeysFit`** from `KeyTypesShapes.terminalAll`, `KeyTypesEnd.endTypedAll` and the open
`OpenBudget.slotFlow` (`KeyTypesStart.keysFit`). -/
theorem keysFit {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hsimple : KeyFinish.SimpleBuiltins f) (O : OpenBudget cfg context f env) :
    KeyFinish.KeysFit cfg context f env :=
  KeyTypesStart.keysFit cfg context f env (KeyTypesShapes.terminalAll cfg context f)
    (KeyTypesEnd.endTypedAll cfg context f) (O.slotFlow hsimple)

/-- `ShapeKeys` from the open premises (`KeyFinish.shapeKeys_of`) and the proved ones:
`KeyFinishProof.rootDefs`, `defChains`, `ShapeWebsProof.defWebs`,
`OperandChainsProof.writtenOperands'`, `StartChainsProof.startChains`,
`KeyFinishLive.clobberDead` and `KeyFinishLive.terminal`. -/
theorem shapeKeys {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : KeyFinish.SimpleBuiltins f) (O : OpenBudget cfg context f env) :
    ShapeKeys.ShapeKeys cfg context f env :=
  KeyFinish.shapeKeys_of htype hsimple (KeyFinishProof.rootDefs cfg context f)
    (KeyFinishProof.defChains cfg context f) (KeyFinishLive.clobberDead cfg context f)
    (KeyFinishLive.terminal cfg context f)
    (ShapeWebsProof.defWebs cfg context f) (OperandChainsProof.writtenOperands' cfg context f)
    (StartChainsProof.startChains cfg context f) (KilledDeadProof.killedDead cfg context f) (CoreFactsProof.coreFacts_of O.liveDest) (keysFit hsimple O)

/-- `CallKeys` from the open premises (`KeyFinish.callKeys_of`) and the proved ones. -/
theorem callKeys {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : KeyFinish.SimpleBuiltins f) (O : OpenBudget cfg context f env) :
    CallPremises.CallKeys cfg context f env :=
  KeyFinish.callKeys_of htype hsimple (KeyFinishProof.rootDefs cfg context f)
    (KeyFinishProof.defChains cfg context f) (KeyFinishLive.clobberDead cfg context f)
    (KeyFinishLive.terminal cfg context f)
    (ShapeWebsProof.defWebs cfg context f) (OperandChainsProof.writtenOperands' cfg context f)
    (StartChainsProof.startChains cfg context f) (CallShapesProof.callShapes cfg context f) O.debugKeys (keysFit hsimple O)

theorem moveSideFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    : ShapeKeys.MoveSideFacts cfg context f :=
  MoveSideProof.moveSideFacts_of MoveSideProof.liveAvoidFacts'
    (MoveSideProof.mentionAvoidFacts IncomingProof.incomingFacts MoveSideProof.unfixedColourFacts
      MoveSideProof.fixedKindsFacts) TempsDead.tempsDeadFacts DstsNodup.dstsNodupFacts MoveSideProof.moveRegFacts

/-- **`BudgetObligation` from the open premises.** -/
theorem budget_of_open {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hwin : X86_64.Archi.win64 cfg = false)
    (htype : RTLtyping.type_function cfg f = .OK env) (hsimple : KeyFinish.SimpleBuiltins f)
    (O : OpenBudget cfg context f env) : BudgetObligation cfg context f env := by
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have P := ShapeProof.Premises.of moveSideFacts (shapeKeys htype hsimple O)
  exact
    { pairs := EmissionObligations.pairs cfg context f
      xtl_edge := XTLEdge.xtl_edge
      nop := ShapeProof.nop_field P
      move := MoveBlock.move_ok P.moves P.side
        (MoveKeysProof.moveKeys_of htype (MoveRootsProof.moveRoots cfg context f)
          (MoveChainProof.moveChain cfg context f) (keysFit hsimple O))
      op := ShapeProof.op_field P
      opdead := ShapeProof.opdead_field P
      load := ShapeProof.load_field P
      loaddead := ShapeProof.loaddead_field P
      store := ShapeProof.store_field P
      call := ShapeProof.call_field P (callKeys htype hsimple O)
      tailcall := ShapeProof.tailcall_field P (callKeys htype hsimple O) hwt hwin
      builtin := ShapeProof.builtin_field P (callKeys htype hsimple O)
      cond := ShapeProof.cond_field P
      jumptable := ShapeProof.jumptable_field P
      return_none := ShapeProof.return_none_field P
      return_some := ShapeProof.return_some_field P
      split_long := EmissionObligations.split_long cfg context f env }

end CompCert4Lean.Allocator.BudgetAssembly
