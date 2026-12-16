import CompCert4Lean.Allocator.Complete.ShapeProof
import CompCert4Lean.Allocator.Complete.EmissionObligations
import CompCert4Lean.Allocator.Complete.XTLEdgeProof
import CompCert4Lean.Allocator.Complete.MoveSideProof
import CompCert4Lean.Allocator.Complete.IncomingProof
import CompCert4Lean.Allocator.Complete.DstsNodupProof
import CompCert4Lean.Allocator.Complete.TempsDeadProof
import CompCert4Lean.Allocator.Complete.MoveBlockProof
import CompCert4Lean.Allocator.Complete.CallKeysProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.StartChainsProof
import CompCert4Lean.Allocator.Complete.KeyFinishLive
import CompCert4Lean.Allocator.Complete.MoveKeysProof
import CompCert4Lean.Allocator.Complete.CoreFactsProof
import CompCert4Lean.Allocator.Complete.MoveRootsProof
import CompCert4Lean.Allocator.Complete.MoveChainProof
import CompCert4Lean.Allocator.Complete.KilledDeadProof
import CompCert4Lean.Allocator.Complete.CallShapesProof
import CompCert4Lean.Allocator.Complete.KeyTypesShapes
import CompCert4Lean.Allocator.Complete.KeyTypesEnd
import CompCert4Lean.Allocator.Complete.LiveDestProof
import CompCert4Lean.Allocator.Complete.DebugKeysProof
import CompCert4Lean.Allocator.Complete.SlotFlowBuild

/-!
# `BudgetObligation` from the proved fields and the remaining premises

`budget_obligation` assembles `BudgetObligations.BudgetObligation`, under `SimpleBuiltins`, from

* `EmissionObligations.pairs`, `XTLEdge.xtl_edge` and `EmissionObligations.split_long`;
* `MoveBlock.move_ok` for `BSmove` and the thirteen `ShapeProof` `_field` theorems, with
  `MoveStepFacts` from `MoveStep`, and
  `MoveSideFacts` from `MoveSideProof` (`TempsDead` for I-c, `DstsNodup` for I-d);
* `MoveKeysProof.moveKeys_of` for the `Omove` key trace, with `MoveRootsProof.moveRoots` and
  `MoveChainProof.moveChain`;
* `keysFit` (`KeyFinish.KeysFit`) from `KeyTypesShapes.terminalAll`, `KeyTypesEnd.endTypedAll` and
  `SlotFlowBuild.slotFlow`.

No premise is open.
-/

namespace CompCert4Lean.Allocator.Complete.BudgetAssembly

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.AllocationComplete
open CompCert4Lean.Allocator.Complete.BudgetObligations
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- **`KeysFit`** from `KeyTypesShapes.terminalAll`, `KeyTypesEnd.endTypedAll` and
`SlotFlowBuild.slotFlow` (`KeyTypesStart.keysFit`). -/
theorem keysFit {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hsimple : KeyFinish.SimpleBuiltins f) :
    KeyFinish.KeysFit cfg context f env :=
  KeyTypesStart.keysFit cfg context f env (KeyTypesShapes.terminalAll cfg context f)
    (KeyTypesEnd.endTypedAll cfg context f) (SlotFlowBuild.slotFlow cfg context f env hsimple)

/-- `ShapeKeys` (`KeyFinish.shapeKeys_of`) from
`KeyFinishProof.rootDefs`, `defChains`, `ShapeWebsProof.defWebs`,
`OperandChainsProof.writtenOperands'`, `StartChainsProof.startChains`,
`KeyFinishLive.clobberDead` and `KeyFinishLive.terminal`. -/
theorem shapeKeys {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    ShapeKeys.ShapeKeys cfg context f env :=
  KeyFinish.shapeKeys_of htype hsimple (KeyFinishProof.rootDefs cfg context f)
    (KeyFinishProof.defChains cfg context f) (KeyFinishLive.clobberDead cfg context f)
    (KeyFinishLive.terminal cfg context f)
    (ShapeWebsProof.defWebs cfg context f) (OperandChainsProof.writtenOperands' cfg context f)
    (StartChainsProof.startChains cfg context f) (KilledDeadProof.killedDead cfg context f) (CoreFactsProof.coreFacts_of (LiveDestProof.liveDest cfg context f)) (keysFit hsimple)

/-- `CallKeys` (`KeyFinish.callKeys_of`) from the proved premises. -/
theorem callKeys {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : KeyFinish.SimpleBuiltins f) :
    CallPremises.CallKeys cfg context f env :=
  KeyFinish.callKeys_of htype hsimple (KeyFinishProof.rootDefs cfg context f)
    (KeyFinishProof.defChains cfg context f) (KeyFinishLive.clobberDead cfg context f)
    (KeyFinishLive.terminal cfg context f)
    (ShapeWebsProof.defWebs cfg context f) (OperandChainsProof.writtenOperands' cfg context f)
    (StartChainsProof.startChains cfg context f) (CallShapesProof.callShapes cfg context f) (DebugKeysProof.debugKeys cfg context f env) (keysFit hsimple)

theorem moveSideFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    : ShapeKeys.MoveSideFacts cfg context f :=
  MoveSideProof.moveSideFacts_of MoveSideProof.liveAvoidFacts'
    (MoveSideProof.mentionAvoidFacts IncomingProof.incomingFacts MoveSideProof.unfixedColourFacts
      MoveSideProof.fixedKindsFacts) TempsDead.tempsDeadFacts DstsNodup.dstsNodupFacts MoveSideProof.moveRegFacts

/-- **`BudgetObligation`**, under `SimpleBuiltins` and the System V profile. -/
theorem budget_obligation {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hwin : X86_64.Archi.win64 cfg = false)
    (htype : RTLtyping.type_function cfg f = .OK env) (hsimple : KeyFinish.SimpleBuiltins f) :
    BudgetObligation cfg context f env := by
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have P := ShapeProof.Premises.of moveSideFacts (shapeKeys (context := context) htype hsimple)
  exact
    { pairs := EmissionObligations.pairs cfg context f
      xtl_edge := XTLEdge.xtl_edge
      nop := ShapeProof.nop_field P
      move := MoveBlock.move_ok P.moves P.side
        (MoveKeysProof.moveKeys_of htype (MoveRootsProof.moveRoots cfg context f)
          (MoveChainProof.moveChain cfg context f) (keysFit (context := context) hsimple))
      op := ShapeProof.op_field P
      opdead := ShapeProof.opdead_field P
      load := ShapeProof.load_field P
      loaddead := ShapeProof.loaddead_field P
      store := ShapeProof.store_field P
      call := ShapeProof.call_field P (callKeys (context := context) htype hsimple)
      tailcall := ShapeProof.tailcall_field P (callKeys (context := context) htype hsimple) hwt hwin
      builtin := ShapeProof.builtin_field P (callKeys (context := context) htype hsimple)
      cond := ShapeProof.cond_field P
      jumptable := ShapeProof.jumptable_field P
      return_none := ShapeProof.return_none_field P
      return_some := ShapeProof.return_some_field P
      split_long := EmissionObligations.split_long cfg context f env }

end CompCert4Lean.Allocator.Complete.BudgetAssembly
