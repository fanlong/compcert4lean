import CompCert4Lean.Allocator.ShapeProof
import CompCert4Lean.Allocator.EmissionObligations
import CompCert4Lean.Allocator.XTLEdgeProof
import CompCert4Lean.Allocator.MoveSideProof
import CompCert4Lean.Allocator.IncomingProof
import CompCert4Lean.Allocator.DstsNodupProof
import CompCert4Lean.Allocator.TempsDeadProof
import CompCert4Lean.Allocator.MoveBlockProof
import CompCert4Lean.Allocator.MoveKeysProof

/-!
# `BudgetObligation` from the proved fields and the remaining premises

`budget_of_open` assembles `BudgetObligations.BudgetObligation` from

* `EmissionObligations.pairs`, `XTLEdge.xtl_edge` and `EmissionObligations.split_long`;
* `MoveBlock.move_ok` for `BSmove` and the thirteen `ShapeProof` `_field` theorems, with
  `MoveStepFacts` from `MoveStep`, and
  `MoveSideFacts` from `MoveSideProof` (`TempsDead` for I-c, `DstsNodup` for I-d);
* `MoveKeysProof.moveKeys_of` for the `Omove` key trace;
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
  /-- The key trace of the non-call blocks. -/
  keys : ShapeKeys.ShapeKeys cfg context f env
  /-- The key part of call, tail-call and builtin blocks. -/
  callKeys : CallPremises.CallKeys cfg context f env
  /-- The key types of every block (`KeyFinish.KeysFit`), shared by `ShapeKeys` and
  `MoveKeysProof.moveKeys_of`. -/
  keysFit : KeyFinish.KeysFit cfg context f env
  /-- `Omove` blocks define only `dst`'s roots (`MoveKeysProof.MoveRoots`). -/
  moveRoots : MoveKeysProof.MoveRoots cfg context f
  /-- `Omove` blocks carry `src`'s key along their moves (`MoveKeysProof.MoveChain`). -/
  moveChain : MoveKeysProof.MoveChain cfg context f

theorem moveSideFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    : ShapeKeys.MoveSideFacts cfg context f :=
  MoveSideProof.moveSideFacts_of MoveSideProof.liveAvoidFacts'
    (MoveSideProof.mentionAvoidFacts IncomingProof.incomingFacts MoveSideProof.unfixedColourFacts
      MoveSideProof.fixedKindsFacts) TempsDead.tempsDeadFacts DstsNodup.dstsNodupFacts MoveSideProof.moveRegFacts

/-- **`BudgetObligation` from the open premises.** -/
theorem budget_of_open {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hwin : X86_64.Archi.win64 cfg = false)
    (htype : RTLtyping.type_function cfg f = .OK env) (O : OpenBudget cfg context f env) :
    BudgetObligation cfg context f env := by
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have P := ShapeProof.Premises.of moveSideFacts O.keys
  exact
    { pairs := EmissionObligations.pairs cfg context f
      xtl_edge := XTLEdge.xtl_edge
      nop := ShapeProof.nop_field P
      move := MoveBlock.move_ok P.moves P.side
        (MoveKeysProof.moveKeys_of htype O.moveRoots O.moveChain O.keysFit)
      op := ShapeProof.op_field P
      opdead := ShapeProof.opdead_field P
      load := ShapeProof.load_field P
      loaddead := ShapeProof.loaddead_field P
      store := ShapeProof.store_field P
      call := ShapeProof.call_field P O.callKeys
      tailcall := ShapeProof.tailcall_field P O.callKeys hwt hwin
      builtin := ShapeProof.builtin_field P O.callKeys
      cond := ShapeProof.cond_field P
      jumptable := ShapeProof.jumptable_field P
      return_none := ShapeProof.return_none_field P
      return_some := ShapeProof.return_some_field P
      split_long := EmissionObligations.split_long cfg context f env }

end CompCert4Lean.Allocator.BudgetAssembly
