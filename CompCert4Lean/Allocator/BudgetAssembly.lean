import CompCert4Lean.Allocator.ShapeProof
import CompCert4Lean.Allocator.EmissionObligations
import CompCert4Lean.Allocator.XTLEdgeProof
import CompCert4Lean.Allocator.MoveSideProof
import CompCert4Lean.Allocator.IncomingProof

/-!
# `BudgetObligation` from the proved fields and the remaining premises

`budget_of_open` assembles `BudgetObligations.BudgetObligation` from

* `EmissionObligations.pairs`, `XTLEdge.xtl_edge` and `EmissionObligations.split_long`;
* the thirteen `ShapeProof` `_field` theorems, with `MoveStepFacts` from `MoveStep`, and
  `MoveSideFacts` from `MoveSideProof` except its parallel-move facts;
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
  /-- Parallel-move temporaries are dead after the move (`MoveSideFacts`, I-c). -/
  tempsDead : MoveSideProof.TempsDeadFacts cfg context f
  /-- Parallel-move destinations are distinct (`MoveSideFacts`, I-d). -/
  dstsNodup : MoveSideProof.DstsNodupFacts cfg context f
  /-- The `BSmove` field (RTL `Omove` blocks), which `ShapeKeys` does not cover. -/
  move : ∀ (A : Annotated cfg context f) n src dst mv s, A.code n = some (.BSmove src dst mv s) →
    ∃ M, MapWithin (subst_reg dst src) (A.after n) M ∧ MovesWithin env mv M (A.before n)

theorem moveSideFacts {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (htemps : MoveSideProof.TempsDeadFacts cfg context f)
    (hnodup : MoveSideProof.DstsNodupFacts cfg context f) : ShapeKeys.MoveSideFacts cfg context f :=
  MoveSideProof.moveSideFacts_of MoveSideProof.liveAvoidFacts'
    (MoveSideProof.mentionAvoidFacts IncomingProof.incomingFacts MoveSideProof.unfixedColourFacts
      MoveSideProof.fixedKindsFacts) htemps hnodup MoveSideProof.moveRegFacts

/-- **`BudgetObligation` from the open premises.** -/
theorem budget_of_open {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hwin : X86_64.Archi.win64 cfg = false)
    (htype : RTLtyping.type_function cfg f = .OK env) (O : OpenBudget cfg context f env) :
    BudgetObligation cfg context f env := by
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have P := ShapeProof.Premises.of (moveSideFacts O.tempsDead O.dstsNodup) O.keys
  exact
    { pairs := EmissionObligations.pairs cfg context f
      xtl_edge := XTLEdge.xtl_edge
      nop := ShapeProof.nop_field P
      move := O.move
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
