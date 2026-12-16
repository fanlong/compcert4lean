import CompCert4Lean.Allocator.Complete.D1Build
import CompCert4Lean.Allocator.Complete.OpFirstArg
import CompCert4Lean.Allocator.Complete.SpillEmpty
import CompCert4Lean.Allocator.Complete.RegallocComplete

set_option autoImplicit false

/-!
# `Degenerate` for every round of the spill loop

`degenerate_spill` is `DegenerateBuild.degenerate_of_build` with (D1) from `D1Build.hD1_build`
and the original-operation premise from `OpFirstArg.o_op_first`: its one proof hypothesis is
the D1 kinds, `hall`. Round 0 colors the original function itself, which is the spill round
with nothing spilled (`SpillEmpty.insertSpills_empty`), so `degenerate_zero` follows. Together
they give `RegallocComplete.Obligations` (`obligations`) from `hall`.
-/

namespace CompCert4Lean.Allocator.Complete.RoundDegenerate

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate
open CompCert4Lean.Backend

section Spill
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction} {L0 : Liveness} {spilled : IndexSet} {round n : Nat} {F : XFunction}
  {L : Liveness}

/-- **`Degenerate` for a spill round**, from the D1 kinds. -/
theorem degenerate_spill (context : AllocationContext) (hall : D1Kinds.D1For fun _ => True)
    (hadm : reservedAdmissible context)
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L)
    (hfits : BuiltinFitsStrict.builtinFitsStrict context types source = true)
    (hsimple : KeyFinish.SimpleBuiltins source)
    (hsp : KeyTypesEnd.SpillOK (eliminateDeadCode initial L0).1 spilled) :
    Degenerate context F (buildInterference cfg F L) :=
  have hop := OpFirstArg.o_op_first htypes hinit L0
  DegenerateBuild.degenerate_of_build context hadm htypes hinit hL0 hround hL hop
    (D1Build.hD1_build hall htypes hinit hL0 hround hL hfits hadm hsimple hsp hop)

/-- **`Degenerate` for round 0**, the original function itself. -/
theorem degenerate_zero (context : AllocationContext) (hall : D1Kinds.D1For fun _ => True)
    (hadm : reservedAdmissible context)
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hL : analyzeLiveness (eliminateDeadCode initial L0).1 = .ok L)
    (hfits : BuiltinFitsStrict.builtinFitsStrict context types source = true)
    (hsimple : KeyFinish.SimpleBuiltins source) :
    Degenerate context (eliminateDeadCode initial L0).1
      (buildInterference cfg (eliminateDeadCode initial L0).1 L) := by
  have hwt := RTLtyping.type_function_correct cfg source types htypes
  have hinitial := Outcome.of_ok (buildXTL_spec cfg source types hwt) hinit
  obtain ⟨hwf, hno, -⟩ := eliminateDeadCode_wf initial L0 hinitial.1 hinitial.2.1
  obtain ⟨⟨F, n⟩, h1, -⟩ := RegallocComplete.round_function_ok _ hwf hno 1 {}
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false] at h1
  have hF := SpillEmpty.insertSpills_empty (MemberOrigin.predWF_O htypes hinit L0) hno h1
  subst hF
  exact degenerate_spill context hall hadm htypes hinit hL0 h1 hL hfits hsimple
    (fun v hv => by simp at hv)

end Spill

/-- **The allocator's open obligation, from the D1 kinds.** Every round's interference graph is
`Degenerate`: round 0 by `degenerate_zero`, later rounds by `degenerate_spill`, whose spilled
set is original (`RoundInv`) and fixed to no machine register (`SpillFix`). -/
theorem obligations (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (hall : D1Kinds.D1For fun _ => True) (hadm : reservedAdmissible context)
    (hfits : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BuiltinFitsStrict.builtinFitsStrict context env f = true)
    (hsimple : KeyFinish.SimpleBuiltins f) : RegallocComplete.Obligations cfg context f := by
  refine ⟨fun env original dead htype horig round spilled function reused l hreach hl => ?_⟩
  obtain ⟨initial, liveness, hb, hl0, hd⟩ := horig
  have ho : original = (eliminateDeadCode initial liveness).1 := by rw [hd]
  subst ho
  have h1 := hreach.2
  by_cases hr : (round == 0) = true
  · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact degenerate_zero context hall hadm htype hb hl0 hl (hfits env htype) hsimple
  · simp only [hr, Bool.false_eq_true, ite_false] at h1
    exact degenerate_spill context hall hadm htype hb hl0 h1 hl (hfits env htype) hsimple
      fun v hv => ⟨hreach.1.1.1 v hv, fun ⟨m, hm⟩ => hreach.1.2 v hv m hm⟩

end CompCert4Lean.Allocator.Complete.RoundDegenerate
