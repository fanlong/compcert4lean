import CompCert4Lean.Allocator.D1Build
import CompCert4Lean.Allocator.OpFirstArg

set_option autoImplicit false

/-!
# `Degenerate` for every round of the spill loop

`degenerate_spill` is `DegenerateBuild.degenerate_of_build` with (D1) from `D1Build.hD1_build`
and the original-operation premise from `OpFirstArg.o_op_first`: its one proof hypothesis is
the D1 kinds, `hall`.
-/

namespace CompCert4Lean.Allocator.RoundDegenerate

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Colorability Degenerate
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

end Spill

end CompCert4Lean.Allocator.RoundDegenerate
