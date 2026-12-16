import CompCert4Lean.Allocator.Complete.D1Glue
import CompCert4Lean.Allocator.Complete.DegenerateBuild

set_option autoImplicit false

/-!
# D1 in `degenerate_of_build`'s form

`hD1_build` is `D1Glue.hD1_of` with the class bound, irreflexivity and live readers discharged by
`DegenerateBuild` and `LiveReadersBuild`, quantified over the frames of the round.
-/

namespace CompCert4Lean.Allocator.Complete.D1Build

open CompCert4Lean.Allocator.Complete D1Kinds DegenerateOfPeeling InterferenceSound Colorability Degenerate
open Backend

theorem hD1_build (hall : D1For fun _ => True) {cfg : Config.CompilerConfig}
    {context : AllocationContext} {source : RTL.function} {types : RTLtyping.regenv}
    {initial : XFunction} {L0 : Liveness} {spilled : IndexSet} {round n : Nat} {F : XFunction}
    {L : Liveness}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L)
    (hfits : BuiltinFitsStrict.builtinFitsStrict context types source = true)
    (hadm : reservedAdmissible context) (hsimple : KeyFinish.SimpleBuiltins source)
    (hsp : KeyTypesEnd.SpillOK (eliminateDeadCode initial L0).1 spilled)
    (hop : ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, ∀ o first rest r, x = .op o (first :: rest) r →
        twoAddress o = true → first ≠ r → fixedStack (eliminateDeadCode initial L0).1 first = false) :
    ∀ fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled
        (SpillTraversal.roundAge round),
      ∀ u : Nat, Members F (buildInterference cfg F L) u →
      DegenerateGlue.LocalSomewhere (eliminateDeadCode initial L0).1 F spilled
        (SpillTraversal.roundAge round) fr.runs L u →
      ∃ W : List Nat, W.Nodup ∧
        W.length < (selectPool context (nodeClass F (buildInterference cfg F L) u)).length ∧
        ∀ rank w, Adj (buildInterference cfg F L) u w →
          competes context F (buildInterference cfg F L) rank
            (nodeClass F (buildInterference cfg F L) u) u w = true → w ∈ W := fun fr =>
  D1Glue.hD1_of hall htypes hinit hL0 hround hL hfits hadm hsimple hsp fr
    (LiveReadersBuild.liveReaders_of_build htypes hinit hL0 hround fr hL)
    (fun u hm => DegenerateBuild.cap9_of_class hadm (DegenerateBuild.class_ne_two hm.2.2
      (DegenerateBuild.stackOnly_false htypes hinit hround hop u hm)))
    (DegenerateBuild.irr htypes hinit hround hL)

end CompCert4Lean.Allocator.Complete.D1Build
