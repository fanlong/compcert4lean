import CompCert4Lean.Allocator.LTLReady
import CompCert4Lean.Allocator.SlotBuild
import CompCert4Lean.Allocator.RegallocComplete

/-!
# The colouring facts hold for every spill round

`LTLReady.ColoringFacts` asks that interfering stack-fixed variables have disjoint slots in each
round function. `coloringFacts` proves it from `buildXTL`'s block structure (`SlotBuild`), which
dead-code elimination and spill insertion keep (`SlotShape.dce_slot`,
`SlotShape.insertSpills_slot`). So `allocate_errors_colour` drops the premise from
`LTLReady.allocate_errors_ready`: on well-typed input, `allocate` fails only with one of the
select phase's colouring failures. For the same reason `emissionObligation` discharges
`RegallocComplete.EmissionObligation`, and `obligations_of` builds `RegallocComplete.Obligations`
from its colouring and budget fields alone.
-/

namespace CompCert4Lean.Allocator.EmitReady

open CompCert4Lean.Allocator ColoringProper LivenessSound SlotSeparation SlotShape XTLFixed
open LTLReady Backend

/-- On well-typed input, every spill round's function separates interfering slot variables. -/
theorem coloringFacts (cfg : Config.CompilerConfig) (source : RTL.function)
    (types : RTLtyping.regenv) (initial : XFunction) (liveness : Liveness)
    (hwt : RTLtyping.wt_function cfg source types)
    (hbuild : buildXTL cfg source types = .ok initial)
    (hlive : analyzeLiveness initial = .ok liveness) :
    ColoringFacts cfg (eliminateDeadCode initial liveness).1 := by
  refine ⟨fun g L hround hL => ?_⟩
  have hpred0 : PredWF initial := (Outcome.of_ok (buildXTL_spec cfg source types hwt) hbuild).2.2.1
  have hdce := dce_slot liveness (SlotBuild.buildXTL_slot hbuild)
  have hfixed0 : FixedV (eliminateDeadCode initial liveness).1.variables := by
    rw [eliminateDeadCode_vars]; exact buildXTL_binv hbuild
  have hpredO : PredWF (eliminateDeadCode initial liveness).1 :=
    predWF_of_sameCFG (sameCFG_eliminateDeadCode _ _) hpred0
  have key : FixedV g.variables ∧ PredWF g ∧ ∀ b ∈ g.blocks.toList, SlotList g b.instructions := by
    rcases hround with h | ⟨spilled, round, count, h⟩
    · subst h; exact ⟨hfixed0, hpredO, hdce⟩
    · exact ⟨hfixed0.ext (insertSpills_ext h),
        predWF_of_sameCFG (sameCFG_insertSpills _ _ _ _ _ h) hpredO, insertSpills_slot hdce h⟩
  obtain ⟨hfv, hpred, hslot⟩ := key
  exact slotEdgesSeparated_of cfg hfv.machine hL (analyzeLiveness_post g hpred L hL)
    (slotBlocks_of g fun _ b hb => hslot b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)))

/-- With no colouring-fact premise: on well-typed input, under the System V profile, a
well-formed reservation context and fitting inline assembly, `allocate` fails only with one of
the select phase's colouring failures (`colorMessages`). -/
theorem allocate_errors_colour (cfg : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) (env : RTLtyping.regenv)
    (hwin : X86_64.Archi.win64 cfg = false)
    (hreserved : reservedWellFormed context = true)
    (hwt : RTLtyping.wt_function cfg source env)
    (hasm : ∀ types, RTLtyping.type_function cfg source = .OK types →
      asmFits context types source = true) :
    Outcome readyMessages (fun _ => True) (allocate cfg context source) :=
  allocate_errors_ready cfg context source env hwin hreserved hwt hasm
    fun types initial liveness hwt' hbuild hlive =>
      coloringFacts cfg source types initial liveness hwt' hbuild hlive

/-- The emitter's obligation holds on well-typed input: in a round with no spill requested,
`emitLTL` cannot fail (`LTLReady.emitLTL_ready`), the coloring being proper by
`findColoring_proper` and `coloringFacts`. -/
theorem emissionObligation (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : RTLtyping.regenv) (original : XFunction) (dead : Nat)
    (htype : RTLtyping.type_function cfg f = .OK env)
    (horig : RegallocComplete.IsOriginal cfg f env original dead) :
    RegallocComplete.EmissionObligation cfg context original := by
  refine ⟨fun round spilled function reused l coloring needed hreach hl hcol hneeded hempty m _
    herr => ?_⟩
  obtain ⟨initial, liveness, hb, hl0, hd⟩ := horig
  have hwt := RTLtyping.type_function_correct cfg f env htype
  have hinitial := Outcome.of_ok (buildXTL_spec cfg f env hwt) hb
  obtain ⟨hwf0, hno0, -⟩ := eliminateDeadCode_wf initial liveness hinitial.1 hinitial.2.1
  have hshape0 := eliminateDeadCode_emitShape initial liveness hinitial.2.2.2.2
  have hfacts := coloringFacts cfg f env initial liveness hwt hb hl0
  have hfixed0 : FixedV (eliminateDeadCode initial liveness).1.variables := by
    rw [eliminateDeadCode_vars]; exact buildXTL_binv hb
  rw [hd] at hwf0 hno0 hshape0 hfacts hfixed0
  have hround : XWellFormed function ∧ EmitShape function ∧ RoundFunction original function ∧
      FixedV function.variables := by
    have h1 := hreach.2
    by_cases hr : (round == 0) = true
    · simp only [hr, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      exact ⟨hwf0, hshape0, Or.inl rfl, hfixed0⟩
    · simp only [hr, Bool.false_eq_true, ite_false] at h1
      have hs := Outcome.of_ok (SpillShape.insertSpills_spec_shape original spilled round hwf0 hno0
        hshape0) h1
      exact ⟨hs.1.1, hs.2, Or.inr ⟨spilled, round, reused, h1⟩,
        hfixed0.ext (insertSpills_ext h1)⟩
  obtain ⟨hwf, hshape, hrf, hfv⟩ := hround
  obtain ⟨hsize, hproper, -⟩ := findColoring_proper cfg context function l coloring hcol
    hfv.separated (hfacts.slots function l hrf hl)
  have hready := neededSpills_ready function coloring hwf hsize needed hneeded hempty
  have hout := emitLTL_ready _ function coloring hwf hsize hproper
    (findColoring_classRespecting _ _ _ _ _ hcol) (buildInterference_emitEdges cfg function l hwf hshape)
    hshape hready
  rw [herr] at hout
  simp [Outcome] at hout

/-- `RegallocComplete.Obligations` from its colouring, budget and entry fields: the emission field
is `emissionObligation`. -/
theorem obligations_of (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function)
    (color : ∀ env original dead, RTLtyping.type_function cfg f = .OK env →
      RegallocComplete.IsOriginal cfg f env original dead →
      RegallocComplete.ColorabilityObligation cfg context original)
    (budget : ∀ env, RTLtyping.type_function cfg f = .OK env →
      BudgetObligations.BudgetObligation cfg context f env)
    (entryBlock : EntryPremises.EntryBlockFacts cfg context f)
    (entryLiveRoots : EntryPremises.EntryLiveRootsFacts cfg context f)
    (entryLayout : ∀ env, RTLtyping.type_function cfg f = .OK env →
      EntryLayout.EntryLayoutFacts cfg context f env) :
    RegallocComplete.Obligations cfg context f :=
  ⟨color, fun env original dead htype horig =>
    emissionObligation cfg context f env original dead htype horig, budget, entryBlock,
    entryLiveRoots, entryLayout⟩

end CompCert4Lean.Allocator.EmitReady
