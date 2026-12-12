import CompCert4Lean.Allocator.DegenerateGlue
import CompCert4Lean.Allocator.LiveReadersBuild
import CompCert4Lean.Allocator.SpillingWF
import CompCert4Lean.Allocator.TraceConflicts
import CompCert4Lean.Allocator.CrossingRegisters
import CompCert4Lean.Allocator.MemberClass
import CompCert4Lean.Allocator.D1Glue
import CompCert4Lean.Allocator.OpFirstArg

set_option autoImplicit false

/-!
# `Degenerate` for the spill rounds of `buildXTL` output

`degenerate_of_build` discharges every premise of `DegenerateGlue.degenerate_of_frame` except
(D1) and (D2) for a spill round of the dead-code-eliminated `buildXTL` output:
`LiveReaders` (`LiveReadersBuild.liveReaders_of_build`), the member classes (`class_of`), the
graph facts (`members_lt`, `irr`) and the class capacity (`cap9`).
-/

namespace CompCert4Lean.Allocator.DegenerateBuild

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Colorability Degenerate DegenerateOfPeeling
open CrossingCount SpillExpansion LivenessSound InterferenceSound DegenerateGlue
open Backend.Locations X86.Machregs
open CompCert4Lean.Backend

theorem insIndices_vars (ins : XInstruction) :
    ∀ x ∈ ColoringInvariants.insIndices ins, x ∈ instrVars ins := by
  intro x hx
  cases ins <;> simp_all [ColoringInvariants.insIndices, instrVars] <;> grind

/-- Indices `buildInterference` reads are in range for a well-formed function. -/
theorem indexBounds {function : XFunction} {l : Liveness} (hwf : XWellFormed function)
    (hm : XTLFixed.MachineV function.variables) (hl : analyzeLiveness function = .ok l) :
    ColoringInvariants.IndexBounds function l where
  machine m := (hm m).1
  operands _ b hb ins hins x hx := by
    have hmem : b ∈ function.blocks.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
    exact ((hwf.2 b hmem).2 ins hins).1 x (insIndices_vars ins x hx)
  after i x hx := TraceConflicts.universe_lt hwf
    ((TraceConflicts.analyzeLiveness_bound hl).2 i x (Std.TreeSet.mem_iff_contains.mpr hx))
  entry x hx := TraceConflicts.universe_lt hwf
    ((TraceConflicts.analyzeLiveness_bound hl).1.2 _ x hx)

section
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction} {L0 : Liveness} {spilled : IndexSet} {round n : Nat} {F : XFunction}
  {L : Liveness}

/-- The interference graph of a spill round is well formed (`GOK`). -/
theorem round_gok (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L) :
    ColoringInvariants.GOK F.variables.size (buildInterference cfg F L) := by
  have hwt := RTLtyping.type_function_correct cfg source types htypes
  have hinitial := Outcome.of_ok (buildXTL_spec cfg source types hwt) hinit
  obtain ⟨hwf0, hno0, -⟩ := eliminateDeadCode_wf initial L0 hinitial.1 hinitial.2.1
  have hfixed0 : XTLFixed.FixedV (eliminateDeadCode initial L0).1.variables := by
    rw [XTLFixed.eliminateDeadCode_vars]; exact XTLFixed.buildXTL_binv hinit
  have hs := Outcome.of_ok (insertSpills_spec _ spilled round hwf0 hno0) hround
  exact ColoringInvariants.buildInterference_gok cfg F L
    (indexBounds hs.1 (hfixed0.ext (XTLFixed.insertSpills_ext hround)).2 hL)

/-- Members are variables of the round. -/
theorem members_lt (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L) :
    ∀ u : Nat, Members F (buildInterference cfg F L) u → u < F.variables.size :=
  fun u hm => (round_gok htypes hinit hround hL).present u hm.1

/-- The interference graph of a spill round has no self-edges. -/
theorem irr (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L) :
    ∀ u : Nat, u ∉ (buildInterference cfg F L).adjacency[u]?.getD {} := by
  intro u hu
  have h := (round_gok htypes hinit hround hL).irr u
  simp only [ColoringInvariants.adj] at h
  rw [Std.TreeSet.mem_iff_contains, h] at hu
  cases hu

/-- A member of class 0 or 1 has at least nine registers. -/
theorem cap9_of_class {context : AllocationContext} (hadm : reservedAdmissible context)
    {f : XFunction} {g : Interference} {u : Nat} (hc : nodeClass f g u ≠ 2) :
    9 ≤ (selectPool context (nodeClass f g u)).length := by
  obtain ⟨h0, h1⟩ := registerPool_length_of_reservedWellFormed context hadm
  have := nodeClass_lt f g u
  rcases (by omega : nodeClass f g u = 0 ∨ nodeClass f g u = 1) with h | h
  · rw [h]; exact h0
  · rw [h, h1]; omega

/-- An unfixed node that is not stack-only has class 0 or 1. -/
theorem class_ne_two {f : XFunction} {g : Interference} {u : Nat}
    (hp : precolored f u = false) (hs : (g.costs[u]?.getD {}).stackOnly = false) :
    nodeClass f g u ≠ 2 := by
  unfold precolored at hp
  unfold nodeClass
  cases hf : (variableInfo f u).fixed with
  | some l => rw [hf] at hp; cases hp
  | none =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases (variableInfo f u).type <;> decide

end

/-- Distinct blocks of a frame create disjoint ranges of variables. -/
theorem Frame.sep {O F : XFunction} {spilled : IndexSet} {maxAge : Nat}
    (fr : SpillChains.Frame O F spilled maxAge) {i j : Nat} (hi : i < O.blocks.size)
    (hj : j < O.blocks.size) (hij : i ≠ j) :
    (fr.runs i).2.variables.size ≤ (fr.runs j).1.variables.size ∨
      (fr.runs j).2.variables.size ≤ (fr.runs i).1.variables.size := by
  rcases Nat.lt_trichotomy (fr.ord i) (fr.ord j) with h | h | h
  · exact .inl (fr.le i j hi hj h)
  · exact absurd (fr.inj i j hi hj h) hij
  · exact .inr (fr.le j i hj hi h)

/-- **Members of a spill round are not stack-only**, given that the first argument of an original
two-address operation is not stack-fixed when it differs from the result. -/
theorem stackOnly_false {cfg : Config.CompilerConfig} {source : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
    {round n : Nat} {F : XFunction} {L : Liveness}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hop : ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, ∀ o first rest r, x = .op o (first :: rest) r →
        twoAddress o = true → first ≠ r → fixedStack (eliminateDeadCode initial L0).1 first = false) :
    ∀ u : Nat, Members F (buildInterference cfg F L) u →
      ((buildInterference cfg F L).costs[u]?.getD {}).stackOnly = false := by
  intro u hm
  cases hso : ((buildInterference cfg F L).costs[u]?.getD {}).stackOnly
  · rfl
  exfalso
  obtain ⟨block, hb, ins, hins, a, d, rfl, hcase⟩ := MemberClass.stackOnly_origin cfg F L u hso
  obtain ⟨k, hk⟩ : ∃ k, F.blocks[k]? = some block := by
    rw [Array.mem_toList_iff] at hb
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hb
    exact ⟨k, Array.getElem?_eq_getElem hk⟩
  have hpred := MemberOrigin.predWF_O htypes hinit L0
  rcases MemberOrigin.unsp_origin htypes hinit L0 hround L u hm.2.1 with hf | hsc
  · have hmv := MemberClass.insertSpills_mv
      (OK := fun a => fixedStack (eliminateDeadCode initial L0).1 a = false) hpred
      (fun k b hb x hx => ⟨MemberOrigin.origVars htypes hinit L0 k b hb x hx, hop k b hb x hx⟩)
      hround k block hk _ hins a d rfl
    rcases hcase with ⟨hfs, rfl⟩ | ⟨-, rfl⟩
    · rcases hmv.2 with h | h
      · omega
      · rw [LiveReadersProof.fixedStack_eq (XTLFixed.insertSpills_ext hround), h] at hfs
        cases hfs
    · have := hmv.1; omega
  · obtain ⟨j, b0, pre, ss, ds, it, ft, post, hb0, hsplit, hu⟩ := hsc
    have hJt : u ∈ TempsDead.temps (.parmove ss ds it ft) := by
      rcases hu with rfl | rfl <;> simp [TempsDead.temps]
    obtain ⟨c0, hc0, y0, hy0, hv0⟩ :=
      MemberOrigin.o_temps L0 j b0 hb0 _ (by rw [hsplit]; simp) u hJt
    refine MemberOrigin.f_others hinit L0 hpred hround ⟨j, c0, hc0, y0, hy0, hv0⟩ k block hk _ hins ?_
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [TempsDead.others, instrVars]

section Build
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction} {L0 : Liveness} {spilled : IndexSet} {round n : Nat} {F : XFunction}
  {L : Liveness}

/-- **`Degenerate` for a spill round**, from (D1) and the original-operation premise `hop`. -/
theorem degenerate_of_build_D1 (context : AllocationContext) (hadm : reservedAdmissible context)
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L)
    (hop : ∀ (k : Nat) (b : XBlock), (eliminateDeadCode initial L0).1.blocks[k]? = some b →
      ∀ x ∈ b.instructions, ∀ o first rest r, x = .op o (first :: rest) r →
        twoAddress o = true → first ≠ r → fixedStack (eliminateDeadCode initial L0).1 first = false)
    (hD1 : ∀ fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled
        (SpillTraversal.roundAge round),
      ∀ u : Nat, Members F (buildInterference cfg F L) u →
      DegenerateGlue.LocalSomewhere (eliminateDeadCode initial L0).1 F spilled
        (SpillTraversal.roundAge round) fr.runs L u →
      ∃ W : List Nat, W.Nodup ∧
        W.length < (selectPool context (nodeClass F (buildInterference cfg F L) u)).length ∧
        ∀ rank w, Adj (buildInterference cfg F L) u w →
          competes context F (buildInterference cfg F L) rank
            (nodeClass F (buildInterference cfg F L) u) u w = true → w ∈ W) :
    Degenerate context F (buildInterference cfg F L) := by
  obtain ⟨fr⟩ := SpillChains.frame_of hround
  have hpred := MemberOrigin.predWF_O htypes hinit L0
  refine DegenerateGlue.degenerate_of_frame context cfg fr hL hpred
    (sameCFG_insertSpills _ _ _ _ _ hround) (MemberOrigin.origVars htypes hinit L0)
    (MemberOrigin.machine_lt hinit L0)
    (LiveReadersBuild.liveReaders_of_build htypes hinit hL0 hround fr hL)
    F.variables.size (members_lt htypes hinit hround hL) (irr htypes hinit hround hL)
    (fun u hm => cap9_of_class hadm (class_ne_two hm.2.2 (stackOnly_false htypes hinit hround hop u hm)))
    (DegenerateGlue.class_of htypes hinit L0 hround fr hL hpred) (hD1 fr) ?_
  intro u _ _ j pre J rest Fpre seg Fpost s s' hw hin hcross w hw' r hr _ _
  exact CrossingRegisters.d2 (cfg := cfg) (source := source) (types := types) (initial := initial)
    (L0 := L0) (round := round) (n := n) (rec := fr.runs)
    ⟨htypes, hinit, hL0, hround, hL, fr.rec_ok, fun i hi => fr.fresh i hi,
      fun i hi hij => Frame.sep fr hi (Array.getElem?_eq_some_iff.1 hw.exp.orig.choose_spec.1).1 hij,
      hw.exp, hw.run, hin, hcross⟩ w hw' r hr

/-- **`Degenerate` for a spill round**, with (D1) from `D1Glue.hD1_of`: what is left is the
D1 kinds (`hall`), and premises on the source, the context and the spill set. -/
theorem degenerate_of_build (context : AllocationContext) (hall : D1Kinds.D1For fun _ => True)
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
  degenerate_of_build_D1 context hadm htypes hinit hL0 hround hL hop fun fr =>
    D1Glue.hD1_of hall htypes hinit hL0 hround hL hfits hadm hsimple hsp fr
      (LiveReadersBuild.liveReaders_of_build htypes hinit hL0 hround fr hL)
      (fun u hm => cap9_of_class hadm (class_ne_two hm.2.2 (stackOnly_false htypes hinit hround hop u hm)))
      (irr htypes hinit hround hL)

end Build

end CompCert4Lean.Allocator.DegenerateBuild
