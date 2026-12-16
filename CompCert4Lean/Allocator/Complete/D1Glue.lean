import CompCert4Lean.Allocator.Complete.D1Kinds
import CompCert4Lean.Allocator.Complete.DegenerateGlue
import CompCert4Lean.Allocator.Complete.KeyTypesEnd

set_option autoImplicit false

/-!
# From the per-kind D1 lemmas to `degenerate_of_frame`'s D1

`hD1_of` turns `D1For fun _ => True` into the D1 hypothesis of
`DegenerateGlue.degenerate_of_frame`: for a member `u` local to a window of the frame, it builds
the window's `D1Ctx`. The fields that need work:
- `eqs_fresh`, since equation temporaries stay fresh along the block's run (`MemberOrigin.rf_run`
  through `spillStep`);
- `nofix`, since spilled variables are original and not register-fixed (`KeyTypesEnd.SpillOK`),
  and the round extends the original variables;
- `origin` (`origin_of`). A fresh member mentioned in its window was created there, otherwise it
  would be live at the window's start (`Frame.mention_live`). A scratch member is a parallel-move
  temporary, which `spillInstruction` emits only from the parallel move it rewrites.
-/

namespace CompCert4Lean.Allocator.Complete.D1Glue

open CompCert4Lean.Allocator.Complete D1Kinds LocalCompetitors DegenerateOfPeeling InterferenceSound
open LivenessSound DegenerateGlue Colorability Degenerate
open Backend

theorem vars_split (y : XInstruction) {x : Nat} (h : x ∈ instrVars y) :
    x ∈ TempsDead.temps y ∨ x ∈ TempsDead.others y := by
  cases y <;> simp only [instrVars, TempsDead.temps, TempsDead.others, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at h ⊢ <;> grind

section
variable {cfg : Config.CompilerConfig} {F : XFunction} {L : Liveness} {u j : Nat}
  {Fpre seg Fpost : List XInstruction}

/-- A local member is mentioned in its segment. -/
theorem mentioned (hm : Members F (buildInterference cfg F L) u)
    (hl : Local F L u j Fpre seg Fpost) : ∃ ins ∈ seg, u ∈ instrVars ins := by
  obtain ⟨block, hbl, ins, hins, hx⟩ :=
    UnspillableOrigin.buildInterference_unsp_origin cfg F L u hm.2.1
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.1 hbl
  rw [Array.getElem?_toList] at hget
  have hu := SpillChains.registerTemps_vars hx
  have hij := hl.only i block hget ins hins hu
  subst hij
  obtain ⟨b, hb, hbi⟩ := hl.block
  rw [hget] at hb; cases hb
  rw [hbi] at hins
  simp only [List.mem_append] at hins
  rcases hins with (h | h) | h
  · exact absurd hu (hl.outside ins (List.mem_append_left _ h))
  · exact ⟨ins, h, hu⟩
  · exact absurd hu (hl.outside ins (List.mem_append_right _ h))

end

section
variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction} {L0 : Liveness} {spilled : IndexSet} {round n : Nat} {F : XFunction}
  {L : Liveness}

/-- **The origin of a local member.** -/
theorem origin_of (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    {maxAge : Nat} (fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled maxAge)
    (hLR : SpillChains.LiveReaders (eliminateDeadCode initial L0).1 F L)
    {j : Nat} {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
    {s s' : SpillState} {u : Nat}
    (hw : CrossingCount.Win (eliminateDeadCode initial L0).1 F spilled maxAge fr.runs j pre J rest
      Fpre seg Fpost s s')
    (hl : Local F L u j Fpre seg Fpost) (hm : Members F (buildInterference cfg F L) u) :
    (s.variables.size ≤ u ∧ u < s'.variables.size) ∨
      ∃ ss ds it ft, J = .parmove ss ds it ft ∧ (u = it ∨ u = ft) := by
  have hO := MemberOrigin.origVars htypes hinit L0
  have hpred := MemberOrigin.predWF_O htypes hinit L0
  obtain ⟨ins, hins, hu⟩ := mentioned hm hl
  rcases MemberOrigin.unsp_origin htypes hinit L0 hround L u hm.2.1 with hV | hscr
  · refine .inl (Classical.byContradiction fun hin => ?_)
    obtain ⟨a, c, hseg⟩ := List.append_of_mem hins
    exact hl.dead_start (fr.mention_live hO hLR hw hseg hu hV hin)
  · refine .inr ?_
    obtain ⟨k0, b0, pre0, ss, ds, it, ft, post0, hb0, hs0, hu0⟩ := hscr
    obtain ⟨c0, hc0, y0, hy0, hv0⟩ := MemberOrigin.o_temps L0 k0 b0 hb0 (.parmove ss ds it ft)
      (by rw [hs0]; simp) u (by rcases hu0 with rfl | rfl <;> simp [TempsDead.temps])
    have hoth := MemberOrigin.f_others hinit L0 hpred hround ⟨k0, c0, hc0, y0, hy0, hv0⟩
    obtain ⟨bj, hbj, hcode⟩ := hl.block
    have hut : u ∈ TempsDead.temps ins :=
      (vars_split ins hu).resolve_right (hoth j bj hbj ins (by rw [hcode]; simp [hins]))
    -- `spillInstruction J` emits only temporaries of `J`
    have hP := MemberOrigin.spillInstruction_segP (n := Fpre.length)
      (P := fun y => ∀ v ∈ TempsDead.temps y, v ∈ TempsDead.temps J)
      (fun _ _ => ⟨fun v hv => by simp [TempsDead.temps] at hv,
        fun v hv => by simp [TempsDead.temps] at hv, fun v hv => by simp [TempsDead.temps] at hv⟩)
      spilled maxAge J (fun _ he => MemberOrigin.temps_of_erase he)
    rw [XTLFixed.pres_unfold] at hP
    obtain ⟨s1, hr, he⟩ := SpillStep.spillStep_run hw.exp.run
    have h0 : MemberOrigin.SegP Fpre.length
        (fun y => ∀ v ∈ TempsDead.temps y, v ∈ TempsDead.temps J)
        (SpillStep.clearIf (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j) s) := by
      intro y hy
      rw [SpillStep.clearIf_code, hw.exp.code.1] at hy
      simp at hy
    have h1 := hP _ h0 () s1 hr
    have hseg1 : s1.code.toList.drop Fpre.length = seg := by
      have := hw.exp.code.2
      rw [he, SpillStep.clearIf_code] at this
      rw [this]; simp
    have huJ := h1 ins (by rw [hseg1]; exact hins) u hut
    cases J <;> simp only [TempsDead.temps, List.not_mem_nil, List.mem_cons, or_false] at huJ
    exact ⟨_, _, _, _, rfl, huJ⟩

/-- **D1 for `degenerate_of_frame`.** -/
theorem hD1_of (hall : D1For fun _ => True) {context : AllocationContext}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hround : insertSpills (eliminateDeadCode initial L0).1 spilled round = .ok (F, n))
    (hL : analyzeLiveness F = .ok L)
    (hfits : BuiltinFitsStrict.builtinFitsStrict context types source = true)
    (hadm : Colorability.reservedAdmissible context) (hsimple : KeyFinish.SimpleBuiltins source)
    (hsp : KeyTypesEnd.SpillOK (eliminateDeadCode initial L0).1 spilled)
    (fr : SpillChains.Frame (eliminateDeadCode initial L0).1 F spilled
      (SpillTraversal.roundAge round))
    (hLR : SpillChains.LiveReaders (eliminateDeadCode initial L0).1 F L)
    (hK : ∀ u : Nat, Members F (buildInterference cfg F L) u →
      9 ≤ (selectPool context (nodeClass F (buildInterference cfg F L) u)).length)
    (hirr : ∀ u : Nat, u ∉ (buildInterference cfg F L).adjacency[u]?.getD {}) :
    ∀ u : Nat, Members F (buildInterference cfg F L) u →
      LocalSomewhere (eliminateDeadCode initial L0).1 F spilled (SpillTraversal.roundAge round)
        fr.runs L u →
      ∃ W : List Nat, W.Nodup ∧
        W.length < (selectPool context (nodeClass F (buildInterference cfg F L) u)).length ∧
        ∀ rank w, Adj (buildInterference cfg F L) u w →
          competes context F (buildInterference cfg F L) rank
            (nodeClass F (buildInterference cfg F L) u) u w = true → w ∈ W := by
  intro u hm ⟨j, pre, J, rest, Fpre, seg, Fpost, s, s', hw, hl⟩
  have hO := MemberOrigin.origVars htypes hinit L0
  obtain ⟨b0, hb0, -⟩ := hw.exp.orig
  have hj : j < (eliminateDeadCode initial L0).1.blocks.size :=
    (Array.getElem?_eq_some_iff.1 hb0).1
  let V := (eliminateDeadCode initial L0).1.variables.size
  have hfresh : ∀ e ∈ s.equations, V ≤ e.temporary := by
    obtain ⟨b0', b, -, -, hc, -, -, hsz, -, -⟩ := fr.ran j hj
    exact (MemberOrigin.rf_run spilled _ V _ pre _ _ hsz (fr.fresh j hj)
      (fun y hy => by rw [hc] at hy; simp at hy) hw.run).2.1
  have hnofix : ∀ x r, spilled.contains x = true → (variableInfo F x).fixed ≠ some (.R r) := by
    intro x r hx hfix
    obtain ⟨hlt, hnf⟩ := hsp x hx
    apply hnf
    refine ⟨r, ?_⟩
    have hext := XTLFixed.insertSpills_ext hround
    unfold variableInfo at hfix ⊢
    rw [hext.2.1 x hlt] at hfix
    exact hfix
  exact hall
    { types_ok := htypes, init := hinit, live0 := hL0, round_ok := hround, live := hL,
      fits := hfits, adm := hadm, rec_ok := fr.rec_ok, win := hw, eqs := (fr.eqsLt hO hj).1,
      eqs_fresh := hfresh, simple := hsimple, loc := hl, mem := hm, cap9 := hK u hm,
      irr := hirr, nofix := hnofix,
      origin := origin_of htypes hinit hround fr hLR hw hl hm } trivial

end

end CompCert4Lean.Allocator.Complete.D1Glue
