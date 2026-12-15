import CompCert4Lean.Allocator.Complete.D1Call
import CompCert4Lean.Allocator.Complete.D1Lsc
import CompCert4Lean.Allocator.Complete.WindowCounts
import CompCert4Lean.Allocator.Complete.OperandChainsProof
import CompCert4Lean.Allocator.Complete.OkRegs

set_option autoImplicit false

/-!
# D1 for parallel moves

A parallel move is emitted as it is (`parmove_run`), so its window is `[J]`, creates nothing, and
the member is its integer or float scratch `u`. A scratch occurs in no instruction except as a
scratch (`MemberOrigin.f_others`), so `u`'s neighbours are the sources, the destinations, and what
is live after the move (`parmove_neighbours`). The block touches outside registers, so the window
ends with no equation and nothing unspillable unfixed is live after it (`D1Ctx.no_unsp_live`);
unspillable unfixed sources and destinations would be fresh or scratches, which they are not. So
the competitors are register-fixed variables of original instructions of the block: its
registers of `u`'s class among `R` (`d1_parmove_of`, for any register list `R` holding every
register an original instruction names, with at most eight per class). Original code names only
`OkRegs.okRegs` (`OkRegs.original_okRegs`), so `d1_parmove` holds outright.
-/

namespace CompCert4Lean.Allocator.Complete.D1Parmove

open CompCert4Lean.Allocator.Complete D1Kinds D1Simple D1Call LocalCompetitors InterferenceFootprint
open InterferenceSound LivenessSound XTLFixed
open Common.AST Backend Backend.Locations X86.Machregs

/-- A parallel move's run emits it and changes no variable. -/
theorem parmove_run {sp : IndexSet} {age : Nat} {ss ds : List Nat} {it ft : Nat}
    {s s' : SpillState}
    (h : (spillInstruction sp age (.parmove ss ds it ft)).run s = .ok ((), s')) :
    s'.variables = s.variables ∧ s'.code.toList = s.code.toList ++ [.parmove ss ds it ft] := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  have e1 := run_modify' h1
  simp only at h
  obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
  have e2 := OperandChainsProof.run_emit h2
  obtain ⟨hc, hv, -⟩ := OperandChainsProof.run_forM_kill ds h
  subst e1 e2
  refine ⟨hv, ?_⟩
  rw [hc]; simp

/-- **Neighbours of a parallel-move scratch**: a source, a destination, or live after the move. -/
theorem parmove_neighbours {cfg : Config.CompilerConfig} {F : XFunction} {L : Liveness}
    {u j : Nat} {Fpre Fpost : List XInstruction} (hr : analyzeLiveness F = .ok L)
    (hpost : PostFixpoint F L) {ss ds : List Nat} {it ft : Nat}
    (hl : Local F L u j Fpre [.parmove ss ds it ft] Fpost)
    (hss : u ∉ ss) (hds : u ∉ ds) {w : Nat}
    (hadj : Adj (buildInterference cfg F L) u w) :
    w ∈ ss ∨ w ∈ ds ∨ w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) := by
  have hm := hl.not_machine
  obtain ⟨a, ins, c, hseg, hf⟩ := local_foot cfg hr hpost hl hadj
  obtain ⟨rfl, rfl, rfl⟩ : a = [] ∧ ins = .parmove ss ds it ft ∧ c = [] := by
    rcases a with _ | ⟨x, a⟩
    · simp only [List.nil_append, List.cons.injEq] at hseg
      exact ⟨rfl, hseg.1.symm, hseg.2.symm⟩
    · simp at hseg
  simp only [List.nil_append] at hf
  rcases hf with hf | hf <;> simp only [Foot] at hf
  · rcases hf with ⟨-, hw⟩ | ⟨hu, -⟩ | ⟨-, hw⟩ | ⟨-, hu, -⟩
    · exact .inr (.inr ((mem_setRemove _ _ _).1 hw).1)
    · exact absurd hu hds
    · rcases List.mem_append.1 ((mem_setOfList _ _).1 hw) with hw | hw
      · exact .inl hw
      · exact .inr (.inl hw)
    · exact absurd hu (hm _)
  · rcases hf with ⟨-, hu⟩ | ⟨-, hu⟩ | ⟨-, hu⟩ | ⟨-, -, hu⟩
    · exact absurd ((mem_setRemove _ _ _).1 hu).1 hl.dead_end
    · exact absurd ((mem_setOfList _ _).1 hu) hds
    · rcases List.mem_append.1 ((mem_setOfList _ _).1 hu) with hu | hu
      · exact absurd hu hss
      · exact absurd hu hds
    · rcases (mem_addUses _ _ _).1 hu with hu | hu
      · exact absurd ((mem_setRemove _ _ _).1 hu).1 hl.dead_end
      · exact absurd hu hds

/-- Every register an original instruction names, after dead-code elimination, is in `R`. -/
def RegsIn (R : List mreg) : Prop :=
  ∀ {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
    {initial : XFunction}, buildXTL cfg source types = .ok initial →
    KeyFinish.SimpleBuiltins source → ∀ (L0 : Liveness) (k : Nat) (b : XBlock),
    (eliminateDeadCode initial L0).1.blocks[k]? = some b → ∀ i ∈ b.instructions,
    ∀ x ∈ instrVars i, ∀ r, fixedAt initial.variables x = some (.R r) → r ∈ R

/-- The registers of `R` of class `c`. -/
def regsW (R : List mreg) (c : Nat) : List Nat :=
  (R.filter (fun r => machineClass r == c)).map machineIndex

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

/-- A register-fixed variable of the original function is fixed there in `initial`. -/
theorem D1Ctx.fixed_initial
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) {w : Nat} {r : mreg} (hw : (variableInfo F w).fixed = some (.R r))
    (hlt : w < (eliminateDeadCode initial L0).1.variables.size) :
    fixedAt initial.variables w = some (.R r) := by
  have hf := fixedAt_of_variableInfo hw
  have e := (insertSpills_ext h.round_ok).2.1 w hlt
  unfold fixedAt at hf ⊢
  rw [e] at hf
  exact hf

end

/-- **D1 for parallel moves**, for a register list `R` covering the registers original
instructions name, with at most eight of each class. -/
theorem d1_parmove_of (R : List mreg) (hR : RegsIn R)
    (hlen : ∀ c, (R.filter (fun r => machineClass r == c)).length ≤ 8) :
    D1For IsParmove := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨ss, ds, it, ft, rfl⟩ : ∃ ss ds it ft, J = .parmove ss ds it ft := by
    cases J <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hJ : False).elim
  have hx := h.win.exp
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hJb0 : XInstruction.parmove ss ds it ft ∈ b0.instructions := by rw [hsplit]; simp
  obtain ⟨s0, sE, hr, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  obtain ⟨hvr, hcr⟩ := parmove_run hr
  have hseg : seg = [.parmove ss ds it ft] := D1Lsc.D1Ctx.seg_eq h hc0 hcE hcr
  subst hseg
  -- `u` is the scratch
  have hu : u = it ∨ u = ft := by
    rcases h.origin with ⟨h1, h2⟩ | ⟨ss', ds', it', ft', hp, hu⟩
    · rw [hvE, hvr, hv0] at h2; omega
    · cases hp; exact hu
  -- the window ends with no equation: the block touches outside registers
  have heq : s'.equations = [] := by
    obtain ⟨s1, -, he⟩ := SpillStep.spillStep_run hx.run
    have ht : touchesOutside b0 = true := by
      unfold touchesOutside
      rw [List.any_eq_true]
      exact ⟨_, hJb0, by simp⟩
    rw [SpillStep.blockTouches_eq hb0, ht] at he
    rw [he]; rfl
  have hpred := MemberOrigin.predWF_O h.types_ok h.init L0
  obtain ⟨bF, hbF, hbFi⟩ := hx.block
  have hJF : XInstruction.parmove ss ds it ft ∈ bF.instructions := by rw [hbFi]; simp
  -- a scratch is no source or destination of any instruction
  have hnot : ∀ {w : Nat}, MemberOrigin.TmOf initial w → w ∉ ss ++ ds := by
    intro w hw hin
    exact MemberOrigin.f_others h.init L0 hpred h.round_ok hw j bF hbF _ hJF hin
  have hTu : MemberOrigin.TmOf initial u := by
    obtain ⟨c0, hc0', y0, hy0, hv⟩ := MemberOrigin.o_temps L0 j b0 hb0 _ hJb0 u
      (by rcases hu with rfl | rfl <;> simp [TempsDead.temps])
    exact ⟨j, c0, hc0', y0, hy0, hv⟩
  have hss : u ∉ ss := fun hm => hnot hTu (List.mem_append_left _ hm)
  have hds : u ∉ ds := fun hm => hnot hTu (List.mem_append_right _ hm)
  have hvars : ∀ w ∈ ss ++ ds, w < (eliminateDeadCode initial L0).1.variables.size := fun w hw =>
    MemberOrigin.origVars h.types_ok h.init L0 j b0 hb0 _ hJb0 w
      (show w ∈ ss ++ ds ++ [it, ft] from List.mem_append_left _ hw)
  refine d1_of_cover (regsW R (nodeClass F (buildInterference cfg F L) u)) ?_
    (Nat.lt_of_le_of_lt (by unfold regsW; rw [List.length_map]; exact hlen _) h.cap9)
  intro rank w hadj hcomp
  have hnb := parmove_neighbours h.live (D1Ctx.post h) h.loc hss hds hadj
  rcases competes_cases hcomp with ⟨r, hr, hc, -⟩ | ⟨-, hun, -⟩
  · have hwr := (D1Ctx.fixed_eq h) hr
    have hrR : r ∈ R := by
      rcases hnb with hw | hw | hw
      · have hw' : w ∈ ss ++ ds := List.mem_append_left _ hw
        exact hR h.init h.simple L0 j b0 hb0 _ hJb0 w
          (show w ∈ ss ++ ds ++ [it, ft] from List.mem_append_left _ hw') r
          (D1Ctx.fixed_initial h hr (hvars w hw'))
      · have hw' : w ∈ ss ++ ds := List.mem_append_right _ hw
        exact hR h.init h.simple L0 j b0 hb0 _ hJb0 w
          (show w ∈ ss ++ ds ++ [it, ft] from List.mem_append_left _ hw') r
          (D1Ctx.fixed_initial h hr (hvars w hw'))
      · have hlt : w < (eliminateDeadCode initial L0).1.variables.size := by
          rw [hwr]; exact MemberOrigin.machine_lt h.init L0 r
        obtain ⟨i, hi, hui⟩ := WindowCounts.cut_registers h.types_ok h.init h.live0
          (.inr ⟨_, _, _, h.round_ok⟩) h.live hr hx.segs hlt j hw
        exact hR h.init h.simple L0 j b0 hb0 i (by rw [hsplit]; simp [hi]) w (lUse_vars hui) r
          (D1Ctx.fixed_initial h hr hlt)
    rw [hwr]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hrR, by simp [hc]⟩)
  · exfalso
    rcases hnb with hw | hw | hw
    · have hw' : w ∈ ss ++ ds := List.mem_append_left _ hw
      rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hun with hV | hS
      · exact absurd (hvars w hw') (Nat.not_lt.2 hV)
      · obtain ⟨k, c0, pre0, ss0, ds0, it0, ft0, post0, hc0', hsp0, hu0⟩ := hS
        obtain ⟨c1, hc1, y1, hy1, hv1⟩ := MemberOrigin.o_temps L0 k c0 hc0' (.parmove ss0 ds0 it0 ft0)
          (by rw [hsp0]; simp) w (by rcases hu0 with rfl | rfl <;> simp [TempsDead.temps])
        exact hnot ⟨k, c1, hc1, y1, hy1, hv1⟩ hw'
    · have hw' : w ∈ ss ++ ds := List.mem_append_right _ hw
      rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hun with hV | hS
      · exact absurd (hvars w hw') (Nat.not_lt.2 hV)
      · obtain ⟨k, c0, pre0, ss0, ds0, it0, ft0, post0, hc0', hsp0, hu0⟩ := hS
        obtain ⟨c1, hc1, y1, hy1, hv1⟩ := MemberOrigin.o_temps L0 k c0 hc0' (.parmove ss0 ds0 it0 ft0)
          (by rw [hsp0]; simp) w (by rcases hu0 with rfl | rfl <;> simp [TempsDead.temps])
        exact hnot ⟨k, c1, hc1, y1, hy1, hv1⟩ hw'
    · exact (D1Ctx.no_unsp_live h) heq hun hw

/-- **D1 for parallel moves.** -/
theorem d1_parmove : D1For IsParmove :=
  d1_parmove_of OkRegs.okRegs (fun h1 h2 => OkRegs.original_okRegs h1 h2) OkRegs.okRegs_class_le

end CompCert4Lean.Allocator.Complete.D1Parmove
