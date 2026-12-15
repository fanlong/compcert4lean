import CompCert4Lean.Allocator.Complete.OkRegs
import CompCert4Lean.Allocator.Complete.D1Lsc
import CompCert4Lean.Allocator.Complete.WindowCounts

set_option autoImplicit false

/-!
# D1 for moves

A move creates a variable only when both its ends are spilled and its source is reloaded afresh:
the window is `[reload a t, spill t d]` and the member is `t` (`move_run`). `t`'s competitors are
`a` and `d` (spilled, so neither register-fixed nor unspillable), `AX` (the only live clobber), and
what is live after the window. A register-fixed variable live there is read later in the block
(`WindowCounts.cut_registers`). If the block touches no register outside `AX`, `CX` and `DX`, that
register is one of those three, and the unspillable unfixed competitors are reload temporaries of
the window's equations (at most three): six in all. Otherwise the window ends with no equation, so
no unspillable unfixed variable is live after it, and every register-fixed competitor is a
register of `okRegs` (`OkRegs.original_okRegs`), at most eight per class.
-/

namespace CompCert4Lean.Allocator.Complete.D1Moves

open CompCert4Lean.Allocator.Complete D1Kinds D1Simple D1Call LocalCompetitors D1Lsc OkRegs
open InterferenceSound LivenessSound XTLFixed
open Common.AST Backend Backend.Locations X86.Machregs

/-- A move's run changes no variable, or reloads its spilled source into a fresh temporary and
spills that into its spilled destination. -/
theorem move_run {sp : IndexSet} {age : Nat} {a d : Nat} {s s' : SpillState}
    (h : (spillInstruction sp age (.move a d)).run s = .ok ((), s')) :
    s'.variables = s.variables ∨
      (sp.contains a = true ∧ sp.contains d = true ∧ ∃ info, s'.variables = s.variables.push info ∧
        s'.code.toList = s.code.toList ++ [.reload a s.variables.size, .spill s.variables.size d]) := by
  unfold spillInstruction at h
  obtain ⟨_, s1, h1, h⟩ := SpillWindows.run_bind h
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at h
  split at h
  · obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
    obtain ⟨_, s3, h3, h⟩ := SpillWindows.run_bind h
    have e2 := run_modify' h2
    have e3 := run_modify' h3
    have e4 := run_modify' h
    subst e2 e3 e4
    exact .inl e1v
  · split at h
    · rename_i _ hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨t, s2, h2, h⟩ := SpillWindows.run_bind h
      obtain ⟨_, s3, h3, h⟩ := SpillWindows.run_bind h
      obtain ⟨_, s4, h4, h⟩ := SpillWindows.run_bind h
      have e3 := run_modify' h3
      have e4 := run_modify' h4
      have e5 := run_modify' h
      subst e3 e4 e5
      rcases SegShapes.reloadValue_rl1 sp h2 with ⟨hs, -⟩ | ⟨-, -, rfl⟩ | ⟨-, info, -, rfl, rfl⟩
      · rw [hc.1] at hs; cases hs
      · exact .inl e1v
      · refine .inr ⟨hc.1, hc.2, { type := info.type }, by simp [e1v], ?_⟩
        simp [e1v, e1c]
    · obtain ⟨_, s2, h2, h⟩ := SpillWindows.run_bind h
      have e2 := run_modify' h2
      have e3 := run_modify' h
      subst e2 e3
      exact .inl e1v

theorem lUse_uses {i : XInstruction} {x : Nat} (h : SpillLiveness.LUse i x) : x ∈ instructionUses i := by
  cases i <;> simp only [SpillLiveness.LUse] at h <;> first
    | exact h
    | (rename_i e _ _; cases e <;> simp_all)

theorem fixedOutside_reg {r : mreg} (h : fixedOutside (machineIndex r) = false) :
    r = .AX ∨ r = .CX ∨ r = .DX := by
  revert h; cases r <;> decide

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

/-- A register-fixed variable of the original function is fixed there in `initial`. -/
theorem D1Ctx.fixed_initial'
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

/-- **D1 for moves.** -/
theorem d1_move : D1For IsMove := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨a, d, rfl⟩ : ∃ a d, J = .move a d := by
    cases J <;> first | exact ⟨_, _, rfl⟩ | exact (hJ : False).elim
  have hx := h.win.exp
  obtain ⟨b0, hb0, hsplit⟩ := hx.orig
  have hJb0 : XInstruction.move a d ∈ b0.instructions := by rw [hsplit]; simp
  obtain ⟨s0, sE, hrun, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  have hu1 : s.variables.size ≤ u ∧ u < s'.variables.size := by
    rcases h.origin with h1 | ⟨_, _, _, _, hp, -⟩
    · exact h1
    · cases hp
  rcases move_run hrun with hv | ⟨hsa, hsd, info, hvr, hcr⟩
  · exfalso; rw [hvE, hv, hv0] at hu1; omega
  have hut : u = s.variables.size := by rw [hvE, hvr, hv0, Array.size_push] at hu1; omega
  have hsize : s'.variables.size = s.variables.size + 1 := by rw [hvE, hvr, hv0, Array.size_push]
  rw [hv0] at hcr
  have hseg := D1Ctx.seg_eq h hc0 hcE hcr
  subst hut hseg
  have hnp : ∀ ss ds it ft, XInstruction.move a d ≠ .parmove ss ds it ft := fun _ _ _ _ => nofun
  have hirr : ¬ Adj (buildInterference cfg F L) s.variables.size s.variables.size := h.irr _
  have hpost := D1Ctx.post h
  have hpred := MemberOrigin.predWF_O h.types_ok h.init L0
  obtain ⟨bF, hbF, hbFi⟩ := hx.block
  have hvars : ∀ w ∈ [a, d], w < (eliminateDeadCode initial L0).1.variables.size :=
    fun w hw => MemberOrigin.origVars h.types_ok h.init L0 j b0 hb0 _ hJb0 w hw
  -- `a` and `d` are spilled original variables: not unspillable
  have hnu : ∀ w, w = a ∨ w = d →
      ((buildInterference cfg F L).costs[w]?.getD {}).unspillable = true → False := by
    intro w hw hun
    rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hun with hV | hS
    · have := hvars w (by rcases hw with rfl | rfl <;> simp)
      omega
    · obtain ⟨k, c0, pre0, ss0, ds0, it0, ft0, post0, hc0', hsp0, hu0⟩ := hS
      obtain ⟨c1, hc1, y1, hy1, hv1⟩ := MemberOrigin.o_temps L0 k c0 hc0'
        (.parmove ss0 ds0 it0 ft0) (by rw [hsp0]; simp) w
        (by rcases hu0 with rfl | rfl <;> simp [TempsDead.temps])
      have hT : MemberOrigin.TmOf initial w := ⟨k, c1, hc1, y1, hy1, hv1⟩
      rcases hw with rfl | rfl
      · exact MemberOrigin.f_others h.init L0 hpred h.round_ok hT j bF hbF
          (.reload w s.variables.size) (by rw [hbFi]; simp) (by simp [TempsDead.others, instrVars])
      · exact MemberOrigin.f_others h.init L0 hpred h.round_ok hT j bF hbF
          (.spill s.variables.size w) (by rw [hbFi]; simp) (by simp [TempsDead.others, instrVars])
  -- the neighbours of the temporary
  have hcases : ∀ w, Adj (buildInterference cfg F L) s.variables.size w →
      w = a ∨ w = d ∨ w = machineIndex .AX ∨
        w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) := by
    intro w hadj
    have hne : w ≠ s.variables.size := by rintro rfl; exact hirr hadj
    obtain ⟨a', ins, c, hs, hcase⟩ := local_cases cfg h.live hpost h.loc hadj
    have hseg' : ∀ k, k ∈ a' ++ ins :: c →
        k = .reload a s.variables.size ∨ k = .spill s.variables.size d := by
      intro k hk; rw [← hs] at hk; simpa using hk
    have hins := hseg' ins (by simp)
    have hiv : ∀ k, k ∈ a' ++ ins :: c → ∀ x ∈ instrVars k, x = a ∨ x = d ∨ x = machineIndex .AX ∨
        x ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∨ x = s.variables.size := by
      intro k hk x hx
      rcases hseg' k hk with rfl | rfl <;> simp [instrVars] at hx <;> omega
    rcases hcase with ⟨hw, -⟩ | ⟨m, hm, rfl, -⟩ | ⟨m, hm, rfl, -⟩
    · rcases hw with hw | hw | ⟨k, hk, hw⟩
      · rcases hiv ins (by simp) w hw with h1 | h1 | h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr h1))
        · exact absurd h1 hne
      · exact .inr (.inr (.inr hw))
      · rcases hiv k (by simp [hk]) w (lUse_vars hw) with h1 | h1 | h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr h1))
        · exact absurd h1 hne
    · rcases hins with rfl | rfl
      · rw [(reload_clob (cfg := cfg) (F := F)).1 m hm]; exact .inr (.inr (.inl rfl))
      · rw [(spill_clob (cfg := cfg) (F := F)).1 m hm]; exact .inr (.inr (.inl rfl))
    · rcases hins with rfl | rfl
      · rw [(reload_clob (cfg := cfg) (F := F)).2] at hm; cases hm
      · rw [(spill_clob (cfg := cfg) (F := F)).2] at hm; cases hm
  -- a register-fixed neighbour is `AX` or read later in the block
  have hlt : ∀ {w r}, (variableInfo F w).fixed = some (.R r) →
      w < (eliminateDeadCode initial L0).1.variables.size := fun hr => by
    rw [D1Ctx.fixed_eq h hr]; exact MemberOrigin.machine_lt h.init L0 _
  have hfixed : ∀ w r, Adj (buildInterference cfg F L) s.variables.size w →
      (variableInfo F w).fixed = some (.R r) → r = .AX ∨ ∃ i ∈ rest, SpillLiveness.LUse i w := by
    intro w r hadj hr
    rcases hcases w hadj with rfl | rfl | rfl | hw
    · exact absurd hr (h.nofix _ _ hsa)
    · exact absurd hr (h.nofix _ _ hsd)
    · rw [D1Ctx.machine_fixed h] at hr; cases hr; exact .inl rfl
    · exact .inr (WindowCounts.cut_registers h.types_ok h.init h.live0
        (.inr ⟨_, _, _, h.round_ok⟩) h.live hr hx.segs (hlt hr) j hw)
  have hrest : ∀ i ∈ rest, i ∈ b0.instructions := fun i hi => by rw [hsplit]; simp [hi]
  cases ht : touchesOutside b0
  · -- only `AX`, `CX` and `DX`, and reload temporaries
    refine d1_of_cover (SpillExpansion.temps (SpillExpansion.vis (SpillTraversal.roundAge round)
      (.move a d) s.equations) ++ [machineIndex .AX, machineIndex .CX, machineIndex .DX]) ?_ ?_
    · intro rank w hadj hc
      have hne : w ≠ s.variables.size := by rintro rfl; exact hirr hadj
      rcases competes_cases hc with ⟨r, hr, -, -⟩ | ⟨hf, -, -⟩
      · refine List.mem_append_right _ ?_
        rw [D1Ctx.fixed_eq h hr]
        rcases hfixed w r hadj hr with rfl | ⟨i, hi, hui⟩
        · simp
        · have hfo : fixedOutside (machineIndex r) = false := by
            cases hfo : fixedOutside (machineIndex r)
            · rfl
            · rw [← ht]; symm
              unfold touchesOutside
              rw [List.any_eq_true]
              refine ⟨i, hrest i hi, ?_⟩
              rw [Bool.or_eq_true]; left
              rw [List.any_eq_true]
              exact ⟨_, List.mem_append_left _ (D1Ctx.fixed_eq h hr ▸ lUse_uses hui), hfo⟩
          rcases fixedOutside_reg hfo with rfl | rfl | rfl <;> simp
      · rcases D1Temps.temps_part h hnp hadj hc hf with hw | ⟨h1, h2⟩
        · exact List.mem_append_left _ hw
        · exfalso; rw [hsize] at h2; omega
    · have := temps_vis_length (SpillTraversal.roundAge round) (.move a d) s.equations
      have := h.cap9
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · -- the window ends with no equation
    have heq : s'.equations = [] := by
      obtain ⟨s1, -, he⟩ := SpillStep.spillStep_run hx.run
      rw [SpillStep.blockTouches_eq hb0, ht] at he
      rw [he]; rfl
    refine d1_of_cover (okW (nodeClass F (buildInterference cfg F L) s.variables.size)) ?_
      (Nat.lt_of_le_of_lt (okW_length _) h.cap9)
    intro rank w hadj hc
    rcases competes_cases hc with ⟨r, hr, hcl, -⟩ | ⟨hf, hun, -⟩
    · have hrO : r ∈ okRegs := by
        rcases hfixed w r hadj hr with rfl | ⟨i, hi, hui⟩
        · simp [okRegs]
        · exact original_okRegs h.init h.simple L0 j b0 hb0 i (hrest i hi) w (lUse_vars hui) r
            (D1Ctx.fixed_initial' h hr (hlt hr))
      rw [D1Ctx.fixed_eq h hr]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hrO, by simp [hcl]⟩)
    · exfalso
      rcases hcases w hadj with rfl | rfl | rfl | hw
      · exact hnu _ (.inl rfl) hun
      · exact hnu _ (.inr rfl) hun
      · rw [D1Ctx.machine_fixed h] at hf; cases hf
      · exact D1Ctx.no_unsp_live h heq hun hw

end CompCert4Lean.Allocator.Complete.D1Moves
