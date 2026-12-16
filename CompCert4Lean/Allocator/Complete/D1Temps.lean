import CompCert4Lean.Allocator.Complete.D1Kinds

/-!
# Unfixed competitors are window or visible temporaries

`temps_part`: in the window of a non-parallel-move instruction `J`, an unfixed competitor of a
local member is a temporary created by the window or a visible equation temporary.
`machine_fixed`: machine-register variables are fixed to their register in a spill round.
-/

namespace CompCert4Lean.Allocator.Complete.D1Temps

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate DegenerateOfPeeling
open InterferenceSound LocalCompetitors LivenessSound SpillExpansion SpillDefs CrossingCount
open D1Kinds BoundaryRegisters SpillLiveness SlotSeparation XTLFixed
open Common.AST Backend Backend.Locations X86.Machregs

/-- A variable no instruction reads is dead at every block end. -/
theorem never_read_dead {f : XFunction} {L : Liveness} (hr : analyzeLiveness f = .ok L)
    (hpost : PostFixpoint f L) {w : Nat}
    (hw : ∀ (k : Nat) (b : XBlock), f.blocks[k]? = some b → ∀ y ∈ b.instructions, ¬ LUse y w)
    (i : Nat) : w ∉ L.after[i]?.getD {} := by
  let P : Liveness := ⟨L.before.map fun S => S.erase w, L.after.map fun S => S.erase w⟩
  have getE : ∀ (a : Array IndexSet) (k x : Nat),
      x ∈ (a.map fun S => S.erase w)[k]?.getD {} ↔ x ≠ w ∧ x ∈ a[k]?.getD {} := by
    intro a k x
    rw [Array.getElem?_map]
    cases a[k]? with
    | none => simp
    | some S => simp only [Option.map_some, Option.getD_some, mem_erase']
  have hP : PostFixpoint f P := by
    intro k b hb
    obtain ⟨h1, h2⟩ := hpost k b hb
    refine ⟨fun s hs y hy => ?_, fun y hy => ?_⟩
    · rw [getE] at hy ⊢; exact ⟨hy.1, h1 s hs y hy.2⟩
    · rw [getE]
      have hsub : Sub (P.after[k]?.getD {}) (L.after[k]?.getD {}) := fun z hz => ((getE _ _ z).1 hz).2
      refine ⟨fun hyw => ?_, h2 y (foldr_liveBefore_mono f _ hsub y hy)⟩
      subst hyw
      rcases foldr_upper f _ _ y hy with ⟨h, -⟩ | ⟨k', hk, hu⟩
      · exact ((getE _ _ _).1 h).1 rfl
      · exact hw k b hb k' hk hu
  have hb := analyzeLiveness_least hr hP i
  exact fun h => ((getE _ _ _).1 (hb.2 w h)).1 rfl

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

/-- Machine-register variables keep their register in the round. -/
theorem machine_fixed
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) (m : mreg) : (variableInfo F (machineIndex m)).fixed = some (.R m) := by
  have hext := XTLFixed.insertSpills_ext h.round_ok
  rw [XTLFixed.eliminateDeadCode_vars] at hext
  have hb := (XTLFixed.buildXTL_binv h.init).2 m
  rw [SlotShape.fixed_eq_fixedAt]
  unfold fixedAt at hb ⊢
  rw [hext.2.1 _ hb.1]
  exact hb.2

/-- Fresh variables of the round are unfixed. -/
theorem fresh_unfixed
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u) {x : Nat} (hx : (eliminateDeadCode initial L0).1.variables.size ≤ x) :
    (variableInfo F x).fixed = none := by
  have hext := XTLFixed.insertSpills_ext h.round_ok
  rw [SlotShape.fixed_eq_fixedAt]
  unfold fixedAt
  cases hv : F.variables[x]? with
  | none => rfl
  | some v => simpa using hext.2.2 x v hx hv

/-- **Unfixed competitors.** In the window of a non-parallel-move instruction, an unfixed
competitor of a local member was created by the window or is a visible equation temporary. -/
theorem temps_part
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u)
    (hJ : ∀ ss ds it ft, J ≠ .parmove ss ds it ft) {rank : Nat → Nat} {w : Nat}
    (hadj : Adj (buildInterference cfg F L) u w)
    (hc : competes context F (buildInterference cfg F L) rank
      (nodeClass F (buildInterference cfg F L) u) u w = true)
    (hunf : (variableInfo F w).fixed = none) :
    w ∈ temps (vis (SpillTraversal.roundAge round) J s.equations) ∨
      (s.variables.size ≤ w ∧ w < s'.variables.size) := by
  have hO := MemberOrigin.origVars h.types_ok h.init L0
  have hpred := MemberOrigin.predWF_O h.types_ok h.init L0
  have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ h.round_ok
  have hpost : PostFixpoint F L := analyzeLiveness_post F (predWF_of_sameCFG hcfg hpred) L h.live
  have hunsp : (buildInterference cfg F L |>.costs[w]?.getD {}).unspillable = true := by
    rcases D1Kinds.competes_cases hc with ⟨r, hr, -⟩ | ⟨-, hu, -⟩
    · rw [hunf] at hr; cases hr
    · exact hu
  have hnotm : ∀ m, w ≠ machineIndex m := fun m he => by
    rw [he, machine_fixed h m] at hunf; cases hunf
  obtain ⟨-, hwb, hft, hseg⟩ := h.win.facts hO h.eqs
  -- the positional cases
  obtain ⟨a, ins, c, hsplit, hcases⟩ := local_cases cfg h.live hpost h.loc hadj
  have hins : ins ∈ seg := by rw [hsplit]; simp
  have hcsub : ∀ k ∈ c, k ∈ seg := fun k hk => by rw [hsplit]; simp [hk]
  -- where `w` can be
  have hwhere : (∃ k ∈ seg, w ∈ instrVars k) ∨
      w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) := by
    rcases hcases with ⟨hw, -⟩ | ⟨m, -, rfl, -⟩ | ⟨m, -, rfl, -⟩
    · rcases hw with hw | hw | ⟨k, hk, hu⟩
      · exact .inl ⟨ins, hins, hw⟩
      · exact .inr hw
      · exact .inl ⟨k, hcsub k hk, lUse_vars hu⟩
    · exact absurd rfl (hnotm m)
    · exact absurd rfl (hnotm m)
  rcases MemberOrigin.unsp_origin h.types_ok h.init L0 h.round_ok L w hunsp with hV | hscr
  · rcases hwhere with ⟨k, hk, hwk⟩ | hend
    · have := h.win.mention hO h.eqs (List.mem_flatMap.2 ⟨k, hk, hwk⟩) hV
      exact this.symm
    · have hS : ∀ x ∈ L.after[j]?.getD {}, (eliminateDeadCode initial L0).1.variables.size ≤ x →
          LiveLeast.LiveA F j x := fun x hx _ => ((LiveLeast.analyzeLiveness_live h.live) j x).2 hx
      have hmem := d3_after h.rec_ok hpred hcfg hO h.win.exp h.win.run _ hS w hend hV
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
      obtain ⟨o, ho, -, ht⟩ := trimEquations_sublist 3 _ _ e he
      rcases hft.eqs o ho (ht ▸ hV) with hv | hd | hal
      · exact .inl (SpillExpansion.temps_vis_clearIf _ _ _ _ (ht ▸ hv))
      · exact .inr (ht ▸ hwb.defs _ hd (ht ▸ hV))
      · simp at hal
  · exfalso
    obtain ⟨k0, b0, pre0, ss, ds, it, ft, post0, hb0, hs0, hu0⟩ := hscr
    obtain ⟨c0, hc0, y0, hy0, hv0⟩ := MemberOrigin.o_temps L0 k0 b0 hb0 (.parmove ss ds it ft)
      (by rw [hs0]; simp) w (by rcases hu0 with rfl | rfl <;> simp [TempsDead.temps])
    have hTm : MemberOrigin.TmOf initial w := ⟨k0, c0, hc0, y0, hy0, hv0⟩
    have hoth := MemberOrigin.f_others h.init L0 hpred h.round_ok hTm
    have hnr : ∀ (k : Nat) (b : XBlock), F.blocks[k]? = some b → ∀ y ∈ b.instructions,
        ¬ LUse y w := fun k b hb y hy hu =>
      hoth k b hb y hy (TempsDead.uses_others y w (SpillExpansion.lUse_uses y w hu))
    obtain ⟨bj, hbj, hcode⟩ := h.loc.block
    have hinblock : ∀ k ∈ seg, k ∈ bj.instructions := fun k hk => by rw [hcode]; simp [hk]
    rcases hwhere with ⟨k, hk, hwk⟩ | hend
    · -- `k` is not a parallel move, so it names `w` among its others
      have hnp0 := MemberOrigin.spillInstruction_noTemps (n := Fpre.length) spilled
        (SpillTraversal.roundAge round) J (by
          cases J with
          | parmove => exact absurd rfl (hJ _ _ _ _)
          | _ => rfl)
      rw [XTLFixed.pres_unfold] at hnp0
      obtain ⟨s0, s1, hr, -, hc0, -, hcE, -⟩ := D1Kinds.D1Ctx.step h
      have hnp := hnp0 s0 (by intro y hy; rw [hc0, h.win.exp.code.1] at hy; simp at hy)
        () s1 hr
      have hkt : TempsDead.temps k = [] := hnp k (by rw [← hcE, h.win.exp.code.2]; simpa using hk)
      have hok : w ∈ TempsDead.others k := by
        cases k <;> simp_all [TempsDead.temps, TempsDead.others]
      exact hoth j bj hbj k (hinblock k hk) hok
    · rcases foldr_upper F Fpost _ w hend with ⟨hw, -⟩ | ⟨k, hk, hu⟩
      · exact never_read_dead h.live hpost hnr j hw
      · exact hnr j bj hbj k (by rw [hcode]; simp [hk]) hu

end

end CompCert4Lean.Allocator.Complete.D1Temps
