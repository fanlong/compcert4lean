import CompCert4Lean.Allocator.Complete.D1Lsc

set_option autoImplicit false

/-!
# D1 for operations

An operation's window takes one of five shapes. A plain operation reloads its operands, computes,
and spills a spilled result, like a load. A two-address operation `first :: rest` has four cases,
depending on whether its result and `first` are spilled: the result's temporary `t` receives
`first` by a move (result spilled, `first` not) or by a reload (both spilled), or the result
itself receives `first` (result unspilled, `first` spilled). Each case is a window
`P ++ J' :: A` for `cover_gen`, whose core variables `X` (at most five, since an operation has at
most four operands, `OArity.o_arity`) hold every register-fixed and every created variable.
-/

namespace CompCert4Lean.Allocator.Complete.D1Op

open CompCert4Lean.Allocator.Complete D1Kinds D1Simple SegShapes LocalCompetitors D1Lsc
open Common.AST Backend Backend.Locations X86.Machregs

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {J : XInstruction} {rest Fpre seg Fpost : List XInstruction}
  {s s' : SpillState} {u : Nat}

/-- `cover_gen` with register-fixed variables replaced by unspilled old ones. -/
theorem cover_weak
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg
      Fpost s s' u)
    (hJ : ∀ ss ds it ft, J ≠ .parmove ss ds it ft) (hcore : FixedRanges.CoreI J = true)
    {P A : List XInstruction} {X : List Nat} {J' : XInstruction}
    (hcore' : FixedRanges.CoreI J' = true) (hseg : seg = P ++ J' :: A)
    {s0 sE : SpillState} (hv0 : s0.variables = s.variables) (hvE : s'.variables = sE.variables)
    (hP : ∀ k ∈ P, FixedRanges.CoreI k = false ∧ (∀ m ∈ liveClobbers cfg F k, m = .AX) ∧
      operandClobbers F k = [])
    (hA : ∀ k ∈ A, ∃ t d, k = .spill t d ∧ t ∈ spared J')
    (hfix : ∀ k ∈ seg, ∀ x ∈ instrVars k, spilled.contains x = false →
      x < s0.variables.size → x ∈ X)
    (hfresh : ∀ x, s0.variables.size ≤ x → x < sE.variables.size → x ∈ X)
    (hend : ∀ x ∈ BudgetAnnotation.xtlDefs J, spilled.contains x = false → x ∈ X)
    (hop : operandClobbers F J' = []) (hlen : X.length ≤ 5) :
    D1Goal context F (buildInterference cfg F L) u := by
  rw [hv0] at hfix hfresh
  rw [← hvE] at hfresh
  refine cover_gen h hJ hcore hcore' hseg hP hA (fun k hk x hx r hr => hfix k hk x hx ?_ ?_)
    hfresh hend hop hlen
  · cases hc : spilled.contains x
    · rfl
    · exact absurd hr (h.nofix _ _ hc)
  · refine Nat.lt_of_not_le fun hle => ?_
    rw [D1Temps.fresh_unfixed h (Nat.le_trans h.win.exp.vars.1 hle)] at hr
    cases hr

end

/-- The instruction variables of a reload of a spilled value into a temporary at least `N`
are spilled or at least `N`. -/
theorem reload_vars {sp : IndexSet} {v t x N : Nat} (hv : sp.contains v = true) (ht : N ≤ t)
    (hx : x ∈ instrVars (.reload v t)) (hs : sp.contains x = false) (hN : x < N) : False := by
  simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [hv] at hs; cases hs
  · omega

theorem rl_code {sp : IndexSet} {s0 s1 : SpillState} {vs vs' : List Nat} (hrl : RLsSum sp s0 vs vs' s1) :
    ∃ c, s1.code.toList = s0.code.toList ++ c ∧ ∀ k ∈ c, ∃ v t, k = .reload v t ∧
      sp.contains v = true ∧ s0.variables.size ≤ t := by
  obtain ⟨c, hc, hci⟩ := hrl.code
  exact ⟨c, hc, fun k hk => by
    obtain ⟨v, t, rfl, -, hv, ht, -⟩ := hci k hk
    exact ⟨v, t, rfl, hv, ht⟩⟩

/-- **D1 for operations.** -/
theorem d1_op : D1For IsOp := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨o, args, d, rfl⟩ : ∃ o args d, J = .op o args d := by
    cases J <;> first | exact ⟨_, _, _, rfl⟩ | exact (hJ : False).elim
  have har := D1Ctx.arity h
  simp only [OArity.LenLe] at har
  have hnp : ∀ ss ds it ft, XInstruction.op o args d ≠ .parmove ss ds it ft :=
    fun _ _ _ _ => nofun
  obtain ⟨s0, sE, hrun, hv0, hc0, hvE, hcE, -⟩ := D1Ctx.step h
  unfold spillInstruction at hrun
  obtain ⟨_, s1, h1, hrun⟩ := SpillWindows.run_bind hrun
  obtain ⟨e1v, e1c⟩ := trim_run h1
  simp only at hrun
  split at hrun
  · rename_i _ _ first rst htwo _
    simp only [List.length_cons] at har
    split at hrun
    · -- neither spilled
      rename_i _ _ hd hf
      obtain ⟨rsE, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
      have hrl := rls_sum spilled (reloads_rls spilled h2)
      obtain ⟨_, s3, h3, hrun⟩ := SpillWindows.run_bind hrun
      have e3 := run_modify' h3
      have e4 := run_modify' hrun
      subst e3 e4
      obtain ⟨c, hc, hci⟩ := rl_code hrl
      refine lsc_cover h hnp rfl (J' := .op o (first :: rsE) d) rfl (R := c) (A := [])
        (hv0 := hv0) (hvE := hvE) (D1Ctx.seg_eq h hc0 hcE (by simp [hc, e1c])) (fun k hk => by rw [← e1v]; exact hci k hk) (fun k hk => by simp at hk)
        (fun x h1' h2' => ?_) (fun x hx _ => ?_) rfl ?_
      · simp only [Array.size_push] at h2'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrl.fresh x (by rw [e1v]; exact h1') h2'))
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; simp [instrVars]
      · simp only [instrVars, List.length_cons, hrl.length]; omega
    · -- result spilled, `first` not
      rename_i _ _ hd hf
      obtain ⟨t, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨info, -, rfl, rfl⟩ := Provenance.spillTemporary_run d s1 t s2 h2
      obtain ⟨rsE, s3, h3, hrun⟩ := SpillWindows.run_bind hrun
      have hrl := rls_sum spilled (reloads_rls spilled h3)
      obtain ⟨_, s4, h4, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s5, h5, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s6, h6, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s7, h7, hrun⟩ := SpillWindows.run_bind hrun
      have e4 := run_modify' h4
      have e5 := run_modify' h5
      have e6 := run_modify' h6
      have e7 := run_modify' h7
      have e8 := run_modify' hrun
      subst e4 e5 e6 e7 e8
      obtain ⟨c, hc, hci⟩ := rl_code hrl
      have hV : s1.variables.size = s0.variables.size := by rw [e1v]
      simp only [Array.size_push] at hci
      have hseg : seg = (c ++ [.move first s1.variables.size]) ++
          XInstruction.op o (s1.variables.size :: rsE) s1.variables.size ::
          [.spill s1.variables.size d] := by
        rw [D1Ctx.seg_eq h hc0 hcE (X := c ++ [.move first s1.variables.size,
          .op o (s1.variables.size :: rsE) s1.variables.size, .spill s1.variables.size d])
          (by simp [hc, e1c])]
        all_goals simp
      refine cover_weak h hnp rfl rfl hseg hv0 hvE (X := first :: s1.variables.size :: rsE)
        (fun k hk => ?_) (fun k hk => ?_) (fun k hk x hx hs hlt => ?_) (fun x h1' h2' => ?_)
        (fun x hx hs => ?_) rfl ?_
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨v, t, rfl, -⟩ := hci k hk; exact ⟨rfl, reload_clob⟩
        · simp only [List.mem_singleton] at hk; subst hk; exact ⟨rfl, move_clob⟩
      · simp only [List.mem_singleton] at hk; subst hk
        exact ⟨_, _, rfl, by simp [spared]⟩
      · rw [hseg] at hk
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hk
        rcases hk with (hk | rfl) | rfl | rfl
        · obtain ⟨v, t, rfl, hv, ht⟩ := hci k hk
          exact (reload_vars hv ht hx hs (by omega)).elim
        · simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
        · simp only [instrVars, List.mem_cons] at hx ⊢; grind
        · simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · simp
          · rw [hd] at hs; cases hs
      · simp only [Array.size_push] at h2'
        by_cases hx : x < s1.variables.size + 1
        · exact List.mem_cons_of_mem _ (List.mem_cons.2 (.inl (by omega)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (hrl.fresh x (by simp; omega) h2'))
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; rw [hd] at hs; cases hs
      · simp only [List.length_cons, hrl.length]; omega
    · -- result unspilled, `first` spilled
      rename_i _ _ hd hf
      obtain ⟨_, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s3, h3, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s4, h4, hrun⟩ := SpillWindows.run_bind hrun
      have e2 := run_modify' h2
      have e3 := run_modify' h3
      have e4 := run_modify' h4
      subst e2 e3 e4
      obtain ⟨rsE, s5, h5, hrun⟩ := SpillWindows.run_bind hrun
      have hrl := rls_sum spilled (reloads_rls spilled h5)
      obtain ⟨_, s6, h6, hrun⟩ := SpillWindows.run_bind hrun
      have e6 := run_modify' h6
      have e7 := run_modify' hrun
      subst e6 e7
      obtain ⟨c, hc, hci⟩ := rl_code hrl
      have hseg : seg = (.move first d :: c) ++ XInstruction.op o (d :: rsE) d :: [] := by
        rw [D1Ctx.seg_eq h hc0 hcE (X := .move first d :: c ++ [.op o (d :: rsE) d])
          (by simp [hc, e1c])]
        all_goals simp
      refine cover_weak h hnp rfl rfl hseg hv0 hvE (X := d :: rsE)
        (fun k hk => ?_) (fun k hk => by simp at hk) (fun k hk x hx hs hlt => ?_)
        (fun x h1' h2' => ?_) (fun x hx hs => ?_) rfl ?_
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨rfl, move_clob⟩
        · obtain ⟨v, t, rfl, -⟩ := hci k hk; exact ⟨rfl, reload_clob⟩
      · rw [hseg] at hk
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | hk | rfl
        · simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rw [hf] at hs; cases hs
          · simp
        · obtain ⟨v, t, rfl, hv, ht⟩ := hci k hk
          exact (reload_vars hv ht hx hs (by simp [e1v] at ht ⊢; omega)).elim
        · simp only [instrVars, List.mem_cons] at hx ⊢; grind
      · simp only [Array.size_push] at h2'
        exact List.mem_cons_of_mem _ (hrl.fresh x (by simpa [e1v] using h1') h2')
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; simp
      · simp only [List.length_cons, hrl.length]; omega
    · -- both spilled
      rename_i _ _ hd hf
      obtain ⟨t, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨info, -, rfl, rfl⟩ := Provenance.spillTemporary_run d s1 t s2 h2
      obtain ⟨_, s3, h3, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s4, h4, hrun⟩ := SpillWindows.run_bind hrun
      have e3 := run_modify' h3
      have e4 := run_modify' h4
      subst e3 e4
      obtain ⟨rsE, s5, h5, hrun⟩ := SpillWindows.run_bind hrun
      have hrl := rls_sum spilled (reloads_rls spilled h5)
      obtain ⟨_, s6, h6, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s7, h7, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s8, h8, hrun⟩ := SpillWindows.run_bind hrun
      obtain ⟨_, s9, h9, hrun⟩ := SpillWindows.run_bind hrun
      have e6 := run_modify' h6
      have e7 := run_modify' h7
      have e8 := run_modify' h8
      have e9 := run_modify' h9
      have e10 := run_modify' hrun
      subst e6 e7 e8 e9 e10
      obtain ⟨c, hc, hci⟩ := rl_code hrl
      simp only [Array.size_push] at hci
      have hseg : seg = (.reload first s1.variables.size :: c) ++
          XInstruction.op o (s1.variables.size :: rsE) s1.variables.size ::
          [.spill s1.variables.size d] := by
        rw [D1Ctx.seg_eq h hc0 hcE (X := .reload first s1.variables.size :: c ++
          [.op o (s1.variables.size :: rsE) s1.variables.size, .spill s1.variables.size d])
          (by simp [hc, e1c])]
        all_goals simp
      refine cover_weak h hnp rfl rfl hseg hv0 hvE (X := s1.variables.size :: rsE)
        (fun k hk => ?_) (fun k hk => ?_) (fun k hk x hx hs hlt => ?_) (fun x h1' h2' => ?_)
        (fun x hx hs => ?_) rfl ?_
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact ⟨rfl, reload_clob⟩
        · obtain ⟨v, t, rfl, -⟩ := hci k hk; exact ⟨rfl, reload_clob⟩
      · simp only [List.mem_singleton] at hk; subst hk
        exact ⟨_, _, rfl, by simp [spared]⟩
      · rw [hseg] at hk
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hk
        rcases hk with rfl | hk | rfl | rfl
        · exact (reload_vars hf (Nat.le_refl _) hx hs (by rw [e1v]; exact hlt)).elim
        · obtain ⟨v, t, rfl, hv, ht⟩ := hci k hk
          exact (reload_vars hv ht hx hs (by rw [e1v]; omega)).elim
        · simp only [instrVars, List.mem_cons] at hx ⊢; grind
        · simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · simp
          · rw [hd] at hs; cases hs
      · simp only [Array.size_push] at h2'
        by_cases hx : x < s1.variables.size + 1
        · exact List.mem_cons.2 (.inl (by rw [e1v] at hx ⊢; omega))
        · exact List.mem_cons_of_mem _ (hrl.fresh x (by simp; omega) h2')
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; rw [hd] at hs; cases hs
      · simp only [List.length_cons, hrl.length]; omega
  · -- a plain operation
    obtain ⟨argsE, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
    have hrl := rls_sum spilled (reloads_rls spilled h2)
    obtain ⟨⟨d', after⟩, s3, h3, hrun⟩ := SpillWindows.run_bind hrun
    have hsv := saveValue_sv spilled h3
    obtain ⟨_, s4, h4, hrun⟩ := SpillWindows.run_bind hrun
    have e4 := run_modify' h4
    obtain ⟨c, hc, hci⟩ := rl_code hrl
    have hR : ∀ k ∈ c, ∃ v t, k = .reload v t ∧ spilled.contains v = true ∧
        s0.variables.size ≤ t := fun k hk => by rw [← e1v]; exact hci k hk
    have hfr : ∀ x, s0.variables.size ≤ x → x < s2.variables.size → x ∈ argsE :=
      fun x a b => hrl.fresh x (by rw [e1v]; exact a) b
    rcases hsv with ⟨hd, he, rfl⟩ | ⟨hd, info, -, he, rfl⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [List.forM_nil] at hrun
      obtain ⟨-, rfl⟩ := run_pure' hrun
      subst e4
      refine lsc_cover h hnp rfl (J' := .op o argsE d') rfl (R := c) (A := [])
        (hv0 := hv0) (hvE := hvE) (D1Ctx.seg_eq h hc0 hcE (by simp [hc, e1c])) hR
        (fun k hk => by simp at hk) (fun x h1' h2' => ?_) (fun x hx _ => ?_) rfl ?_
      · exact List.mem_cons_of_mem _ (hfr x h1' (by simpa using h2'))
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; simp [instrVars]
      · simp only [instrVars, List.length_cons, hrl.length]; omega
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [List.forM_cons, List.forM_nil] at hrun
      obtain ⟨_, s5, h5, hrun⟩ := SpillWindows.run_bind hrun
      have e5 := run_modify' h5
      obtain ⟨-, rfl⟩ := run_pure' hrun
      subst e5
      refine lsc_cover h hnp rfl (J' := .op o argsE s2.variables.size) rfl (R := c)
        (A := [.spill s2.variables.size d]) (hv0 := hv0) (hvE := hvE)
        (D1Ctx.seg_eq h hc0 hcE (by subst e4; simp [hc, e1c])) hR (fun k hk => ?_)
        (fun x h1' h2' => ?_) (fun x hx hs => ?_) rfl ?_
      · simp only [List.mem_singleton] at hk
        subst hk
        exact ⟨_, _, rfl, hd, Nat.le_trans (by rw [e1v]; exact Nat.le_refl _) hrl.size, by simp [spared]⟩
      · subst e4
        simp only [Array.size_push] at h2'
        by_cases hx : x < s2.variables.size
        · exact List.mem_cons_of_mem _ (hfr x h1' hx)
        · simp only [instrVars, List.mem_cons]; exact .inl (by omega)
      · simp only [BudgetAnnotation.xtlDefs, List.mem_singleton] at hx
        subst hx; rw [hd] at hs; cases hs
      · simp only [instrVars, List.length_cons, hrl.length]; omega

end CompCert4Lean.Allocator.Complete.D1Op
