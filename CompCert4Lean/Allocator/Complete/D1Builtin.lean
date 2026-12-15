import CompCert4Lean.Allocator.Complete.D1BuiltinReload
import CompCert4Lean.Allocator.Complete.D1BuiltinSave

set_option autoImplicit false

/-!
# D1 for builtins

A member local to a builtin's window was created by it (`D1Ctx.origin`; a builtin is no parallel
move), so it is a reload temporary (`d1_builtin_reload`) or a save temporary
(`d1_builtin_save`): the reloads create exactly the fresh variables below the reload chain's end
(`rls_reloads`), the saves those above (`sb_spills`).
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete SegShapes
open Common.AST Backend X86.Machregs Backend.Locations

/-! ## Every fresh variable has its reload or its save -/

theorem rls_reloads {spilled : IndexSet} : ∀ {s0 s1 : SpillState} {vs vs' : List Nat},
    RLs spilled s0 vs vs' s1 → ∃ c, s1.code.toList = s0.code.toList ++ c ∧
      ∀ t, s0.variables.size ≤ t → t < s1.variables.size → ∃ v, XInstruction.reload v t ∈ c
  | _, _, _, _, .nil s => ⟨[], by simp, fun t h1 h2 => absurd h2 (by omega)⟩
  | s0, s2, v :: vs, v' :: vs', .cons (s1 := s1) h1 hr => by
      obtain ⟨c2, hc2, ht2⟩ := rls_reloads hr
      rcases h1 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, info, -, rfl, rfl⟩
      · exact ⟨c2, hc2, ht2⟩
      · exact ⟨c2, hc2, ht2⟩
      · refine ⟨.reload v s0.variables.size :: c2, by rw [hc2]; simp, fun t h1 h2 => ?_⟩
        by_cases ht : t = s0.variables.size
        · exact ⟨v, by rw [ht]; exact List.mem_cons_self⟩
        · obtain ⟨w, hw⟩ := ht2 t (by simp only [Array.size_push]; omega) h2
          exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem sb_spills {spilled : IndexSet} : ∀ {res : builtin_res Nat}
    {r : builtin_res Nat × List XInstruction} {s1 s2 : SpillState}, SB spilled s1 res r s2 →
    ∀ t, s1.variables.size ≤ t → t < s2.variables.size → ∃ v, XInstruction.spill t v ∈ r.2
  | .BR v, r, s1, s2, h => by
      obtain ⟨v', after, rfl, h⟩ := h
      rcases h with ⟨-, hr, rfl⟩ | ⟨-, info, -, hr, rfl⟩
      · intro t h1 h2; simp only at h2; omega
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        intro t h1 h2
        simp only [Array.size_push] at h2
        exact ⟨v, by simp; omega⟩
  | .BR_none, r, s1, s2, h => by
      obtain ⟨rfl, rfl⟩ := h
      intro t h1 h2; omega
  | .BR_splitlong hi lo, r, s0, s2, h => by
      obtain ⟨hi', lo', c1, c2, s1, rfl, h1, h2⟩ := h
      intro t ht1 ht2
      by_cases ht : t < s1.variables.size
      · obtain ⟨v, hv⟩ := sb_spills h1 t ht1 ht
        exact ⟨v, List.mem_append_left _ hv⟩
      · obtain ⟨v, hv⟩ := sb_spills h2 t (by omega) ht2
        exact ⟨v, List.mem_append_right _ hv⟩

/-! ## D1 for builtins -/

section
variable {cfg : Config.CompilerConfig} {context : AllocationContext} {source : RTL.function}
  {types : RTLtyping.regenv} {initial : XFunction} {L0 : Liveness} {spilled : IndexSet}
  {round n : Nat} {F : XFunction} {L : Liveness} {rec : Nat → SpillState × SpillState} {j : Nat}
  {pre : List XInstruction} {ext : external_function} {args : List (builtin_arg Nat)}
  {res : builtin_res Nat} {rest Fpre seg Fpost : List XInstruction} {s s' : SpillState} {u : Nat}

open D1Kinds in
/-- A member local to a builtin's window is a reload or a save temporary. -/
theorem builtin_member
    (h : D1Ctx cfg context source types initial L0 spilled round n F L rec j pre
      (.builtin ext args res) rest Fpre seg Fpost s s' u) :
    (∃ v, XInstruction.reload v u ∈ seg) ∨ ∃ v, XInstruction.spill u v ∈ seg := by
  have hx := h.win.exp
  obtain ⟨hu1, hu2⟩ : s.variables.size ≤ u ∧ u < s'.variables.size := by
    rcases h.origin with h' | ⟨_, _, _, _, hp, _⟩
    · exact h'
    · cases hp
  obtain ⟨sE, hr, hsE⟩ := SpillStep.spillStep_run hx.run
  have hc0 : (SpillStep.clearIf (SpillStep.blockTouches (eliminateDeadCode initial L0).1 j) s).code =
      s.code := by simp
  have hcE : s'.code = sE.code := by rw [hsE]; simp
  have hvE : s'.variables = sE.variables := by rw [hsE]; simp
  cases hn : builtinNeedsRegisters ext
  · obtain ⟨t0, s2, res', after, ht0v, ht0c, hSB, -, hvE2, -, hcodeE⟩ := annot_window hn hr
    have hseg := D1Lsc.D1Ctx.seg_eq h (ht0c.trans hc0) hcE hcodeE
    obtain ⟨v, hv⟩ := sb_spills hSB u (by rw [ht0v]; simpa using hu1)
      (by rw [← hvE2, ← hvE]; exact hu2)
    exact .inr ⟨v, by rw [hseg]; exact List.mem_cons_of_mem _ hv⟩
  · obtain ⟨t0, s1, s2, args', res', after, ht0v, ht0c, -, -, hRLs, hSB, -, hvE2, -,
      hcodeE, -⟩ := builtin_window hn hr
    obtain ⟨Rc, hRcc, hRc⟩ := rls_reloads hRLs
    have hseg : seg = Rc ++ .builtin ext args' res' :: after :=
      D1Lsc.D1Ctx.seg_eq h (ht0c.trans hc0) hcE (by rw [hcodeE, hRcc]; simp)
    by_cases hu : u < s1.variables.size
    · obtain ⟨v, hv⟩ := hRc u (by rw [ht0v]; simpa using hu1) hu
      exact .inl ⟨v, by rw [hseg]; exact List.mem_append_left _ hv⟩
    · obtain ⟨v, hv⟩ := sb_spills hSB u (by omega) (by rw [← hvE2, ← hvE]; exact hu2)
      exact .inr ⟨v, by rw [hseg]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)⟩

end

open D1Kinds in
/-- **D1 for builtins.** -/
theorem d1_builtin : D1For IsBuiltin := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  obtain ⟨ext, args, res, rfl⟩ : ∃ ext args res, J = .builtin ext args res := by
    cases J <;> first | exact ⟨_, _, _, rfl⟩ | exact (hJ : False).elim
  rcases builtin_member h with hu | hu
  · exact d1_builtin_reload h hu
  · exact d1_builtin_save h hu

end CompCert4Lean.Allocator.Complete.D1Builtin
