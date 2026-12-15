import CompCert4Lean.Allocator.Complete.D1Kinds
import CompCert4Lean.Allocator.Complete.SegShapes

/-!
# D1 for windows without temporaries

Reloads and spills never occur in original code (their window fails), and returns and branches
create no variable, so no member is local to their windows (`d1_other`).
-/

namespace CompCert4Lean.Allocator.Complete.D1Simple

open CompCert4Lean.Allocator.Complete D1Kinds

theorem run_modify' {f : SpillState → SpillState} {s s' : SpillState} {u : PUnit}
    (h : (modify f : SpillM PUnit).run s = .ok (u, s')) : s' = f s := by
  have h' : (Except.ok (PUnit.unit, f s) : Except String (PUnit × SpillState)) = .ok (u, s') := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  exact h'.2.symm

/-- **D1 for reloads, spills, returns and branches.** -/
theorem d1_other : D1For IsOther := by
  unfold D1For
  intro cfg context source types initial L0 spilled round n F L rec j pre J rest Fpre seg Fpost
    s s' u h hJ
  exfalso
  obtain ⟨s0, sE, hrun, hv0, -, hvE, -, -⟩ := D1Ctx.step h
  have ho := h.origin
  rw [← hv0, hvE] at ho
  unfold spillInstruction at hrun
  obtain ⟨_, s1, h1, hrun⟩ := SpillWindows.run_bind hrun
  have e1 := run_modify' h1
  cases J with
  | reload | spill =>
      simp only at hrun
      exact absurd hrun (by simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        bind, Except.bind])
  | ret =>
      obtain ⟨_, s2, h2, hrun⟩ := SpillWindows.run_bind hrun
      have e2 : s2 = { s1 with code := s1.code.push _ } := run_modify' h2
      have e3 := run_modify' hrun
      rcases ho with ⟨h0, h1'⟩ | ⟨_, _, _, _, hp, _⟩
      · subst e1 e2 e3; simp at h1'; omega
      · cases hp
  | branch =>
      have e2 : sE = { s1 with code := s1.code.push _ } := run_modify' hrun
      rcases ho with ⟨h0, h1'⟩ | ⟨_, _, _, _, hp, _⟩
      · subst e1 e2; simp at h1'; omega
      · cases hp
  | _ => exact hJ

end CompCert4Lean.Allocator.Complete.D1Simple
