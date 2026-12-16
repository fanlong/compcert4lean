import CompCert4Lean.Allocator.Complete.BuiltinReadiness
import CompCert4Lean.Backend.RTLtypingComplete

/-!
# Principal typing and builtin bases

The types `type_function` infers are principal up to the default: every
register gets either its type in an arbitrary well-typing of the function, or
`Tint`, the solver's default for registers no constraint fixes.  So the
allocator's environment satisfies `BasesReady` (P6) as soon as some
well-typing of the function gives `BA_addptr` bases an integer class.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinBasesPrincipal

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Common.Unityping
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.Allocator.Complete.BridgeAllocation
open CompCert4Lean.Allocator.Complete.BuiltinReadiness

theorem type_function_principal (cfg : CompCert4Lean.Config.CompilerConfig) (f : function)
    (env env' : Env) (h : type_function cfg f = OK env) (hwt : wt_function cfg f env') :
    ∀ r, env r = env' r ∨ env r = Tint := by
  obtain ⟨e1, h1, hs1⟩ := type_code_complete cfg f env' S.initial hwt.wt_instrs
    (UniSolver.satisf_initial RTLtypes.algebra env')
  obtain ⟨e2, h2, hs2⟩ := S_set_list_complete' env' f.fn_params _ e1 hs1 hwt.wt_params
  obtain ⟨e3, h3, hs3⟩ := UniSolver.solve_constraints_complete RTLtypes.algebra env' e2 hs2
  have hsolve : S.solve e2 = OK (UniSolver.makeassign RTLtypes.algebra e3) := by
    simp [S.solve, UniSolver.solve, h3]
  unfold type_function at h
  rw [h1] at h
  simp only [h2, hsolve] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      intro r
      unfold UniSolver.makeassign
      split
      · rename_i ty hty
        exact .inl (hs3.1 r ty hty).symm
      · exact .inr rfl

theorem basesOK_of_typing {env env' : Env} (hp : ∀ r, env r = env' r ∨ env r = Tint)
    (args : List (builtin_arg Reg)) (h : BasesOK env' args = true) : BasesOK env args = true := by
  unfold BasesOK at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro a ha
  have := h a ha
  split
  · rename_i r _
    simp only at this
    unfold cls at this ⊢
    rcases hp r with he | he <;> rw [he]
    · exact this
    · rfl
  · rfl

/-- (P6) from a well-typing: `BasesReady` for the inferred environment follows
from `BasesReady` for any well-typing. -/
theorem basesReady_of_typing (cfg : CompCert4Lean.Config.CompilerConfig) (f : function)
    (env env' : Env) (h : type_function cfg f = OK env) (hwt : wt_function cfg f env')
    (hb : BasesReady f env') : BasesReady f env := by
  intro pc ef args res s hpc
  exact basesOK_of_typing (type_function_principal cfg f env env' h hwt) args (hb pc ef args res s hpc)

end CompCert4Lean.Allocator.Complete.BuiltinBasesPrincipal
