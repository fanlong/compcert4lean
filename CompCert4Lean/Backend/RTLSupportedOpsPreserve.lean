import CompCert4Lean.Backend.RTLSupportedOps
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Tailcall, Renumber and Unusedglob keep RTL supported

`NoUnsupportedOps` is stated per instruction. Tailcall rewrites calls into
tail calls, Renumber renames nodes, and Unusedglob drops global definitions;
none touches an operation or a chunk.
-/

namespace CompCert4Lean.Backend.RTLSupportedOps

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

/-- Passes that rewrite instructions in place keep support when each rewrite
does. -/
theorem transf_function_ok (tr : node → instruction → instruction) (f : function)
    (htr : ∀ pc i, PTree.get pc f.fn_code = some i → instrOK i = true → instrOK (tr pc i) = true)
    (hf : NoUnsupportedOps f) : NoUnsupportedOps (RTL.transf_function tr f) := by
  intro pc i hi
  have hi : Option.map (tr pc) (PTree.get pc f.fn_code) = some i :=
    (CompCert4Lean.Backend.RTLtyping.get_transf tr f pc).symm.trans hi
  cases h : PTree.get pc f.fn_code with
  | none => simp [h] at hi
  | some j =>
      simp [h] at hi
      subst hi
      exact htr pc j h (hf pc j h)

theorem program_transform_ok (tf : function → function)
    (h : ∀ f, NoUnsupportedOps f → NoUnsupportedOps (tf f)) (p : program)
    (hp : NoUnsupportedOpsProgram p) :
    NoUnsupportedOpsProgram (transform_program (CompCert4Lean.Common.AST.transf_fundef tf) p) := by
  intro i fd hmem
  obtain ⟨⟨j, gd⟩, hin, heq⟩ := List.mem_map.mp hmem
  cases gd with
  | Gfun f0 =>
      simp only [transform_program_globdef] at heq
      cases heq
      have h0 := hp _ _ hin
      cases f0 with
      | Internal f => exact h f h0
      | External _ => trivial
  | Gvar v => simp [transform_program_globdef] at heq

/-! ## Tailcall -/

theorem tailcall_transf_function_ok (cfg : Cfg) (f : function) (hf : NoUnsupportedOps f) :
    NoUnsupportedOps (Tailcall.transf_function cfg f) := by
  unfold Tailcall.transf_function
  split
  · apply transf_function_ok _ f _ hf
    intro pc i _ hi
    cases i with
    | Icall sig ros args res s =>
        simp only [Tailcall.transf_instr]
        split <;> rfl
    | _ => exact hi
  · exact hf

theorem tailcall_transf_program_ok (cfg : Cfg) (p : program) (hp : NoUnsupportedOpsProgram p) :
    NoUnsupportedOpsProgram (Tailcall.transf_program cfg p) :=
  program_transform_ok _ (tailcall_transf_function_ok cfg) p hp

/-! ## Renumber -/

theorem renum_instr_ok (pnum : PTree.t positive) (i : instruction) :
    instrOK (Renumber.renum_instr pnum i) = instrOK i := by
  cases i <;> rfl

theorem renumber_transf_function_ok (f : function) (hf : NoUnsupportedOps f) :
    NoUnsupportedOps (Renumber.transf_function f) := by
  intro pc' i' hi'
  obtain ⟨pc, i, hi, _, rfl⟩ :=
    CompCert4Lean.Backend.RTLtyping.renum_cfg_origin _ f.fn_code pc' i' hi'
  rw [renum_instr_ok]
  exact hf pc i hi

theorem renumber_transf_program_ok (p : program) (hp : NoUnsupportedOpsProgram p) :
    NoUnsupportedOpsProgram (Renumber.transf_program p) :=
  program_transform_ok _ renumber_transf_function_ok p hp

/-! ## Unusedglob -/

theorem unusedglob_transf_program_ok (p p' : program) (hp : NoUnsupportedOpsProgram p)
    (ht : Unusedglob.transform_program p = OK p') : NoUnsupportedOpsProgram p' := by
  unfold Unusedglob.transform_program at ht
  dsimp only at ht
  split at ht
  · cases ht
  · split at ht
    · cases ht
      intro i fd hm
      rcases CompCert4Lean.Backend.RTLtyping.filter_globdefs_mem _ [] _ _ hm with h | h
      · cases h
      · exact hp i fd (List.mem_reverse.mp h)
    · cases ht

end CompCert4Lean.Backend.RTLSupportedOps
