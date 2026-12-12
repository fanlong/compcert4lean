import CompCert4Lean.Prototype.SwitchValid
import CompCert4Lean.Cfrontend.FrontendComplete
import CompCert4Lean.Cfrontend.FrontendHelpers

/-!
# The frontend and Selection succeed under the source checks

`sel_program_succeeds` reduces Selection's success to its three failure sites:
`get_helpers`, `type_function` on each function, and the `validate_switch`
checks of `sel_stmt` (`SwitchValid.sel_stmt_succeeds`). `frontend_succeeds`
composes the §7 results: from a CompCert C program on which SimplExpr succeeds
and which passes `CsyntaxOk.programOk`, `CsyntaxTy.programTy`,
`FrontendFresh.FreshIdents`, `FrontendForms.StackFits` and
`FrontendHelpers.HelpersDeclared`, SimplLocals, Cshmgen, Cminorgen and
Selection (with the prototype switch oracle) all succeed, and
`frontend_succeeds_source` drops the SimplExpr hypothesis.
-/

namespace CompCert4Lean.Prototype.FrontendSuccess

open Common.AST Common.Errors
open Foundation.Numbers.Rocq.Coq
open Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open Lib.IEEE754_extra (Bexact_inverse_certificate)
open SwitchValid (SwValid)

variable [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [Bexact_inverse_certificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

/-- Selection succeeds when `get_helpers` does and every internal function infers
types and has switches that validate. -/
theorem sel_program_succeeds (cfg : Config.CompilerConfig) (oracle) (p : Backend.Cminor.program)
    (hh : ∃ hf, Backend.Selection.get_helpers (prog_defmap p) = .OK hf)
    (ht : ∀ i g, (i, Gfun (Internal g)) ∈ p.prog_defs →
      ∃ env, Backend.Cminortyping.type_function g = .OK env)
    (hs : ∀ i g, (i, Gfun (Internal g)) ∈ p.prog_defs → SwValid oracle g.fn_body) :
    ∃ p', Backend.Selection.sel_program cfg oracle p = .OK p' := by
  obtain ⟨hf, hhf⟩ := hh
  obtain ⟨defs, hdefs⟩ := Cfrontend.FrontendFresh.transf_globdefs_succeeds
    (fun _ fd => Backend.Selection.sel_fundef cfg oracle (prog_defmap p) hf fd)
    (fun _ v => (.OK v : res Unit)) p.prog_defs
    (fun i fd hm => by
      cases fd with
      | External _ => exact ⟨_, rfl⟩
      | Internal g =>
          obtain ⟨env, he⟩ := ht i g hm
          letI : Backend.SplitLong.helper_functions := hf
          obtain ⟨s', hs'⟩ := SwitchValid.sel_stmt_succeeds cfg oracle
            (prog_defmap p) (Backend.Selection.known_id g) env g.fn_body .Sskip (hs i g hm)
          simp only [Backend.Selection.sel_fundef, transf_partial_fundef,
            Backend.Selection.sel_function, he, hs']
          exact ⟨_, rfl⟩)
    (fun _ _ _ => ⟨_, rfl⟩)
  unfold Backend.Selection.sel_program transform_partial_program transform_partial_program2
  simp only [hhf, hdefs]
  exact ⟨_, rfl⟩

/-- Under the source checks, once SimplExpr succeeds, the rest of the frontend and
Selection with the prototype oracle succeed. -/
theorem frontend_succeeds (configuration cfg : Config.CompilerConfig)
    {ctx : Cfrontend.SimplExpr.FreshIdentContext} {p : Cfrontend.Csyntax.program}
    {p1 : Cfrontend.Clight.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hst : Cfrontend.FrontendForms.StackFits p)
    (hhd : Cfrontend.FrontendHelpers.HelpersDeclared p)
    (e0 : Cfrontend.SimplExpr.transl_program ctx p = .OK p1) :
    ∃ p2 p3 p4 p5, Cfrontend.SimplLocals.transf_program cfg p1 = .OK p2 ∧
      Cfrontend.Cshmgen.transl_program p2 = .OK p3 ∧
      Cfrontend.Cminorgen.transl_program p3 = .OK p4 ∧
      Backend.Selection.sel_program cfg (selectionFor configuration) p4 = .OK p5 := by
  obtain ⟨p2, e1⟩ := Cfrontend.FrontendFresh.simplLocals_succeeds cfg hfi e0
  obtain ⟨p3, e2⟩ := Cfrontend.FrontendOk.cshmgen_ok hok e0 e1
  obtain ⟨p4, e3⟩ := Cfrontend.FrontendForms.cminorgen_succeeds hst e0 e1 e2
  obtain ⟨p5, e4⟩ := sel_program_succeeds cfg (selectionFor configuration) p4
    (Cfrontend.FrontendHelpers.get_helpers_succeeds hhd e0 e1 e2 e3)
    (Cfrontend.CsyntaxTy.cminor_type_function hok hty hfi e0 e1 e2 e3)
    (SwitchValid.frontend_switches_valid configuration hok hty hfi e0 e1 e2 e3)
  exact ⟨p2, p3, p4, p5, e1, e2, e3, e4⟩

/-- From the source checks alone, the frontend and Selection with the prototype
oracle succeed: SimplExpr by `FrontendComplete.simplExpr_succeeds`, the rest by
`frontend_succeeds`. -/
theorem frontend_succeeds_source (configuration cfg : Config.CompilerConfig)
    (ctx : Cfrontend.SimplExpr.FreshIdentContext) {p : Cfrontend.Csyntax.program}
    (hok : Cfrontend.CsyntaxOk.programOk p = true) (hty : Cfrontend.CsyntaxTy.programTy p = true)
    (hfi : Cfrontend.FrontendFresh.FreshIdents ctx p)
    (hst : Cfrontend.FrontendForms.StackFits p)
    (hhd : Cfrontend.FrontendHelpers.HelpersDeclared p) :
    ∃ p1 p2 p3 p4 p5, Cfrontend.SimplExpr.transl_program ctx p = .OK p1 ∧
      Cfrontend.SimplLocals.transf_program cfg p1 = .OK p2 ∧
      Cfrontend.Cshmgen.transl_program p2 = .OK p3 ∧
      Cfrontend.Cminorgen.transl_program p3 = .OK p4 ∧
      Backend.Selection.sel_program cfg (selectionFor configuration) p4 = .OK p5 := by
  obtain ⟨p1, e0⟩ := Cfrontend.FrontendComplete.simplExpr_succeeds ctx hok
  obtain ⟨p2, p3, p4, p5, e1, e2, e3, e4⟩ :=
    frontend_succeeds configuration cfg hok hty hfi hst hhd e0
  exact ⟨p1, p2, p3, p4, p5, e0, e1, e2, e3, e4⟩

end CompCert4Lean.Prototype.FrontendSuccess
