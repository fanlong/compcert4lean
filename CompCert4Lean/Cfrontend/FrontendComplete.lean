import CompCert4Lean.Cfrontend.FrontendOk
import CompCert4Lean.Cfrontend.FrontendForms

/-!
# Frontend premises discharged from the source checks

The §7 census lists the error branches of SimplExpr, SimplLocals, Cshmgen,
Cminorgen and Selection with the source predicate that rules each out. This
file derives the predicates that follow from the CompCert C checkers
(`CsyntaxOk.programOk`, `CsyntaxTy.programTy`) instead of being separate
hypotheses.
-/

namespace CompCert4Lean.Cfrontend.FrontendComplete

open CompCert4Lean.Common.AST

/-- `ExtSigs` is part of `CsyntaxOk.programOk`: its check of an external
definition is exactly the signature comparison. -/
theorem extSigs_of_programOk {p : Csyntax.program} (h : CsyntaxOk.programOk p = true) :
    FrontendForms.ExtSigs p := by
  intro i ef args res cc hm
  have := List.all_eq_true.mp h _ hm
  simp only [CsyntaxOk.fundefOk] at this
  split at this
  · assumption
  · cases this

end CompCert4Lean.Cfrontend.FrontendComplete
