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

/-! ## `SourceForm` -/

section Src

open CsyntaxOk FrontendForms

variable {ce : Ctypes.composite_env}

mutual
  theorem src_of_rOk : ∀ e : Csyntax.expr, rOk ce e = true → SrcE e
    | .Eval v _, h => by cases v <;> simp_all [rOk, SrcE]
    | .Evar _ _, h | .Efield _ _ _, h | .Ederef _ _, h | .Eloc _ _ _ _, h
    | .Eparen _ _ _, h => by simp [rOk] at h
    | .Esizeof _ _, _ | .Ealignof _ _, _ => by simp [SrcE]
    | .Evalof l _, h | .Eaddrof l _, h | .Epostincr _ l _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]
        first
          | exact src_of_lOk l h.1.1.1.1.1
          | exact src_of_lOk l h.1.1
          | exact src_of_lOk l h.1
    | .Eunop _ r _, h | .Ecast r _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]; exact src_of_rOk r h.1
    | .Ebinop _ a b _, h | .Eseqand a b _, h | .Eseqor a b _, h | .Ecomma a b _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]
        first
          | exact ⟨src_of_rOk a h.1.1, src_of_rOk b h.1.2⟩
    | .Eassign a b _, h | .Eassignop _ a b _ _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]
        first
          | exact ⟨src_of_lOk a h.1.1.1.1.1.1, src_of_rOk b h.1.1.1.1.1.2⟩
          | exact ⟨src_of_lOk a h.1.1.1.1.1.1.1.1, src_of_rOk b h.1.1.1.1.1.1.1.2⟩
    | .Econdition a b c _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]
        exact ⟨src_of_rOk a h.1.1.1.1, src_of_rOk b h.1.1.1.2, src_of_rOk c h.1.1.2⟩
    | .Ecall a al _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]
        exact ⟨src_of_rOk a h.1.1.1, src_of_rlOk al h.1.1.2⟩
    | .Ebuiltin _ _ al _, h => by
        simp only [rOk, Bool.and_eq_true] at h
        simp only [SrcE]; exact src_of_rlOk al h.1

  theorem src_of_lOk : ∀ e : Csyntax.expr, lOk ce e = true → SrcE e
    | .Evar _ _, _ => by simp [SrcE]
    | .Ederef r _, h => by simp only [lOk] at h; simp only [SrcE]; exact src_of_rOk r h
    | .Efield r _ _, h => by
        simp only [lOk, Bool.and_eq_true] at h; simp only [SrcE]; exact src_of_rOk r h.1
    | .Eval .., h | .Evalof .., h | .Eaddrof .., h | .Eunop .., h | .Ebinop .., h
    | .Ecast .., h | .Eseqand .., h | .Eseqor .., h | .Econdition .., h | .Esizeof .., h
    | .Ealignof .., h | .Eassign .., h | .Eassignop .., h | .Epostincr .., h | .Ecomma .., h
    | .Ecall .., h | .Ebuiltin .., h | .Eloc .., h | .Eparen .., h => by simp [lOk] at h

  theorem src_of_rlOk : ∀ l : Csyntax.exprlist, rlOk ce l = true → SrcL l
    | .Enil, _ => by simp [SrcL]
    | .Econs a l, h => by
        simp only [rlOk, Bool.and_eq_true] at h
        simp only [SrcL]; exact ⟨src_of_rOk a h.1, src_of_rlOk l h.2⟩
end

mutual
  theorem src_of_sOk {tyret} : ∀ s : Csyntax.statement, sOk ce tyret s = true → SrcS s
    | .Sskip, _ | .Sbreak, _ | .Scontinue, _ | .Sgoto _, _ | .Sreturn none, _ => by simp [SrcS]
    | .Sdo e, h => by simp only [sOk] at h; simp only [SrcS]; exact src_of_rOk e h
    | .Sreturn (some e), h => by
        simp only [sOk, Bool.and_eq_true] at h; simp only [SrcS]; exact src_of_rOk e h.1
    | .Ssequence s1 s2, h => by
        simp only [sOk, Bool.and_eq_true] at h
        exact ⟨src_of_sOk s1 h.1, src_of_sOk s2 h.2⟩
    | .Sifthenelse e s1 s2, h => by
        simp only [sOk, Bool.and_eq_true] at h
        exact ⟨src_of_rOk e h.1.1, src_of_sOk s1 h.1.2, src_of_sOk s2 h.2⟩
    | .Swhile e s, h | .Sdowhile e s, h => by
        simp only [sOk, Bool.and_eq_true] at h
        exact ⟨src_of_rOk e h.1, src_of_sOk s h.2⟩
    | .Sfor s1 e s2 s3, h => by
        simp only [sOk, Bool.and_eq_true] at h
        exact ⟨src_of_sOk s1 h.1.1.1, src_of_rOk e h.1.1.2, src_of_sOk s2 h.1.2,
          src_of_sOk s3 h.2⟩
    | .Sswitch e ls, h => by
        simp only [sOk, Bool.and_eq_true] at h
        exact ⟨src_of_rOk e h.1.1, src_of_lsOk ls h.2⟩
    | .Slabel _ s, h => by simp only [sOk] at h; exact src_of_sOk s h

  theorem src_of_lsOk {tyret} : ∀ ls : Csyntax.labeled_statements,
      lsOk ce tyret ls = true → SrcLS ls
    | .LSnil, _ => by simp [SrcLS]
    | .LScons _ s ls, h => by
        simp only [lsOk, Bool.and_eq_true] at h
        exact ⟨src_of_sOk s h.1, src_of_lsOk ls h.2⟩
end

end Src

/-- `SourceForm` is part of `CsyntaxOk.programOk`: the checker rejects `Eloc`,
`Eparen` and non-numeric `Eval`. -/
theorem sourceForm_of_programOk {p : Csyntax.program} (h : CsyntaxOk.programOk p = true) :
    FrontendForms.SourceForm p := by
  intro i f hm
  have := List.all_eq_true.mp h _ hm
  simp only [CsyntaxOk.fundefOk, CsyntaxOk.functionOk, Bool.and_eq_true] at this
  exact src_of_sOk _ this.1.1

end CompCert4Lean.Cfrontend.FrontendComplete
