import CompCert4Lean.Cfrontend.FrontendOk
import CompCert4Lean.Cfrontend.FrontendForms

/-!
# Frontend premises discharged from the source checks

The §7 census lists the error branches of SimplExpr, SimplLocals, Cshmgen,
Cminorgen and Selection with the source predicate that rules each out. This
file derives the predicates that follow from the CompCert C checkers
(`CsyntaxOk.programOk`, `CsyntaxTy.programTy`) instead of being separate
hypotheses: `ExtSigs`, `SourceForm`, and SimplExpr's success
(`simplExpr_succeeds`).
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

/-! ## SimplExpr succeeds

SimplExpr's only failure under `SourceForm` is `is_bitfield_access` on the Clight
lvalue an assignment, compound assignment, increment or volatile read
translates (`FrontendForms.simplExpr_error_bitfield`). That lvalue is the
translation of a CompCert C lvalue that `lOk` accepts, so its field lookup
succeeds (`CsyntaxOk.LvInv`). -/

section SimplExprOk

open CsyntaxOk FrontendForms SimplExpr

variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
    (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
    (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
  {ce : Ctypes.composite_env}

omit c64 c32 in
theorem bfa_noerr {a : Clight.expr} {bf} (hl : ClightOk.lvBf ce a = some bf) {g m} :
    is_bitfield_access ce a g ≠ .Err m := by
  intro h
  unfold is_bitfield_access at h
  cases a with
  | Efield r f t =>
      simp only [ClightOk.lvBf, ClightOk.fieldBf] at hl
      simp only at h
      cases ht : Clight.typeof r <;> (try simp only [ht] at h) <;> (try simp only [ht] at hl) <;>
        try (simp at hl; done)
      all_goals
        unfold is_bitfield_access_aux at h
        split at hl
        · cases hl
        · rename_i co hco
          simp only [hco] at h
          split at hl
          · rename_i ofs b hfo
            simp only [hfo] at h
            cases h
          · cases hl
      all_goals (simp only [ht] at h; cases h)
  | _ => cases h

omit c64 c32 in
theorem transl_valof_noerr {ty : Ctypes.type} {a : Clight.expr} {bf}
    (hl : ClightOk.lvBf ce a = some bf) {g m} : transl_valof ce ty a g ≠ .Err m := by
  intro H
  unfold transl_valof at H
  split at H
  · rcases bind_err H with H | ⟨t, g1, _, _, H⟩
    · exact gensym_not_err H
    · rcases bind_err H with H | ⟨bf, g2, _, _, H⟩
      · exact bfa_noerr hl H
      · cases H
  · cases H

/-- The Clight lvalue SimplExpr produces for an `lOk` lvalue has a known field. -/
theorem lv_bf {l : Csyntax.expr} {g g' sl a hb} (hl : lOk ce l = true)
    (h : transl_expr ce .For_val l g = .Res (sl, a) g' hb) :
    ClightOk.lvBf ce a = some (csBf ce l) :=
  csBf_of_lv (((expr_ok l .For_val h (.inr ⟨hl, rfl⟩)).2 rfl).2 hl)

/-- Precondition: an rvalue, or an lvalue translated for its value. -/
abbrev Pre (ce : Ctypes.composite_env) (e : Csyntax.expr) (dst : destination) : Prop :=
  rOk ce e = true ∨ (lOk ce e = true ∧ dst = .For_val)

set_option hygiene false in
local macro "getr" : tactic => `(tactic|
  (have hr := hP.resolve_right (by simp [lOk])
   simp only [rOk, Bool.and_eq_true] at hr))

set_option hygiene false in
/-- Splits a failing `bind` whose first step cannot fail. -/
local macro "nofail'" H:ident : tactic => `(tactic|
  (rcases bind_err $H:ident with $H:ident | ⟨_, _, _, _, $H:ident⟩
   · first | exact gensym_not_err $H:ident | exact temp_for_sd_not_err $H:ident))

mutual
theorem transl_expr_noerr :
    ∀ (e : Csyntax.expr) (dst : destination) {g : generator} {m}, Pre ce e dst →
      transl_expr ce dst e g ≠ .Err m
  | .Eloc .., _, _, _, hP, _ | .Eparen .., _, _, _, hP, _ => by
      rcases hP with h | ⟨h, _⟩ <;> simp [rOk, lOk] at h
  | .Evar _ _, _, _, _, _, H => by cases H
  | .Esizeof _ _, _, _, _, _, H => by cases H
  | .Ealignof _ _, _, _, _, _, H => by cases H
  | .Eval v _, _, _, _, hP, H => by
      rcases hP with h | ⟨h, _⟩
      · cases v <;> simp [rOk] at h <;> cases H
      · simp [lOk] at h
  | .Ederef r _, dst, _, _, hP, H => by
      have hl := hP.resolve_left (by simp [rOk])
      simp only [lOk] at hl
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r _ (.inl hl.1) H
      · cases H
  | .Efield r _ _, dst, _, _, hP, H => by
      have hl := hP.resolve_left (by simp [rOk])
      simp only [lOk, Bool.and_eq_true] at hl
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r _ (.inl hl.1.1) H
      · cases H
  | .Eaddrof l _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr l _ (.inr ⟨hr.1, rfl⟩) H
      · cases H
  | .Eunop _ r _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r _ (.inl hr.1) H
      · cases H
  | .Evalof l _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨⟨sl1, a1⟩, _, _, hx, H⟩
      · exact transl_expr_noerr l _ (.inr ⟨hr.1.1, rfl⟩) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_valof_noerr (lv_bf hr.1.1 hx) H
        · cases H
  | .Ebinop _ r1 r2 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r1 _ (.inl hr.1.1) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_noerr r2 _ (.inl hr.1.2) H
        · cases H
  | .Ecast r _, dst, _, _, hP, H => by
      getr
      cases dst with
      | For_effects => exact transl_expr_noerr r _ (.inl hr.1) H
      | _ =>
          simp only [transl_expr] at H
          rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_expr_noerr r _ (.inl hr.1) H
          · cases H
  | .Ecomma r1 r2 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r1 _ (.inl hr.1.1) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_noerr r2 _ (.inl hr.1.2) H
        · cases H
  | .Eseqand r1 r2 _, dst, _, _, hP, H
  | .Eseqor r1 r2 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r1 _ (.inl hr.1.1) H
      · cases dst with
        | For_effects =>
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_noerr r2 _ (.inl hr.1.2) H
            · cases H
        | _ =>
            nofail' H
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_noerr r2 _ (.inl hr.1.2) H
            · cases H
  | .Econdition r1 r2 r3 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r1 _ (.inl hr.1.1.1.1) H
      · cases dst with
        | For_effects =>
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_noerr r2 _ (.inl hr.1.1.1.2) H
            · rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_expr_noerr r3 _ (.inl hr.1.1.2) H
              · cases H
        | _ =>
            nofail' H
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_noerr r2 _ (.inl hr.1.1.1.2) H
            · rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_expr_noerr r3 _ (.inl hr.1.1.2) H
              · cases H
  | .Eassign l1 r2 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨⟨sl1, a1⟩, _, _, hx, H⟩
      · exact transl_expr_noerr l1 _ (.inr ⟨hr.1.1.1.1.1.1, rfl⟩) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_noerr r2 _ (.inl hr.1.1.1.1.1.2) H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact bfa_noerr (lv_bf hr.1.1.1.1.1.1 hx) H
          · cases dst with
            | For_effects => cases H
            | _ => nofail' H; cases H
  | .Eassignop _ l1 r2 _ _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨⟨sl1, a1⟩, _, _, hx, H⟩
      · exact transl_expr_noerr l1 _ (.inr ⟨hr.1.1.1.1.1.1.1.1, rfl⟩) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_noerr r2 _ (.inl hr.1.1.1.1.1.1.1.2) H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_valof_noerr (lv_bf hr.1.1.1.1.1.1.1.1 hx) H
          · rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact bfa_noerr (lv_bf hr.1.1.1.1.1.1.1.1 hx) H
            · cases dst with
              | For_effects => cases H
              | _ => nofail' H; cases H
  | .Epostincr _ l1 _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨⟨sl1, a1⟩, _, _, hx, H⟩
      · exact transl_expr_noerr l1 _ (.inr ⟨hr.1.1.1.1.1, rfl⟩) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact bfa_noerr (lv_bf hr.1.1.1.1.1 hx) H
        · cases dst with
          | For_effects =>
              rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_valof_noerr (lv_bf hr.1.1.1.1.1 hx) H
              · cases H
          | _ => nofail' H; cases H
  | .Ecall r1 rl _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r1 _ (.inl hr.1.1.1) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_exprlist_noerr rl hr.1.1.2 H
        · cases dst with
          | For_effects => cases H
          | _ => nofail' H; cases H
  | .Ebuiltin _ _ rl _, dst, _, _, hP, H => by
      getr
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_exprlist_noerr rl hr.1 H
      · cases dst with
        | For_effects => cases H
        | _ => nofail' H; cases H

theorem transl_exprlist_noerr :
    ∀ (el : Csyntax.exprlist) {g : generator} {m}, rlOk ce el = true →
      transl_exprlist ce el g ≠ .Err m
  | .Enil, _, _, _, H => by cases H
  | .Econs r rl, _, _, hs, H => by
      simp only [rlOk, Bool.and_eq_true] at hs
      simp only [transl_exprlist] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_noerr r _ (.inl hs.1) H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_exprlist_noerr rl hs.2 H
        · cases H
end

theorem transl_expression_noerr {e : Csyntax.expr} {g m} (hr : rOk ce e = true) :
    transl_expression ce e g ≠ .Err m := by
  intro H
  unfold transl_expression at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_noerr e _ (.inl hr) H
  · cases H

theorem transl_expr_stmt_noerr {e : Csyntax.expr} {g m} (hr : rOk ce e = true) :
    transl_expr_stmt ce e g ≠ .Err m := by
  intro H
  unfold transl_expr_stmt at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_noerr e _ (.inl hr) H
  · cases H

theorem transl_if_noerr {e : Csyntax.expr} {s1 s2 : Clight.statement} {g m}
    (hr : rOk ce e = true) : transl_if ce e s1 s2 g ≠ .Err m := by
  intro H
  unfold transl_if at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_noerr e _ (.inl hr) H
  · cases H

mutual
theorem transl_stmt_noerr {tyret} :
    ∀ (s : Csyntax.statement) {g m}, sOk ce tyret s = true → transl_stmt ce s g ≠ .Err m
  | .Sskip, _, _, _, H | .Sbreak, _, _, _, H | .Scontinue, _, _, _, H | .Sgoto _, _, _, _, H
  | .Sreturn none, _, _, _, H => by cases H
  | .Sdo e, _, _, hs, H => transl_expr_stmt_noerr (by simpa [sOk] using hs) H
  | .Sreturn (some e), _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expression_noerr hs.1 H
      · cases H
  | .Ssequence s1 s2, _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_noerr s1 hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_noerr s2 hs.2 H
        · cases H
  | .Sifthenelse e s1 s2, _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_noerr s1 hs.1.2 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_noerr s2 hs.2 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_expression_noerr hs.1.1 H
          · split at H <;> cases H
  | .Swhile e s1, _, _, hs, H | .Sdowhile e s1, _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_if_noerr hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_noerr s1 hs.2 H
        · cases H
  | .Sfor s1 e s2 s3, _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_noerr s1 hs.1.1.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_if_noerr hs.1.1.2 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_stmt_noerr s2 hs.1.2 H
          · rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_stmt_noerr s3 hs.2 H
            · split at H <;> cases H
  | .Sswitch e ls, _, _, hs, H => by
      simp only [sOk, Bool.and_eq_true] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expression_noerr hs.1.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_lblstmt_noerr ls hs.2 H
        · cases H
  | .Slabel _ s1, _, _, hs, H => by
      simp only [sOk] at hs
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_noerr s1 hs H
      · cases H

theorem transl_lblstmt_noerr {tyret} :
    ∀ (ls : Csyntax.labeled_statements) {g m}, lsOk ce tyret ls = true →
      transl_lblstmt ce ls g ≠ .Err m
  | .LSnil, _, _, _, H => by cases H
  | .LScons _ s rest, _, _, hs, H => by
      simp only [lsOk, Bool.and_eq_true] at hs
      simp only [transl_lblstmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_noerr s hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_lblstmt_noerr rest hs.2 H
        · cases H
end

end SimplExprOk

/-- SimplExpr succeeds on every program that passes the CompCert C checker:
its source-form and bitfield failures are both ruled out by `programOk`. -/
theorem simplExpr_succeeds
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24)
      (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
    (ctx : SimplExpr.FreshIdentContext) {p : Csyntax.program}
    (h : CsyntaxOk.programOk p = true) : ∃ p1, SimplExpr.transl_program ctx p = .OK p1 := by
  cases e : SimplExpr.transl_program ctx p with
  | OK p1 => exact ⟨p1, rfl⟩
  | Error m =>
      obtain ⟨i, f, m', hm, hf, -⟩ :=
        FrontendForms.simplExpr_error_bitfield (sourceForm_of_programOk h) e
      have hok := List.all_eq_true.mp h _ hm
      simp only [CsyntaxOk.fundefOk, CsyntaxOk.functionOk, Bool.and_eq_true] at hok
      unfold SimplExpr.transl_function at hf
      split at hf
      · rename_i msg hs
        exact absurd hs (transl_stmt_noerr _ hok.1.1)
      · cases hf

end CompCert4Lean.Cfrontend.FrontendComplete
