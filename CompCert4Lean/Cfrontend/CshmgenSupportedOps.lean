import CompCert4Lean.Cfrontend.Cshmgen
import CompCert4Lean.Cfrontend.CminorgenSupportedOps

/-!
# Cshmgen emits no `Many32`/`Many64` chunk

Cshmgen's loads and stores use `access_mode` chunks and `chunk_for_carrier`
(bitfields), neither of which is ever `Many32`/`Many64`
(`CminorgenSupportedOps.access_mode_chunkOK`, `chunk_for_carrier_chunkOK`).
Every other expression builder only combines its operands with constants,
unary and binary operators. So every Csharpminor program Cshmgen produces
satisfies `CsharpminorProgramOK`, with no hypothesis on the Clight input.
-/

namespace CompCert4Lean.Cfrontend.CshmgenSupportedOps

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Cshmgen
open CompCert4Lean.Cfrontend.CminorgenSupportedOps

abbrev CExpr := CompCert4Lean.Cfrontend.Csharpminor.expr
abbrev CStmt := CompCert4Lean.Cfrontend.Csharpminor.stmt

/-- Every expression a translation result can be is free of unsupported loads. -/
def ROK (r : res CExpr) : Prop := ∀ e, r = .OK e → csExprOK e = true

def SOK (r : res CStmt) : Prop := ∀ s, r = .OK s → csStmtOK s = true

attribute [local simp] csExprOK

/-! ## Pure builders -/

@[local simp] theorem ok_intconst (n) : csExprOK (make_intconst n) = true := rfl
@[local simp] theorem ok_longconst (n) : csExprOK (make_longconst n) = true := rfl
@[local simp] theorem ok_floatconst (n) : csExprOK (make_floatconst n) = true := rfl
@[local simp] theorem ok_singleconst (n) : csExprOK (make_singleconst n) = true := rfl
@[local simp] theorem ok_ptrofsconst (n) : csExprOK (make_ptrofsconst n) = true := by
  unfold make_ptrofsconst; split <;> rfl
@[local simp] theorem ok_singleoffloat (e) : csExprOK (make_singleoffloat e) = csExprOK e := rfl
@[local simp] theorem ok_floatofsingle (e) : csExprOK (make_floatofsingle e) = csExprOK e := rfl
@[local simp] theorem ok_floatofint (e sg) : csExprOK (make_floatofint e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_singleofint (e sg) : csExprOK (make_singleofint e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_intoffloat (e sg) : csExprOK (make_intoffloat e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_intofsingle (e sg) : csExprOK (make_intofsingle e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_longofint (e sg) : csExprOK (make_longofint e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_floatoflong (e sg) : csExprOK (make_floatoflong e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_singleoflong (e sg) : csExprOK (make_singleoflong e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_longoffloat (e sg) : csExprOK (make_longoffloat e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_longofsingle (e sg) : csExprOK (make_longofsingle e sg) = csExprOK e := by
  cases sg <;> rfl
@[local simp] theorem ok_cmpu_ne_zero (e) : csExprOK (make_cmpu_ne_zero e) = csExprOK e := by
  unfold make_cmpu_ne_zero; split <;> simp
@[local simp] theorem ok_cast_int (e sz si) : csExprOK (make_cast_int e sz si) = csExprOK e := by
  unfold make_cast_int; split <;> simp
@[local simp] theorem ok_boolean (e ty) : csExprOK (make_boolean e ty) = csExprOK e := by
  unfold make_boolean; split <;> simp
@[local simp] theorem ok_cmp_ptr (c e1 e2) :
    csExprOK (make_cmp_ptr c e1 e2) = (csExprOK e1 && csExprOK e2) := rfl
@[local simp] theorem ok_normalization (t a) : csExprOK (make_normalization t a) = csExprOK a := by
  unfold make_normalization; split <;> simp

set_option hygiene false in
/-- Close a builder goal: split every match of the hypothesis `h`, then
compute `csExprOK` of the result. -/
macro "rok" : tactic => `(tactic| (
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp_all)
    | skip))

theorem cast_ok (t1 t2 e) (he : csExprOK e = true) : ROK (make_cast t1 t2 e) := by
  intro r h; unfold make_cast at h; rok

theorem notbool_ok (e ty) (he : csExprOK e = true) : ROK (make_notbool e ty) := by
  intro r h; unfold make_notbool at h; rok

theorem neg_ok (e ty) (he : csExprOK e = true) : ROK (make_neg e ty) := by
  intro r h; unfold make_neg at h; rok

theorem absfloat_ok (e ty) (he : csExprOK e = true) : ROK (make_absfloat e ty) := by
  intro r h; unfold make_absfloat at h; rok

theorem notint_ok (e ty) (he : csExprOK e = true) : ROK (make_notint e ty) := by
  intro r h; unfold make_notint at h; rok

theorem binarith_ok (a b c d f g e1 ty1 e2 ty2) (h1 : csExprOK e1 = true)
    (h2 : csExprOK e2 = true) : ROK (make_binarith a b c d f g e1 ty1 e2 ty2) := by
  intro r h; unfold make_binarith at h; dsimp only at h
  have c1 := cast_ok ty1 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e1 h1
  have c2 := cast_ok ty2 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e2 h2
  split at h
  · cases h
  rename_i e1' he1
  split at h
  · cases h
  rename_i e2' he2
  have k1 := c1 e1' he1
  have k2 := c2 e2' he2
  rok

theorem binarith_int_ok (a b c d e1 ty1 e2 ty2) (h1 : csExprOK e1 = true)
    (h2 : csExprOK e2 = true) : ROK (make_binarith_int a b c d e1 ty1 e2 ty2) := by
  intro r h; unfold make_binarith_int at h; dsimp only at h
  have c1 := cast_ok ty1 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e1 h1
  have c2 := cast_ok ty2 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e2 h2
  split at h
  · cases h
  rename_i e1' he1
  split at h
  · cases h
  rename_i e2' he2
  have k1 := c1 e1' he1
  have k2 := c2 e2' he2
  rok

theorem add_ptr_int_ok (ce ty si e1 e2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_add_ptr_int ce ty si e1 e2) := by
  intro r h; unfold make_add_ptr_int at h; rok

theorem add_ptr_long_ok (ce ty e1 e2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_add_ptr_long ce ty e1 e2) := by
  intro r h; unfold make_add_ptr_long at h; rok

theorem add_ok (ce e1 ty1 e2 ty2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_add ce e1 ty1 e2 ty2) := by
  intro r h; unfold make_add at h
  split at h
  · exact add_ptr_int_ok _ _ _ _ _ h1 h2 r h
  · exact add_ptr_long_ok _ _ _ _ h1 h2 r h
  · exact add_ptr_int_ok _ _ _ _ _ h2 h1 r h
  · exact add_ptr_long_ok _ _ _ _ h2 h1 r h
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h

theorem sub_ok (ce e1 ty1 e2 ty2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_sub ce e1 ty1 e2 ty2) := by
  intro r h; unfold make_sub at h
  split at h
  rotate_left 3
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
  all_goals rok

theorem shl_ok (e1 ty1 e2 ty2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_shl e1 ty1 e2 ty2) := by
  intro r h; unfold make_shl at h; rok

theorem shr_ok (e1 ty1 e2 ty2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_shr e1 ty1 e2 ty2) := by
  intro r h; unfold make_shr at h; rok

theorem cmp_ok (c e1 ty1 e2 ty2) (h1 : csExprOK e1 = true) (h2 : csExprOK e2 = true) :
    ROK (make_cmp c e1 ty1 e2 ty2) := by
  intro r h; unfold make_cmp at h
  split at h
  rotate_left 5
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
  all_goals rok

theorem unop_ok (op a ta) (h1 : csExprOK a = true) : ROK (transl_unop op a ta) := by
  intro r h; unfold transl_unop at h
  split at h
  · exact notbool_ok _ _ h1 r h
  · exact notint_ok _ _ h1 r h
  · exact neg_ok _ _ h1 r h
  · exact absfloat_ok _ _ h1 r h

theorem binop_ok (ce op a ta b tb) (h1 : csExprOK a = true) (h2 : csExprOK b = true) :
    ROK (transl_binop ce op a ta b tb) := by
  intro r h; unfold transl_binop at h
  split at h
  · exact add_ok _ _ _ _ _ h1 h2 r h
  · exact sub_ok _ _ _ _ _ h1 h2 r h
  all_goals first
    | exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
    | exact binarith_int_ok _ _ _ _ _ _ _ _ h1 h2 r h
    | exact shl_ok _ _ _ _ h1 h2 r h
    | exact shr_ok _ _ _ _ h1 h2 r h
    | exact cmp_ok _ _ _ _ _ h1 h2 r h

theorem extract_bitfield_ok (sz sg pos width addr) (h1 : csExprOK addr = true) :
    ROK (make_extract_bitfield sz sg pos width addr) := by
  intro r h; unfold make_extract_bitfield at h
  split at h
  · cases h
    simp [chunk_for_carrier_chunkOK, h1]
  · cases h

theorem load_ok (addr ty bf) (h1 : csExprOK addr = true) : ROK (make_load addr ty bf) := by
  intro r h; unfold make_load at h
  split at h
  · split at h
    · rename_i chunk hc; cases h; simp [access_mode_chunkOK ty chunk hc, h1]
    · cases h; exact h1
    · cases h; exact h1
    · cases h
  · exact extract_bitfield_ok _ _ _ _ _ h1 r h

theorem field_access_ok (ce ty f a) (h1 : csExprOK a = true) :
    ∀ p, make_field_access ce ty f a = .OK p → csExprOK p.1 = true := by
  intro p h; unfold make_field_access at h; dsimp only at h
  split at h
  · cases h
  · cases h
    split <;> simp [h1]

theorem store_bitfield_ok (sz sg pos width addr v) (h1 : csExprOK addr = true)
    (h2 : csExprOK v = true) : SOK (make_store_bitfield sz sg pos width addr v) := by
  intro r h; unfold make_store_bitfield at h
  split at h
  · cases h
    simp [csStmtOK, chunk_for_carrier_chunkOK, h1, h2]
  · cases h

theorem memcpy_ok (ce d s ty) (h1 : csExprOK d = true) (h2 : csExprOK s = true) :
    SOK (make_memcpy ce d s ty) := by
  intro r h; unfold make_memcpy at h
  split at h
  · cases h
  · cases h; simp [csStmtOK, h1, h2]

theorem store_ok (ce addr ty bf rhs) (h1 : csExprOK addr = true) (h2 : csExprOK rhs = true) :
    SOK (make_store ce addr ty bf rhs) := by
  intro r h; unfold make_store at h
  split at h
  · split at h
    · rename_i chunk hc; cases h; simp [csStmtOK, access_mode_chunkOK ty chunk hc, h1, h2]
    · exact memcpy_ok _ _ _ _ h1 h2 r h
    · cases h
  · exact store_bitfield_ok _ _ _ _ _ _ h1 h2 r h

theorem funcall_ok (x tres sg fn args) (h1 : csExprOK fn = true) (h2 : args.all csExprOK = true) :
    csStmtOK (make_funcall x tres sg fn args) = true := by
  unfold make_funcall
  split <;> simp [csStmtOK, h1, h2]

/-! ## Expressions -/

abbrev LExpr := CompCert4Lean.Cfrontend.Clight.expr

mutual
theorem transl_expr_ok (ce) : ∀ (a : LExpr) e, transl_expr ce a = .OK e → csExprOK e = true
  | .Econst_int .., e, h | .Econst_float .., e, h | .Econst_single .., e, h
  | .Econst_long .., e, h | .Etempvar .., e, h => by
      simp only [transl_expr] at h; cases h; rfl
  | .Evar id ty, e, h => by
      simp only [transl_expr] at h; exact load_ok _ _ _ rfl e h
  | .Ederef b ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact load_ok _ _ _ (transl_expr_ok ce b tb htb) e h
  | .Eaddrof b ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb; cases h
        exact transl_lvalue_ok ce b _ htb
      · cases h
  | .Eunop op b ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact unop_ok _ _ _ (transl_expr_ok ce b tb htb) e h
  | .Ebinop op b c ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        split at h
        · cases h
        · rename_i tc htc
          exact binop_ok _ _ _ _ _ _ (transl_expr_ok ce b tb htb) (transl_expr_ok ce c tc htc) e h
  | .Ecast b ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact cast_ok _ _ _ (transl_expr_ok ce b tb htb) e h
  | .Efield b i ty, e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        split at h
        · cases h
        · rename_i addr bf hf
          exact load_ok _ _ _ (field_access_ok _ _ _ _ (transl_expr_ok ce b tb htb) _ hf) e h
  | .Esizeof .., e, h | .Ealignof .., e, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · cases h; simp

theorem transl_lvalue_ok (ce) : ∀ (a : LExpr) p, transl_lvalue ce a = .OK p → csExprOK p.1 = true
  | .Evar id ty, p, h => by simp only [transl_lvalue] at h; cases h; rfl
  | .Ederef b ty, p, h => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · rename_i tb htb; cases h
        exact transl_expr_ok ce b tb htb
  | .Efield b i ty, p, h => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · rename_i tb htb
        exact field_access_ok _ _ _ _ (transl_expr_ok ce b tb htb) p h
  | .Econst_int .., p, h | .Econst_float .., p, h | .Econst_single .., p, h
  | .Econst_long .., p, h | .Etempvar .., p, h | .Eaddrof .., p, h | .Eunop .., p, h
  | .Ebinop .., p, h | .Ecast .., p, h | .Esizeof .., p, h | .Ealignof .., p, h => by
      simp only [transl_lvalue] at h; cases h
end

theorem transl_arglist_ok (ce) : ∀ (al : List LExpr) tys tl, transl_arglist ce al tys = .OK tl →
    tl.all csExprOK = true
  | [], [], tl, h => by simp only [transl_arglist] at h; cases h; rfl
  | [], _ :: _, tl, h => by simp only [transl_arglist] at h; cases h
  | a :: al, ty :: tys, tl, h => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      rename_i ta hta
      split at h
      · cases h
      rename_i ta' hta'
      split at h
      · cases h
      rename_i tl' htl'
      cases h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨cast_ok _ _ _ (transl_expr_ok ce a ta hta) ta' hta', transl_arglist_ok ce al tys tl' htl'⟩
  | a :: al, [], tl, h => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      rename_i ta hta
      split at h
      · cases h
      rename_i ta' hta'
      split at h
      · cases h
      rename_i tl' htl'
      cases h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨cast_ok _ _ _ (transl_expr_ok ce a ta hta) ta' hta', transl_arglist_ok ce al [] tl' htl'⟩

/-! ## Statements -/

abbrev LStmt := CompCert4Lean.Cfrontend.Clight.statement
abbrev LLbl := CompCert4Lean.Cfrontend.Clight.labeled_statements

set_option hygiene false in
/-- Peel one `match … with | .Error => … | .OK x => …` off `h`, naming the
result `x` and its equation `hx`. -/
macro "peel " x:ident hx:ident : tactic => `(tactic| (
  split at h
  · cases h
  rename_i $x:ident $hx:ident))

mutual
theorem transl_statement_ok (ce tyret) : ∀ (nbrk ncnt : Nat) (s : LStmt) ts,
    transl_statement ce tyret nbrk ncnt s = .OK ts → csStmtOK ts = true
  | _, _, .Sskip, ts, h | _, _, .Sbreak, ts, h | _, _, .Scontinue, ts, h
  | _, _, .Sgoto _, ts, h | _, _, .Sreturn none, ts, h => by
      simp only [transl_statement] at h; cases h; rfl
  | _, _, .Sassign b c, ts, h => by
      simp only [transl_statement] at h
      peel tb htb
      peel tc htc
      peel tc' htc'
      exact store_ok _ _ _ _ _ (transl_lvalue_ok ce b _ htb)
        (cast_ok _ _ _ (transl_expr_ok ce c tc htc) tc' htc') ts h
  | _, _, .Sset x b, ts, h => by
      simp only [transl_statement] at h
      peel tb htb
      cases h; exact transl_expr_ok ce b tb htb
  | _, _, .Scall x b cl, ts, h => by
      simp only [transl_statement] at h
      split at h
      all_goals first
        | (cases h; done)
        | skip
      all_goals
        peel tb htb
        peel tcl htcl
        cases h
        exact funcall_ok _ _ _ _ _ (transl_expr_ok ce b tb htb) (transl_arglist_ok ce _ _ tcl htcl)
  | _, _, .Sbuiltin x ef tyargs bl, ts, h => by
      simp only [transl_statement] at h
      peel tbl htbl
      cases h; exact transl_arglist_ok ce bl tyargs tbl htbl
  | nbrk, ncnt, .Ssequence s1 s2, ts, h => by
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      simp [csStmtOK, transl_statement_ok ce tyret nbrk ncnt s1 t1 h1,
        transl_statement_ok ce tyret nbrk ncnt s2 t2 h2]
  | nbrk, ncnt, .Sifthenelse e s1 s2, ts, h => by
      simp only [transl_statement] at h
      peel te hte
      peel t1 h1
      peel t2 h2
      cases h
      simp [csStmtOK, transl_expr_ok ce e te hte, transl_statement_ok ce tyret nbrk ncnt s1 t1 h1,
        transl_statement_ok ce tyret nbrk ncnt s2 t2 h2]
  | nbrk, ncnt, .Sloop s1 s2, ts, h => by
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      simp [csStmtOK, transl_statement_ok ce tyret 1 0 s1 t1 h1,
        transl_statement_ok ce tyret 0 (ncnt + 1) s2 t2 h2]
  | _, _, .Sreturn (some e), ts, h => by
      simp only [transl_statement] at h
      peel te hte
      peel te' hte'
      cases h
      simp [csStmtOK, cast_ok _ _ _ (transl_expr_ok ce e te hte) te' hte']
  | nbrk, ncnt, .Sswitch a sl, ts, h => by
      simp only [transl_statement] at h
      peel ta hta
      peel tsl htsl
      have k1 := transl_expr_ok ce a ta hta
      have k2 := transl_lbl_stmt_ok ce tyret 0 (ncnt + 1) sl tsl htsl
      split at h
      · cases h; simp [csStmtOK, k1, k2]
      · cases h; simp [csStmtOK, k1, k2]
      · cases h
  | nbrk, ncnt, .Slabel lbl s, ts, h => by
      simp only [transl_statement] at h
      peel t ht
      cases h
      simp [csStmtOK, transl_statement_ok ce tyret nbrk ncnt s t ht]

theorem transl_lbl_stmt_ok (ce tyret) : ∀ (nbrk ncnt : Nat) (sl : LLbl) tsl,
    transl_lbl_stmt ce tyret nbrk ncnt sl = .OK tsl → csLblOK tsl = true
  | _, _, .LSnil, tsl, h => by simp only [transl_lbl_stmt] at h; cases h; rfl
  | nbrk, ncnt, .LScons n s sl, tsl, h => by
      simp only [transl_lbl_stmt] at h
      peel t ht
      peel t2 ht2
      cases h
      simp [csLblOK, transl_statement_ok ce tyret nbrk ncnt s t ht,
        transl_lbl_stmt_ok ce tyret nbrk ncnt sl t2 ht2]
end

/-! ## Functions and programs -/

theorem transl_function_ok (ce f tf) (h : transl_function ce f = .OK tf) :
    csStmtOK tf.fn_body = true := by
  unfold transl_function at h
  peel tb htb
  peel tv htv
  cases h
  exact transl_statement_ok ce _ 1 0 _ tb htb

/-- Every Csharpminor program Cshmgen produces is free of `Many32`/`Many64`
loads and stores. -/
theorem transl_program_ok (p tp) (h : transl_program p = .OK tp) : CsharpminorProgramOK tp := by
  intro i f hm
  unfold transl_program transform_partial_program2 at h
  split at h
  · cases h
  rename_i defs hd
  cases h
  obtain ⟨fd, _, hfd⟩ :=
    CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  unfold transl_fundef at hfd
  split at hfd
  · split at hfd
    · cases hfd
    · cases hfd; exact transl_function_ok _ _ _ ‹_›
  · split at hfd
    · cases hfd
    · cases hfd

end CompCert4Lean.Cfrontend.CshmgenSupportedOps