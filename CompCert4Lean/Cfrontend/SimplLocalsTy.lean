import CompCert4Lean.Cfrontend.ClightTy
import CompCert4Lean.Cfrontend.SimplLocalsOk

/-!
# SimplLocals establishes the Clight typing check

SimplLocals turns non-addressed scalar variables into temporaries, so the
Clight typing check `ClightTy.functionTy` on its output asks that variables
be used at their declared types. `functionPre` is the check on its input:
`ClightTy`'s typing conditions under the temporary environment of the
input, plus
* every variable `x : ty` declared in the function is used at a type with
  the Cminor type of its first declaration;
* every temporary used is declared.

`transf_program_ty` proves that SimplLocals output passes `programTy` when
its input passes `functionPre` and the temporaries of each function are
disjoint from its local variables.
-/

namespace CompCert4Lean.Cfrontend.SimplLocalsTy

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.ClightOk
open CompCert4Lean.Cfrontend.ClightTy
open CompCert4Lean.Cfrontend.SimplLocals

/-! ## The variable check -/

section Vars

variable (vty : ident → type → Bool) (tty : ident → Bool)

def exprVars : expr → Bool
  | .Evar x ty => vty x ty
  | .Etempvar x _ => tty x
  | .Ederef b _ | .Eaddrof b _ | .Eunop _ b _ | .Ecast b _ | .Efield b _ _ => exprVars b
  | .Ebinop _ b c _ => exprVars b && exprVars c
  | _ => true

mutual
  def stmtVars : statement → Bool
    | .Sassign b c => exprVars vty tty b && exprVars vty tty c
    | .Sset _ b => exprVars vty tty b
    | .Scall _ b cl => exprVars vty tty b && cl.all (exprVars vty tty)
    | .Sbuiltin _ _ _ bl => bl.all (exprVars vty tty)
    | .Ssequence s1 s2 | .Sloop s1 s2 => stmtVars s1 && stmtVars s2
    | .Sifthenelse e s1 s2 => exprVars vty tty e && stmtVars s1 && stmtVars s2
    | .Sreturn (some e) => exprVars vty tty e
    | .Sswitch a sl => exprVars vty tty a && lblVars sl
    | .Slabel _ s => stmtVars s
    | _ => true

  def lblVars : labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s sl => stmtVars s && lblVars sl
end

end Vars

def names (l : List (ident × type)) : List ident := l.map Prod.fst

/-- A declared variable is used at the Cminor type of its first declaration. -/
def localTy (f : function) (x : ident) (ty : type) : Bool :=
  !(decide (x ∈ names (f.fn_params ++ f.fn_vars))) ||
    tEq (lookupTy (f.fn_params ++ f.fn_vars) x) (T ty)

def tempOk (f : function) (x : ident) : Bool := decide (x ∈ names (f.fn_params ++ f.fn_temps))

/-- The check on SimplLocals input. -/
def functionPre (ce : composite_env) (f : function) : Bool :=
  stmtTy ce (tenv f) f.fn_return f.fn_body && stmtVars (localTy f) (tempOk f) f.fn_body &&
    f.fn_params.all (fun p => tEq (tenv f p.1) (T p.2) && castTy p.2 p.2)

/-- The temporaries of `f` are disjoint from its local variables. -/
def TempsFresh (f : function) : Prop := ∀ x ∈ names f.fn_temps, x ∉ names f.fn_vars

/-! ## Environments -/

theorem lookupTy_append_mem {x : ident} :
    ∀ (l1 l2 : List (ident × type)), x ∈ names l1 → lookupTy (l1 ++ l2) x = lookupTy l1 x
  | [], _, h => by simp [names] at h
  | (y, t) :: l1, l2, h => by
      simp only [List.cons_append, lookupTy]
      split
      · rfl
      · rename_i hne
        simp only [names, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hne
        · exact lookupTy_append_mem l1 l2 h

theorem lookupTy_append_not_mem {x : ident} :
    ∀ (l1 l2 : List (ident × type)), x ∉ names l1 → lookupTy (l1 ++ l2) x = lookupTy l2 x
  | [], _, _ => rfl
  | (y, t) :: l1, l2, h => by
      simp only [names, List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, lookupTy]
      split
      · rename_i hyx; exact absurd hyx.symm h.1
      exact lookupTy_append_not_mem l1 l2 h.2

theorem lookupTy_filter {x : ident} (p : ident × type → Bool) (hp : ∀ t, p (x, t) = true) :
    ∀ (l r : List (ident × type)),
      lookupTy (l.filter p ++ r) x = lookupTy (l ++ r) x
  | [], _ => rfl
  | (y, t) :: l, r => by
      by_cases hxy : y = x
      · subst hxy
        simp [hp, lookupTy]
      · simp only [List.filter_cons]
        split <;> simp [lookupTy, hxy, lookupTy_filter p hp l r]

theorem not_mem_filter {x : ident} (p : ident × type → Bool) (hp : ∀ t, p (x, t) = false) :
    ∀ (l : List (ident × type)), x ∉ names (l.filter p)
  | [] => by simp [names]
  | (y, t) :: l => by
      simp only [List.filter_cons]
      split
      · rename_i hy
        simp only [names, List.map_cons, List.mem_cons, not_or]
        refine ⟨fun h => ?_, not_mem_filter p hp l⟩
        subst h; simp [hp] at hy
      · exact not_mem_filter p hp l

/-! ## Expressions -/

section Expr

variable {ce : composite_env} {cenv : compilenv} {te te' : ident → typ}
  {vty : ident → type → Bool} {tty : ident → Bool}

theorem typeof_simpl (a : expr) : typeof (simpl_expr cenv a) = typeof a :=
  SimplLocalsproof.typeof_simpl_expr cenv a

theorem exprTy_simpl
    (H1 : ∀ x, tty x = true → te' x = te x)
    (H2 : ∀ x ty, VSet.mem x cenv = true → vty x ty = true → te' x = T ty) :
    ∀ (a : expr), exprTy ce te a = true → exprVars vty tty a = true →
      exprTy ce te' (simpl_expr cenv a) = true
  | .Econst_int .., h, _ | .Econst_float .., h, _ | .Econst_single .., h, _
  | .Econst_long .., h, _ | .Esizeof .., h, _ | .Ealignof .., h, _ => h
  | .Evar x ty, _, hv => by
      simp only [exprVars] at hv
      simp only [simpl_expr]
      split
      · rename_i hm; simp [exprTy, H2 x ty hm hv]
      · rfl
  | .Etempvar x ty, h, hv => by
      simp only [exprVars] at hv
      simpa [simpl_expr, exprTy, H1 x hv] using h
  | .Ederef b ty, h, hv => by
      simp only [exprTy, exprVars, Bool.and_eq_true] at h hv
      simp only [simpl_expr, exprTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨exprTy_simpl H1 H2 b h.1 hv, h.2⟩
  | .Eaddrof b ty, h, hv => by
      simp only [exprVars] at hv
      rw [exprTy_addrof] at h
      simp only [Bool.and_eq_true] at h
      simp only [simpl_expr]
      rw [exprTy_addrof]
      simp only [Bool.and_eq_true]
      refine ⟨⟨h.1.1, ?_⟩, ?_⟩
      · cases b with
        | Ederef c _ =>
            simp only [lvTy, Bool.and_eq_true, exprVars] at h hv ⊢
            simp only [simpl_expr, Bool.and_eq_true, typeof_simpl]
            exact ⟨exprTy_simpl H1 H2 c h.1.2.1 hv, h.1.2.2⟩
        | Efield c _ _ =>
            simp only [lvTy, Bool.and_eq_true, exprVars] at h hv ⊢
            simp only [simpl_expr, Bool.and_eq_true, typeof_simpl]
            exact ⟨exprTy_simpl H1 H2 c h.1.2.1 hv, h.1.2.2⟩
        | Evar x _ =>
            simp only [simpl_expr]; split <;> rfl
        | _ => simp only [simpl_expr, lvTy]
      · cases b with
        | Efield c _ _ =>
            simp only [bfOkTy] at h ⊢
            simp only [simpl_expr, typeof_simpl]
            exact h.2
        | Evar x _ =>
            simp only [simpl_expr]; split <;> rfl
        | _ => simp only [simpl_expr, bfOkTy]
  | .Eunop op b ty, h, hv => by
      simp only [exprTy, exprVars, Bool.and_eq_true] at h hv
      simp only [simpl_expr, exprTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨exprTy_simpl H1 H2 b h.1 hv, h.2⟩
  | .Ebinop op b c ty, h, hv => by
      simp only [exprTy, exprVars, Bool.and_eq_true] at h hv
      simp only [simpl_expr, exprTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨⟨exprTy_simpl H1 H2 b h.1.1 hv.1, exprTy_simpl H1 H2 c h.1.2 hv.2⟩, h.2⟩
  | .Ecast b ty, h, hv => by
      simp only [exprTy, exprVars, Bool.and_eq_true] at h hv
      simp only [simpl_expr, exprTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨exprTy_simpl H1 H2 b h.1 hv, h.2⟩
  | .Efield b f ty, h, hv => by
      simp only [exprTy, exprVars, Bool.and_eq_true] at h hv
      simp only [simpl_expr, exprTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨⟨exprTy_simpl H1 H2 b h.1.1 hv, h.1.2⟩, h.2⟩

theorem argsTy_simpl
    (H1 : ∀ x, tty x = true → te' x = te x)
    (H2 : ∀ x ty, VSet.mem x cenv = true → vty x ty = true → te' x = T ty) :
    ∀ (al : List expr) tl, argsTy ce te al tl = true → al.all (exprVars vty tty) = true →
      argsTy ce te' (al.map (simpl_expr cenv)) tl = true
  | [], _, _, _ => rfl
  | a :: al, t :: tl, h, hv => by
      simp only [argsTy, Bool.and_eq_true, List.all_cons] at h hv
      simp only [List.map_cons, argsTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨⟨exprTy_simpl H1 H2 a h.1.1 hv.1, h.1.2⟩, argsTy_simpl H1 H2 al tl h.2 hv.2⟩
  | a :: al, [], h, hv => by
      simp only [argsTy, Bool.and_eq_true, List.all_cons] at h hv
      simp only [List.map_cons, argsTy, Bool.and_eq_true, typeof_simpl]
      exact ⟨⟨exprTy_simpl H1 H2 a h.1.1 hv.1, h.1.2⟩, argsTy_simpl H1 H2 al [] h.2 hv.2⟩

theorem argTys_simpl : ∀ (al : List expr) tl,
    argTys (al.map (simpl_expr cenv)) tl = argTys al tl
  | [], _ => rfl
  | a :: al, t :: tl => by simp [argTys, argTys_simpl al tl]
  | a :: al, [] => by simp [argTys, typeof_simpl, argTys_simpl al []]

end Expr

/-! ## Casts and debug annotations -/

theorem make_cast_ty {ce te} {a : expr} {ty} (h : exprTy ce te a = true)
    (hc : castTy (typeof a) ty = true) :
    exprTy ce te (SimplLocals.make_cast a ty) = true ∧
      T (typeof (SimplLocals.make_cast a ty)) = T ty := by
  unfold SimplLocals.make_cast
  split <;> rename_i hcl <;> simp only [castTy, hcl, io, Bool.and_eq_true, tEq_iff] at hc
  all_goals first
    | exact ⟨h, hc⟩
    | exact ⟨h, hc.1.trans hc.2.symm⟩
    | (simp only [castTy] at hc; exact ⟨by simp [exprTy, h, hc], rfl⟩)
    | exact ⟨by simp [exprTy, h, castTy, io, hc], rfl⟩

theorem T_typeconv (ty : type) : T (typeconv ty) = T ty := by
  cases ty with
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl

theorem castTy_typeconv (ty : type) : castTy ty (typeconv ty) = true := by
  cases ty with
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl

theorem proj_inj (t : typ) : proj_xtype (inj_type t) = t := by cases t <;> rfl

theorem debug_temp_ty {ce te tyret id ty} (h : te id = T ty) :
    stmtTy ce te tyret (Sdebug_temp id ty) = true := by
  simp [Sdebug_temp, stmtTy, argsTy, exprTy, typeof, h, castTy_typeconv, argTys, ef_sig, proj_inj,
    T_typeconv, optTyB]

theorem debug_var_ty {ce te tyret id ty} : stmtTy ce te tyret (Sdebug_var id ty) = true := by
  simp [Sdebug_var, stmtTy, argsTy, exprTy, typeof, castTy, classify_cast, argTys, ef_sig,
    proj_inj, optTyB, typ_of_type]

theorem Sset_debug_ty {ce te tyret cfg id ty} {a : expr} (h : exprTy ce te a = true)
    (hc : castTy (typeof a) ty = true) (hid : te id = T ty) :
    stmtTy ce te tyret (Sset_debug cfg id ty a) = true := by
  obtain ⟨k1, k2⟩ := make_cast_ty h hc
  unfold Sset_debug
  split
  · simp [stmtTy, k1, k2, hid, debug_temp_ty hid]
  · simp [stmtTy, k1, k2, hid]

/-! ## Statements -/

section Stmt

variable {ce : composite_env} {cenv : compilenv} {te te' : ident → typ}
  {vty : ident → type → Bool} {tty : ident → Bool}

theorem optTyB_simpl (H3 : ∀ x, VSet.mem x cenv = false → te' x = te x)
    {x : Option ident} {t} (hc : check_opttemp cenv x = .OK ()) (h : optTyB te x t = true) :
    optTyB te' x t = true := by
  cases x with
  | none => rfl
  | some id =>
      simp only [check_opttemp, check_temp] at hc
      split at hc
      · cases hc
      · rename_i hm
        simp only [optTyB, tEq_iff] at h ⊢
        rw [H3 id (by simpa using hm), h]

/-- SimplLocals copies case labels. -/
theorem simpl_lblstmt_keys {cfg m} :
    ∀ (sl : labeled_statements) {sl'}, simpl_lblstmt cfg cenv sl = .OK sl' →
      lblKeys m sl = true → lblKeys m sl' = true
  | .LSnil, sl', e, _ => by simp only [simpl_lblstmt] at e; cases e; rfl
  | .LScons c s sl, sl', e, h => by
      simp only [lblKeys, Bool.and_eq_true] at h
      simp only [simpl_lblstmt] at e
      split at e
      · cases e
      · split at e
        · cases e
        · rename_i t2 h2; cases e
          simp only [lblKeys, Bool.and_eq_true]
          exact ⟨h.1, simpl_lblstmt_keys sl h2 h.2⟩

mutual
  theorem simpl_stmt_ty {cfg tyret}
      (H1 : ∀ x, tty x = true → te' x = te x)
      (H2 : ∀ x ty, VSet.mem x cenv = true → vty x ty = true → te' x = T ty)
      (H3 : ∀ x, VSet.mem x cenv = false → te' x = te x) :
      ∀ (s : statement) {s'}, simpl_stmt cfg cenv s = .OK s' →
        stmtTy ce te tyret s = true → stmtVars vty tty s = true → stmtTy ce te' tyret s' = true
    | .Sskip, s', e, _, _ | .Sbreak, s', e, _, _ | .Scontinue, s', e, _, _
    | .Sgoto _, s', e, _, _ => by simp only [simpl_stmt] at e; cases e; rfl
    | .Sreturn none, s', e, _, _ => by simp only [simpl_stmt] at e; cases e; rfl
    | .Sreturn (some a), s', e, h, hv => by
        simp only [simpl_stmt] at e; cases e
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [Option.map, stmtTy, Bool.and_eq_true, typeof_simpl]
        exact ⟨⟨exprTy_simpl H1 H2 a h.1.1 hv, h.1.2⟩, h.2⟩
    | .Sassign a b, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        obtain ⟨⟨⟨hl, hbf⟩, hb⟩, hcast⟩ := h
        have hb' := exprTy_simpl H1 H2 b hb hv.2
        simp only [simpl_stmt] at e
        split at e
        · rename_i id hlift
          cases e
          cases a with
          | Evar x ty =>
              simp only [is_liftable_var] at hlift
              split at hlift
              · rename_i hm
                cases hlift
                simp only [exprVars] at hv
                exact Sset_debug_ty hb' (by rwa [typeof_simpl]) (H2 _ _ hm hv.1)
              · cases hlift
          | _ => simp [is_liftable_var] at hlift
        · rename_i hlift
          cases e
          have key : lvTy ce te' (simpl_expr cenv a) = true ∧ bfOkTy ce (simpl_expr cenv a) = true := by
            cases a with
            | Evar x ty => simp only [simpl_expr]; split <;> exact ⟨rfl, rfl⟩
            | Ederef c _ =>
                simp only [lvTy, exprVars, Bool.and_eq_true] at hl hv
                simp only [simpl_expr, lvTy, bfOkTy, Bool.and_eq_true, typeof_simpl]
                exact ⟨⟨exprTy_simpl H1 H2 c hl.1 hv.1, hl.2⟩, trivial⟩
            | Efield c f ty =>
                simp only [lvTy, bfOkTy, exprVars, Bool.and_eq_true] at hl hbf hv
                simp only [simpl_expr, lvTy, bfOkTy, Bool.and_eq_true, typeof_simpl]
                exact ⟨⟨exprTy_simpl H1 H2 c hl.1 hv.1, hl.2⟩, hbf⟩
            | _ => simp [simpl_expr, lvTy, bfOkTy]
          simp only [stmtTy, Bool.and_eq_true, key.1, key.2, hb', typeof_simpl, hcast, and_self]
    | .Sset x b, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true, tEq_iff] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i u hc
          cases e
          simp only [check_temp] at hc
          split at hc
          · cases hc
          · rename_i hm
            simp only [stmtTy, Bool.and_eq_true, tEq_iff, typeof_simpl]
            exact ⟨exprTy_simpl H1 H2 b h.1 hv, by rw [H3 x (by simpa using hm), h.2]⟩
    | .Scall x b cl, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i u hc
          cases e
          simp only [stmtTy, Bool.and_eq_true, typeof_simpl, simpl_exprlist]
          refine ⟨exprTy_simpl H1 H2 b h.1 hv.1, ?_⟩
          have h2 := h.2
          split at h2
          · rename_i args rt cc heq
            simp only [Bool.and_eq_true] at h2 ⊢
            exact ⟨argsTy_simpl H1 H2 cl args h2.1 hv.2, optTyB_simpl H3 hc h2.2⟩
          · rename_i args rt cc _ heq
            simp only [Bool.and_eq_true] at h2 ⊢
            exact ⟨argsTy_simpl H1 H2 cl args h2.1 hv.2, optTyB_simpl H3 hc h2.2⟩
          · rfl
    | .Sbuiltin x ef tys bl, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true, beq_iff_eq] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i u hc
          cases e
          simp only [stmtTy, Bool.and_eq_true, beq_iff_eq, simpl_exprlist, argTys_simpl]
          exact ⟨⟨argsTy_simpl H1 H2 bl tys h.1.1 hv, h.1.2⟩, optTyB_simpl H3 hc h.2⟩
    | .Ssequence s1 s2, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i t1 h1
          split at e
          · cases e
          · rename_i t2 h2; cases e
            simp only [stmtTy, Bool.and_eq_true]
            exact ⟨simpl_stmt_ty H1 H2 H3 s1 h1 h.1 hv.1, simpl_stmt_ty H1 H2 H3 s2 h2 h.2 hv.2⟩
    | .Sloop s1 s2, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i t1 h1
          split at e
          · cases e
          · rename_i t2 h2; cases e
            simp only [stmtTy, Bool.and_eq_true]
            exact ⟨simpl_stmt_ty H1 H2 H3 s1 h1 h.1 hv.1, simpl_stmt_ty H1 H2 H3 s2 h2 h.2 hv.2⟩
    | .Sifthenelse a s1 s2, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i t1 h1
          split at e
          · cases e
          · rename_i t2 h2; cases e
            simp only [stmtTy, Bool.and_eq_true, typeof_simpl]
            exact ⟨⟨⟨exprTy_simpl H1 H2 a h.1.1.1 hv.1.1, h.1.1.2⟩,
              simpl_stmt_ty H1 H2 H3 s1 h1 h.1.2 hv.1.2⟩, simpl_stmt_ty H1 H2 H3 s2 h2 h.2 hv.2⟩
    | .Sswitch a sl, s', e, h, hv => by
        simp only [stmtTy, stmtVars, Bool.and_eq_true] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i t1 h1; cases e
          simp only [stmtTy, Bool.and_eq_true, typeof_simpl]
          exact ⟨⟨exprTy_simpl H1 H2 a h.1.1 hv.1, simpl_lblstmt_ty H1 H2 H3 sl h1 h.1.2 hv.2⟩,
            simpl_lblstmt_keys sl h1 h.2⟩
    | .Slabel l s, s', e, h, hv => by
        simp only [stmtTy, stmtVars] at h hv
        simp only [simpl_stmt] at e
        split at e
        · cases e
        · rename_i t1 h1; cases e
          exact simpl_stmt_ty (s' := t1) H1 H2 H3 s h1 h hv

  theorem simpl_lblstmt_ty {cfg tyret}
      (H1 : ∀ x, tty x = true → te' x = te x)
      (H2 : ∀ x ty, VSet.mem x cenv = true → vty x ty = true → te' x = T ty)
      (H3 : ∀ x, VSet.mem x cenv = false → te' x = te x) :
      ∀ (sl : labeled_statements) {sl'}, simpl_lblstmt cfg cenv sl = .OK sl' →
        lblTy ce te tyret sl = true → lblVars vty tty sl = true → lblTy ce te' tyret sl' = true
    | .LSnil, sl', e, _, _ => by simp only [simpl_lblstmt] at e; cases e; rfl
    | .LScons c s sl, sl', e, h, hv => by
        simp only [lblTy, lblVars, Bool.and_eq_true] at h hv
        simp only [simpl_lblstmt] at e
        split at e
        · cases e
        · rename_i t1 h1
          split at e
          · cases e
          · rename_i t2 h2; cases e
            simp only [lblTy, Bool.and_eq_true]
            exact ⟨simpl_stmt_ty H1 H2 H3 s h1 h.1 hv.1, simpl_lblstmt_ty H1 H2 H3 sl h2 h.2 hv.2⟩
end

theorem store_params_ty {tyret} :
    ∀ (params : List (ident × type)) s,
      params.all (fun p => tEq (te p.1) (T p.2) && castTy p.2 p.2) = true →
      stmtTy ce te tyret s = true → stmtTy ce te tyret (store_params cenv params s) = true
  | [], s, _, hs => hs
  | (id, ty) :: ps, s, hp, hs => by
      simp only [List.all_cons, Bool.and_eq_true, tEq_iff] at hp
      have ih := store_params_ty ps s hp.2 hs
      simp only [store_params, X86.Conventions1.parameter_needs_normalization]
      split
      · exact ih
      · simp [stmtTy, lvTy, bfOkTy, exprTy, typeof, hp.1.1, hp.1.2, ih]

theorem add_debug_params_ty {cfg tyret} (params : List (ident × type)) (s)
    (hp : ∀ p ∈ params, te p.1 = T p.2) (hs : stmtTy ce te tyret s = true) :
    stmtTy ce te tyret (add_debug_params cfg params s) = true := by
  unfold add_debug_params
  split
  · induction params with
    | nil => exact hs
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_param]
        simp only [stmtTy, Bool.and_eq_true]
        exact ⟨debug_temp_ty (hp p List.mem_cons_self),
          ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))⟩
  · exact hs

theorem add_debug_vars_ty {cfg tyret} (vars : List (ident × type)) (s)
    (hs : stmtTy ce te tyret s = true) :
    stmtTy ce te tyret (add_debug_vars cfg vars s) = true := by
  unfold add_debug_vars
  split
  · induction vars with
    | nil => exact hs
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_var]
        simp only [stmtTy, Bool.and_eq_true]
        exact ⟨debug_var_ty, ih⟩
  · exact hs

end Stmt

/-! ## Functions and programs -/

theorem cenv_domain {f : function} {x : ident} (h : VSet.mem x (cenv_for f) = true) :
    x ∈ names (f.fn_params ++ f.fn_vars) :=
  SimplLocalsproof.cenv_for_gen_domain _ _ _ (VSet.mem_2_proof _ _ h)

theorem transf_function_ty {ce cfg} {f f' : function} (h : functionPre ce f = true)
    (hfresh : TempsFresh f) (e : SimplLocals.transf_function cfg f = .OK f') :
    functionTy ce f' = true := by
  simp only [functionPre, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hv⟩, hp⟩ := h
  unfold SimplLocals.transf_function at e
  dsimp only at e
  split at e
  · split at e
    · cases e
    · rename_i body hbody
      cases e
      have H3 : ∀ (x : ident), VSet.mem x (cenv_for f) = false →
          lookupTy (f.fn_params ++ (f.fn_vars.filter (fun v => VSet.mem v.1 (cenv_for f)) ++
            f.fn_temps)) x = tenv f x := by
        intro x hx
        unfold tenv
        by_cases hpx : x ∈ names f.fn_params
        · rw [lookupTy_append_mem _ _ hpx, lookupTy_append_mem _ _ hpx]
        · rw [lookupTy_append_not_mem _ _ hpx, lookupTy_append_not_mem _ _ hpx,
            lookupTy_append_not_mem _ _
              (not_mem_filter (fun v : ident × type => VSet.mem v.1 (cenv_for f)) (fun _ => hx) _)]
      have H1 : ∀ x, tempOk f x = true →
          lookupTy (f.fn_params ++ (f.fn_vars.filter (fun v => VSet.mem v.1 (cenv_for f)) ++
            f.fn_temps)) x = tenv f x := by
        intro x hx
        cases hm : VSet.mem x (cenv_for f) with
        | false => exact H3 x hm
        | true =>
            have hd := cenv_domain hm
            simp only [tempOk, decide_eq_true_eq, names, List.map_append,
              List.mem_append] at hx hd
            unfold tenv
            rcases hx with hx | hx
            · rw [lookupTy_append_mem _ _ hx, lookupTy_append_mem _ _ hx]
            · rcases hd with hd | hd
              · rw [lookupTy_append_mem _ _ hd, lookupTy_append_mem _ _ hd]
              · exact absurd hd (hfresh x hx)
      have H2 : ∀ (x : ident) ty, VSet.mem x (cenv_for f) = true → localTy f x ty = true →
          lookupTy (f.fn_params ++ (f.fn_vars.filter (fun v => VSet.mem v.1 (cenv_for f)) ++
            f.fn_temps)) x = T ty := by
        intro x ty hm hl
        have hd := cenv_domain hm
        simp only [localTy, hd, decide_true, Bool.not_true, Bool.false_or, tEq_iff] at hl
        rw [← hl]
        by_cases hpx : x ∈ names f.fn_params
        · rw [lookupTy_append_mem _ _ hpx, lookupTy_append_mem _ _ hpx]
        · rw [lookupTy_append_not_mem _ _ hpx, lookupTy_append_not_mem _ _ hpx,
            lookupTy_filter (fun v : ident × type => VSet.mem v.1 (cenv_for f)) (fun _ => hm)]
          rcases List.mem_append.mp
              (show x ∈ names f.fn_params ++ names f.fn_vars by simpa [names] using hd) with hd | hd
          · exact absurd hd hpx
          · exact lookupTy_append_mem _ _ hd
      have hparams : ∀ p ∈ f.fn_params,
          lookupTy (f.fn_params ++ (f.fn_vars.filter (fun v => VSet.mem v.1 (cenv_for f)) ++
            f.fn_temps)) p.1 = T p.2 := by
        intro p hpm
        have hpx : p.1 ∈ names f.fn_params := List.mem_map_of_mem hpm
        simp only [List.all_eq_true, Bool.and_eq_true, tEq_iff] at hp
        rw [lookupTy_append_mem _ _ hpx, ← (hp p hpm).1]
        unfold tenv
        rw [lookupTy_append_mem _ _ hpx]
      have hb' := simpl_stmt_ty H1 H2 H3 _ hbody hb hv
      simp only [functionTy, Bool.and_eq_true, List.all_eq_true, tEq_iff]
      refine ⟨add_debug_params_ty _ _ hparams (store_params_ty _ _ ?_ (add_debug_vars_ty _ _ hb')),
        hparams⟩
      simp only [List.all_eq_true, Bool.and_eq_true, tEq_iff] at hp ⊢
      exact fun p hpm => ⟨hparams p hpm, (hp p hpm).2⟩
  · cases e

/-- Every internal function of `p` passes `functionPre` and has fresh temporaries. -/
def ProgramPre (p : program) : Prop :=
  ∀ i f, (i, Common.AST.globdef.Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    functionPre p.prog_comp_env f = true ∧ TempsFresh f

/-- SimplLocals output passes the Clight typing check. -/
theorem transf_program_ty {cfg} {p p' : program} (h : ProgramPre p)
    (e : SimplLocals.transf_program cfg p = .OK p') : programTy p' = true := by
  unfold SimplLocals.transf_program Common.AST.transform_partial_program
    Common.AST.transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      refine List.all_eq_true.mpr (fun ⟨i, d⟩ hm => ?_)
      cases d with
      | Gvar => rfl
      | Gfun fd' =>
          cases fd' with
          | External => rfl
          | Internal g' =>
              obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
              cases fd with
              | Internal g =>
                  simp only [SimplLocals.transf_fundef] at hfd
                  split at hfd
                  · cases hfd
                  · rename_i g'' hg
                    cases hfd
                    obtain ⟨hpre, hfr⟩ := h i g hin
                    exact transf_function_ty hpre hfr hg
              | External => simp only [SimplLocals.transf_fundef] at hfd; cases hfd

/-- From SimplLocals input that passes `ProgramPre`, Selection's `type_function`
succeeds on every function of the Cminor program. -/
theorem cminor_type_function {cfg} {p p' : program} {q : Csharpminor.program}
    {r : Backend.Cminor.program} (h : ProgramPre p)
    (e0 : SimplLocals.transf_program cfg p = .OK p')
    (e1 : Cshmgen.transl_program p' = .OK q) (e2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs →
      ∃ env, Backend.Cminortyping.type_function g = .OK env :=
  ClightTy.cminor_type_function (transf_program_ty h e0) e1 e2

/-- From SimplLocals input that passes `ProgramPre`, every switch of the Cminor
program has its case keys in `[0, modulus)`. -/
theorem cminor_keys {cfg} {p p' : program} {q : Csharpminor.program}
    {r : Backend.Cminor.program} (h : ProgramPre p)
    (e0 : SimplLocals.transf_program cfg p = .OK p')
    (e1 : Cshmgen.transl_program p' = .OK q) (e2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs → ClightTy.SwKeys g.fn_body :=
  ClightTy.cminor_keys (transf_program_ty h e0) e1 e2

end CompCert4Lean.Cfrontend.SimplLocalsTy
