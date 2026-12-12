import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.SimplLocalsproof
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# SimplLocals preserves the Cshmgen checker

If a Clight program passes `ClightOk.programOk` and SimplLocals succeeds on
it, the output passes `ClightOk.programOk` too. SimplLocals turns
non-addressed scalar variables into temporaries. It never lifts a variable
whose address is taken (`compat_cenv_for`), so every `&x` stays an lvalue.
The stores and debug annotations it adds are well formed because parameters
pass `paramOk`.
-/

namespace CompCert4Lean.Cfrontend.SimplLocalsOk

open CompCert4Lean.Common.AST (ident)
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.ClightOk
open CompCert4Lean.Cfrontend.SimplLocals
open CompCert4Lean.Cfrontend.SimplLocalsproof (compat_cenv)

variable {ce : composite_env} {cenv : compilenv}

theorem typeof_simpl (a : expr) : typeof (simpl_expr cenv a) = typeof a :=
  SimplLocalsproof.typeof_simpl_expr cenv a

theorem compat_l {a b} (h : compat_cenv (VSet.union a b) cenv) : compat_cenv a cenv :=
  SimplLocalsproof.compat_cenv_union_l a b cenv h

theorem compat_r {a b} (h : compat_cenv (VSet.union a b) cenv) : compat_cenv b cenv :=
  SimplLocalsproof.compat_cenv_union_r a b cenv h

theorem not_mem_of_compat_singleton {id} (h : compat_cenv (VSet.singleton id) cenv) :
    VSet.mem id cenv = false := by
  cases hm : VSet.mem id cenv
  · rfl
  · exact (h id (VSet.singleton_2_proof id id rfl)
      ((SimplLocalsproof.VSF.mem_iff_proof _ _).mpr hm)).elim

theorem fieldBf_simpl (c : expr) (f : ident) :
    fieldBf ce (typeof (simpl_expr cenv c)) f = fieldBf ce (typeof c) f := by
  rw [typeof_simpl]

theorem simpl_expr_ok :
    ∀ a, exprOk ce a = true → compat_cenv (addr_taken_expr a) cenv →
      exprOk ce (simpl_expr cenv a) = true
  | .Econst_int _ _, h, _ | .Econst_float _ _, h, _ | .Econst_single _ _, h, _
  | .Econst_long _ _, h, _ | .Etempvar _ _, h, _ | .Esizeof _ _, h, _
  | .Ealignof _ _, h, _ => by simpa [simpl_expr] using h
  | .Evar id ty, h, _ => by
      simp only [simpl_expr]; split
      · simp [exprOk]
      · exact h
  | .Ederef b ty, h, hc => by
      simp only [exprOk, Bool.and_eq_true, simpl_expr] at h ⊢
      exact ⟨simpl_expr_ok b h.1 hc, h.2⟩
  | .Eunop op b ty, h, hc => by
      simp only [exprOk, Bool.and_eq_true, simpl_expr, typeof_simpl] at h ⊢
      exact ⟨simpl_expr_ok b h.1 hc, h.2⟩
  | .Ecast b ty, h, hc => by
      simp only [exprOk, Bool.and_eq_true, simpl_expr, typeof_simpl] at h ⊢
      exact ⟨simpl_expr_ok b h.1 hc, h.2⟩
  | .Ebinop op b c ty, h, hc => by
      simp only [exprOk, Bool.and_eq_true, simpl_expr, typeof_simpl] at h ⊢
      simp only [addr_taken_expr] at hc
      exact ⟨⟨simpl_expr_ok b h.1.1 (compat_l hc), simpl_expr_ok c h.1.2 (compat_r hc)⟩, h.2⟩
  | .Efield b f ty, h, hc => by
      simp only [exprOk, Bool.and_eq_true, simpl_expr, typeof_simpl] at h ⊢
      exact ⟨simpl_expr_ok b h.1 hc, h.2⟩
  | .Eaddrof b ty, h, hc => by
      cases b with
      | Evar id t =>
          simp only [addr_taken_expr] at hc
          simp [simpl_expr, not_mem_of_compat_singleton hc, exprOk, lvBf]
      | Ederef c t =>
          simp only [exprOk, Bool.and_eq_true, lvBf] at h
          simp only [addr_taken_expr] at hc
          simp only [simpl_expr, exprOk, lvBf, Bool.and_eq_true]
          exact ⟨h.1, simpl_expr_ok c h.2 hc⟩
      | Efield c f t =>
          simp only [exprOk, Bool.and_eq_true, lvBf] at h
          simp only [addr_taken_expr] at hc
          simp only [simpl_expr, exprOk, lvBf, Bool.and_eq_true, typeof_simpl]
          exact ⟨h.1, simpl_expr_ok c h.2 hc⟩
      | _ => simp [exprOk, lvBf] at h

theorem simpl_exprlist_ok :
    ∀ al tl, argsOk ce al tl = true → compat_cenv (addr_taken_exprlist al) cenv →
      argsOk ce (simpl_exprlist cenv al) tl = true
  | [], tl, h, _ => by simpa [simpl_exprlist] using h
  | a :: as, t :: ts, h, hc => by
      simp only [addr_taken_exprlist] at hc
      simp only [argsOk, Bool.and_eq_true] at h
      have ih := simpl_exprlist_ok as ts h.2 (compat_r hc)
      simp only [simpl_exprlist, List.map_cons, argsOk, Bool.and_eq_true, typeof_simpl] at ih ⊢
      exact ⟨⟨simpl_expr_ok a h.1.1 (compat_l hc), h.1.2⟩, ih⟩
  | a :: as, [], h, hc => by
      simp only [addr_taken_exprlist] at hc
      simp only [argsOk, Bool.and_eq_true] at h
      have ih := simpl_exprlist_ok as [] h.2 (compat_r hc)
      simp only [simpl_exprlist, List.map_cons, argsOk, Bool.and_eq_true, typeof_simpl] at ih ⊢
      exact ⟨⟨simpl_expr_ok a h.1.1 (compat_l hc), h.1.2⟩, ih⟩

/-- `ty` converts to its argument-passing type. -/
theorem castOk_typeconv (ty : type) : castOk ty (typeconv ty) = true := by
  cases ty with
  | Tint sz _ _ => cases sz <;> rfl
  | Tfloat sz _ => cases sz <;> rfl
  | _ => rfl

theorem make_cast_ok {a ty} (h : exprOk ce a = true) (hc : castOk (typeof a) ty = true) :
    exprOk ce (SimplLocals.make_cast a ty) = true := by
  unfold SimplLocals.make_cast
  split <;> simp [exprOk, h, hc]

theorem Sset_debug_ok {cfg tyret id ty a} (h : exprOk ce a = true)
    (hc : castOk (typeof a) ty = true) :
    stmtOk ce tyret (Sset_debug cfg id ty a) = true := by
  unfold Sset_debug
  split <;> simp [stmtOk, make_cast_ok h hc, Sdebug_temp, argsOk, exprOk, typeof,
    castOk_typeconv]

mutual
theorem simpl_stmt_ok {cfg tyret} :
    ∀ s s', stmtOk ce tyret s = true → compat_cenv (addr_taken_stmt s) cenv →
      simpl_stmt cfg cenv s = .OK s' → stmtOk ce tyret s' = true
  | .Sskip, _, _, _, e | .Sbreak, _, _, _, e | .Scontinue, _, _, _, e
  | .Sgoto _, _, _, _, e => by simp only [simpl_stmt] at e; cases e; rfl
  | .Sassign a b, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hl, hb⟩, hcast⟩, hst⟩ := h
      simp only [simpl_stmt] at e
      split at e
      · cases e
        exact Sset_debug_ok (simpl_expr_ok b hb (compat_r hc)) (by rwa [typeof_simpl])
      · cases e
        rename_i hlift
        have hb' := simpl_expr_ok b hb (compat_r hc)
        -- the lvalue is not lifted, so it keeps its shape
        have key : lvOk ce (simpl_expr cenv a) = true ∧
            lvBf ce (simpl_expr cenv a) = lvBf ce a := by
          simp only [lvOk, Bool.and_eq_true] at hl
          cases a with
          | Evar id t =>
              simp only [is_liftable_var] at hlift
              split at hlift
              · cases hlift
              · rename_i hm
                simp [simpl_expr, hm, lvOk, lvBf]
          | Ederef c t =>
              simp only [addr_taken_expr] at hc
              simp only [simpl_expr, lvOk, lvBf, Bool.and_eq_true]
              exact ⟨⟨rfl, simpl_expr_ok c hl.2 (compat_l hc)⟩, trivial⟩
          | Efield c f t =>
              simp only [addr_taken_expr] at hc
              simp only [lvBf] at hl
              simp only [simpl_expr, lvOk, lvBf, Bool.and_eq_true, typeof_simpl]
              exact ⟨⟨hl.1, simpl_expr_ok c hl.2 (compat_l hc)⟩, trivial⟩
          | _ => simp [lvBf] at hl
        simp only [stmtOk, Bool.and_eq_true, key.1, key.2, typeof_simpl, hb', hcast, hst,
          and_self]
  | .Sset x b, s', h, hc, e => by
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · cases e
        exact simpl_expr_ok b h hc
  | .Scall x b cl, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · cases e
        simp only [stmtOk, Bool.and_eq_true, typeof_simpl]
        exact ⟨⟨h.1.1, simpl_expr_ok b h.1.2 (compat_l hc)⟩,
          simpl_exprlist_ok _ _ h.2 (compat_r hc)⟩
  | .Sbuiltin x ef tys bl, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · cases e
        exact simpl_exprlist_ok _ _ h hc
  | .Ssequence s1 s2, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        split at e
        · cases e
        · rename_i t2 h2
          cases e
          simp only [stmtOk, Bool.and_eq_true]
          exact ⟨simpl_stmt_ok s1 _ h.1 (compat_l hc) h1,
            simpl_stmt_ok s2 _ h.2 (compat_r hc) h2⟩
  | .Sloop s1 s2, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        split at e
        · cases e
        · rename_i t2 h2
          cases e
          simp only [stmtOk, Bool.and_eq_true]
          exact ⟨simpl_stmt_ok s1 _ h.1 (compat_l hc) h1,
            simpl_stmt_ok s2 _ h.2 (compat_r hc) h2⟩
  | .Sifthenelse a s1 s2, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        split at e
        · cases e
        · rename_i t2 h2
          cases e
          simp only [stmtOk, Bool.and_eq_true]
          exact ⟨⟨simpl_expr_ok a h.1.1 (compat_l hc),
            simpl_stmt_ok s1 _ h.1.2 (compat_l (compat_r hc)) h1⟩,
            simpl_stmt_ok s2 _ h.2 (compat_r (compat_r hc)) h2⟩
  | .Sreturn none, s', h, hc, e => by
      simp only [simpl_stmt] at e; cases e; rfl
  | .Sreturn (some a), s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      cases e
      simp only [Option.map, stmtOk, Bool.and_eq_true, typeof_simpl]
      exact ⟨simpl_expr_ok a h.1 hc, h.2⟩
  | .Sswitch a sl, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk, Bool.and_eq_true] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        cases e
        simp only [stmtOk, Bool.and_eq_true, typeof_simpl]
        exact ⟨⟨simpl_expr_ok a h.1.1 (compat_l hc), h.1.2⟩,
          simpl_lblstmt_ok sl _ h.2 (compat_r hc) h1⟩
  | .Slabel l s, s', h, hc, e => by
      simp only [addr_taken_stmt] at hc
      simp only [stmtOk] at h
      simp only [simpl_stmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        cases e
        simp only [stmtOk]
        exact simpl_stmt_ok s _ h hc h1

theorem simpl_lblstmt_ok {cfg tyret} :
    ∀ sl sl', lblOk ce tyret sl = true → compat_cenv (addr_taken_lblstmt sl) cenv →
      simpl_lblstmt cfg cenv sl = .OK sl' → lblOk ce tyret sl' = true
  | .LSnil, _, _, _, e => by simp only [simpl_lblstmt] at e; cases e; rfl
  | .LScons c s sl, sl', h, hc, e => by
      simp only [addr_taken_lblstmt] at hc
      simp only [lblOk, Bool.and_eq_true] at h
      simp only [simpl_lblstmt] at e
      split at e
      · cases e
      · rename_i t1 h1
        split at e
        · cases e
        · rename_i t2 h2
          cases e
          simp only [lblOk, Bool.and_eq_true]
          exact ⟨simpl_stmt_ok s _ h.1 (compat_l hc) h1,
            simpl_lblstmt_ok sl _ h.2 (compat_r hc) h2⟩
end

theorem storeOk_complete {ty} (h : storeOk ce ty .Full = true) : complete_type ce ty = true := by
  cases ty with
  | Tstruct => simpa [storeOk, access_mode] using h
  | Tunion => simpa [storeOk, access_mode] using h
  | Tint sz sg _ => rfl
  | Tfloat sz _ => rfl
  | Tlong => rfl
  | Tpointer => rfl
  | _ => simp [storeOk, access_mode] at h

theorem store_params_ok {tyret} :
    ∀ params s, params.all (paramOk ce) = true → stmtOk ce tyret s = true →
      stmtOk ce tyret (store_params cenv params s) = true
  | [], s, _, hs => hs
  | (id, ty) :: ps, s, hp, hs => by
      simp only [List.all_cons, Bool.and_eq_true, paramOk] at hp
      have ih := store_params_ok ps s hp.2 hs
      simp only [store_params]
      split
      · split
        · simp only [stmtOk, Bool.and_eq_true, ih, and_true]
          exact make_cast_ok rfl hp.1.2
        · exact ih
      · simp [stmtOk, lvOk, lvBf, exprOk, typeof, hp.1.1, hp.1.2, ih]

theorem add_debug_params_ok {cfg tyret} (params s) (hs : stmtOk ce tyret s = true) :
    stmtOk ce tyret (add_debug_params cfg params s) = true := by
  unfold add_debug_params
  split
  · induction params with
    | nil => exact hs
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_param]
        simp [stmtOk, Sdebug_temp, argsOk, exprOk, typeof, castOk_typeconv, ih]
  · exact hs

theorem add_debug_vars_ok {cfg tyret} (vars s) (hs : stmtOk ce tyret s = true) :
    stmtOk ce tyret (add_debug_vars cfg vars s) = true := by
  unfold add_debug_vars
  split
  · induction vars with
    | nil => exact hs
    | cons p ps ih =>
        simp only [List.foldr_cons, add_debug_var]
        simp [stmtOk, Sdebug_var, argsOk, exprOk, lvBf, castOk, classify_cast, typeof, ih]
  · exact hs

theorem transf_function_ok {cfg f f'} (h : functionOk ce f = true)
    (e : SimplLocals.transf_function cfg f = .OK f') : functionOk ce f' = true := by
  simp only [functionOk, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hv⟩, hp⟩ := h
  unfold SimplLocals.transf_function at e
  dsimp only at e
  split at e
  · split at e
    · cases e
    · rename_i body hbody
      cases e
      have hb' := simpl_stmt_ok _ _ hb (SimplLocalsproof.compat_cenv_for f) hbody
      simp only [functionOk, Bool.and_eq_true, List.all_eq_true]
      refine ⟨⟨add_debug_params_ok _ _ (store_params_ok _ _ hp (add_debug_vars_ok _ _ hb')),
        ?_⟩, ?_⟩
      · intro v hm
        simp only [remove_lifted, List.mem_filter] at hm
        rcases List.mem_append.mp hm.1 with hm' | hm'
        · simp only [List.all_eq_true, paramOk, Bool.and_eq_true] at hp
          exact storeOk_complete (hp v hm').1
        · simp only [List.all_eq_true] at hv
          exact hv v hm'
      · simpa [List.all_eq_true] using hp
  · cases e

theorem programOk_iff {p : program} :
    programOk p = true ↔ ∀ i f, (i, Common.AST.globdef.Gfun f) ∈ p.prog_defs →
      fundefOk p.prog_comp_env f = true := by
  simp only [programOk, List.all_eq_true]
  constructor
  · intro h i f hm; simpa using h _ hm
  · intro h d hm
    rcases d with ⟨i, g⟩
    cases g with
    | Gfun f => exact h i f hm
    | Gvar => rfl

/-- SimplLocals preserves the Cshmgen checker. -/
theorem transf_program_ok {cfg} {p p' : program} (h : programOk p = true)
    (e : SimplLocals.transf_program cfg p = .OK p') : programOk p' = true := by
  unfold SimplLocals.transf_program Common.AST.transform_partial_program
    Common.AST.transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      rw [programOk_iff] at h
      refine programOk_iff.mpr ?_
      intro i f hm
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i f hm
      have hok := h i fd hin
      cases fd with
      | Internal g =>
          simp only [transf_fundef] at hfd
          split at hfd
          · cases hfd
          · rename_i g' hg
            cases hfd
            exact transf_function_ok hok hg
      | External =>
          simp only [transf_fundef] at hfd
          cases hfd
          exact hok

end CompCert4Lean.Cfrontend.SimplLocalsOk
