import CompCert4Lean.Allocator.Complete.BuiltinShapesClight
import CompCert4Lean.Cfrontend.SimplLocals

/-!
# The builtin frontend premise through SimplLocals

SimplLocals keeps every builtin and call, turns some variables into
temporaries (so fewer callees name a global), and adds `EF_debug` builtins,
which are always ready. So it keeps `ClightReadyProgram`.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinShapesSimpl

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Cfrontend.SimplLocals
open CompCert4Lean.Allocator.Complete.BuiltinShapesSelection (FrontReady)
open CompCert4Lean.Allocator.Complete.BuiltinShapesFront
open CompCert4Lean.Allocator.Complete.BuiltinShapesClight

theorem debug_ready (v : Bool) (k i tys) (n : Nat) :
    FrontReady v (.EF_debug k i tys) n none = true := by
  simp [FrontReady, BuiltinShapesSelection.lowered, BuiltinShapesSelection.DefaultReady,
    BuiltinReadiness.ShapeReady, BuiltinReadiness.SigReady, BuiltinReadiness.SigClassReady,
    CompCert4Lean.Backend.RTLSupportedOps.xtypeNA, xtype_of_chunk, BuiltinShapesRTLgen.resShape, ef_sig,
    BuiltinReadiness.needsShapes, BridgeAllocation.simpleRes,
    CompCert4Lean.Backend.Selection.sel_builtin_res]

theorem simpl_head (cenv) : ∀ (a : LExpr) id, clHead (simpl_expr cenv a) = some id →
    clHead a = some id
  | .Evar i ty, id, h => by
      simp only [simpl_expr] at h
      split at h
      · simp [clHead] at h
      · exact h
  | .Ederef a _, id, h | .Eaddrof a _, id, h | .Ecast a _, id, h => by
      simp only [simpl_expr, clHead] at h ⊢; exact simpl_head cenv a id h
  | .Econst_int .., _, h | .Econst_float .., _, h | .Econst_single .., _, h
  | .Econst_long .., _, h | .Etempvar .., _, h | .Eunop .., _, h | .Ebinop .., _, h
  | .Efield .., _, h | .Esizeof .., _, h | .Ealignof .., _, h => by
      simp [simpl_expr, clHead] at h

variable (dm dm' : LDefmap)
  (hdm : ∀ id ef a r c, PTree.get id dm' =
      some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) →
    PTree.get id dm = some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)))

include hdm in
theorem call_ready (v : Bool) (cenv) (fn : LExpr) (n optid)
    (h : clCallReady dm v (clHead fn) n optid = true) :
    clCallReady dm' v (clHead (simpl_expr cenv fn)) n optid = true := by
  cases hh : clHead (simpl_expr cenv fn) with
  | none => rfl
  | some id =>
      rw [simpl_head cenv fn id hh] at h
      unfold clCallReady at h ⊢
      dsimp only at h ⊢
      cases hg : PTree.get id dm' with
      | none => rfl
      | some g =>
          rcases g with (_ | ⟨ef, a, r, c⟩) | _
          · rfl
          · erw [hdm _ _ _ _ _ hg] at h; exact h
          · rfl

/-- Peel one `match` on a result. -/
local macro "peel" h:ident : tactic => `(tactic| (split at $h:ident; · cases $h:ident))

include hdm in
mutual
theorem simpl_stmt_ready (cfg) (v : Bool) (cenv) : ∀ (s : LStmt) ts, simpl_stmt cfg cenv s = .OK ts →
    clReady dm v s = true → clReady dm' v ts = true
  | .Sskip, ts, h, _ | .Sbreak, ts, h, _ | .Scontinue, ts, h, _ | .Sgoto _, ts, h, _
  | .Sreturn _, ts, h, _ => by simp only [simpl_stmt] at h; cases h; rfl
  | .Sassign a b, ts, h, _ => by
      simp only [simpl_stmt] at h
      split at h <;> cases h
      · unfold Sset_debug; split
        · simp [clReady, Sdebug_temp, debug_ready]
        · rfl
      · rfl
  | .Sset _ _, ts, h, _ => by simp only [simpl_stmt] at h; peel h; cases h; rfl
  | .Scall optid fn args, ts, h, hs => by
      simp only [simpl_stmt] at h; peel h; cases h
      simp only [clReady, simpl_exprlist, List.length_map] at hs ⊢
      exact call_ready dm dm' hdm v cenv fn _ _ hs
  | .Sbuiltin optid ef tys args, ts, h, hs => by
      simp only [simpl_stmt] at h; peel h; cases h
      simpa [clReady, simpl_exprlist] using hs
  | .Ssequence a b, ts, h, hs | .Sloop a b, ts, h, hs => by
      simp only [clReady, Bool.and_eq_true] at hs
      simp only [simpl_stmt] at h; peel h; rename_i ta hta; peel h; rename_i tb htb; cases h
      simp [clReady, simpl_stmt_ready cfg v cenv a ta hta hs.1,
        simpl_stmt_ready cfg v cenv b tb htb hs.2]
  | .Sifthenelse c a b, ts, h, hs => by
      simp only [clReady, Bool.and_eq_true] at hs
      simp only [simpl_stmt] at h; peel h; rename_i ta hta; peel h; rename_i tb htb; cases h
      simp [clReady, simpl_stmt_ready cfg v cenv a ta hta hs.1,
        simpl_stmt_ready cfg v cenv b tb htb hs.2]
  | .Sswitch a cases, ts, h, hs => by
      simp only [clReady] at hs
      simp only [simpl_stmt] at h; peel h; rename_i tc htc; cases h
      simp [clReady, simpl_lblstmt_ready cfg v cenv cases tc htc hs]
  | .Slabel l a, ts, h, hs => by
      simp only [clReady] at hs
      simp only [simpl_stmt] at h; peel h; rename_i ta hta; cases h
      simp [clReady, simpl_stmt_ready cfg v cenv a ta hta hs]

theorem simpl_lblstmt_ready (cfg) (v : Bool) (cenv) : ∀ (s : LLbl) ts,
    simpl_lblstmt cfg cenv s = .OK ts → clLblReady dm v s = true → clLblReady dm' v ts = true
  | .LSnil, ts, h, _ => by simp only [simpl_lblstmt] at h; cases h; rfl
  | .LScons _ s rest, ts, h, hs => by
      simp only [clLblReady, Bool.and_eq_true] at hs
      simp only [simpl_lblstmt] at h; peel h; rename_i t ht; peel h; rename_i tr htr; cases h
      simp [clLblReady, simpl_stmt_ready cfg v cenv s t ht hs.1,
        simpl_lblstmt_ready cfg v cenv rest tr htr hs.2]
end

theorem store_params_ready (v : Bool) (cenv) : ∀ (ps : List (ident × CompCert4Lean.Cfrontend.Ctypes.type)) s,
    clReady dm' v s = true → clReady dm' v (store_params cenv ps s) = true
  | [], s, h => h
  | (id, ty) :: ps, s, h => by
      simp only [store_params]
      have ih := store_params_ready v cenv ps s h
      split
      · split
        · simp [clReady, ih]
        · exact ih
      · simp [clReady, ih]

theorem debug_vars_ready (cfg) (v : Bool) (vars) (s) (h : clReady dm' v s = true) :
    clReady dm' v (add_debug_vars cfg vars s) = true := by
  unfold add_debug_vars
  split
  · induction vars with
    | nil => exact h
    | cons x xs ih =>
        simp only [List.foldr_cons, add_debug_var]
        simp [clReady, Sdebug_var, debug_ready, ih]
  · exact h

theorem debug_params_ready (cfg) (v : Bool) (ps) (s) (h : clReady dm' v s = true) :
    clReady dm' v (add_debug_params cfg ps s) = true := by
  unfold add_debug_params
  split
  · induction ps with
    | nil => exact h
    | cons x xs ih =>
        simp only [List.foldr_cons, add_debug_param]
        simp [clReady, Sdebug_temp, debug_ready, ih]
  · exact h

/-- SimplLocals keeps the builtin frontend premise. -/
theorem simplLocals_ready (cfg) (p p' : CompCert4Lean.Cfrontend.Clight.program)
    (h : transf_program cfg p = .OK p') (hp : ClightReadyProgram p) : ClightReadyProgram p' := by
  unfold transf_program at h
  split at h
  · cases h
  rename_i p0 hp0
  cases h
  have hdm : ∀ id ef a r c, PTree.get id (prog_defmap p0) =
      some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) →
      PTree.get id (prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p)) =
        some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef a r c)) := by
    intro id ef a r c hg
    obtain ⟨g, hg', hf⟩ := transform_partial_program2_defmap _ _ _ p0 hp0 id _ hg
    cases g with
    | Internal f => simp only [CompCert4Lean.Cfrontend.SimplLocals.transf_fundef] at hf; split at hf <;> cases hf
    | External ef0 a0 r0 c0 =>
        simp only [CompCert4Lean.Cfrontend.SimplLocals.transf_fundef] at hf
        cases hf; exact hg'
  intro i f' hm
  unfold CompCert4Lean.Common.AST.transform_partial_program
    CompCert4Lean.Common.AST.transform_partial_program2 at hp0
  split at hp0
  · cases hp0
  rename_i defs hd
  cases hp0
  obtain ⟨fd, hin, hfd⟩ :=
    CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  cases fd with
  | External ef0 a0 r0 c0 =>
      simp only [CompCert4Lean.Cfrontend.SimplLocals.transf_fundef] at hfd; cases hfd
  | Internal f =>
      simp only [CompCert4Lean.Cfrontend.SimplLocals.transf_fundef] at hfd
      split at hfd
      · cases hfd
      rename_i tf htf
      cases hfd
      have hr := hp i f hin
      unfold transf_function at htf
      dsimp only at htf
      split at htf
      · split at htf
        · cases htf
        rename_i body hbody
        cases htf
        exact debug_params_ready _ cfg _ _ _ (store_params_ready _ _ _ _ _
          (debug_vars_ready _ cfg _ _ _ (simpl_stmt_ready _ _ hdm cfg _ _ _ body hbody hr)))
      · cases htf

end CompCert4Lean.Allocator.Complete.BuiltinShapesSimpl
