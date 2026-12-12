import CompCert4Lean.Backend.Cminortyping

/-!
# Completeness of Cminor type inference

If a Cminor function is well typed under some environment (its parameters
have the signature's types and its body satisfies `wt_stmt`), then
`type_function` succeeds. This is the Cminor counterpart of
`RTLtyping.type_function_complete`, and it is what Selection needs.
-/

namespace CompCert4Lean.Backend.Cminortyping

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Common.Unityping
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Backend.Cminor

variable {env : typenv}

theorem set_complete' {e : S.typenv} {x ty} (hs : S.satisf env e) (hx : env x = ty) :
    ∃ e', S.set e x ty = OK e' ∧ S.satisf env e' :=
  UniSolver.set_complete RTLtypes.algebra env e x ty hs hx

theorem expect_complete (e : S.typenv) (t : typ) : expect e t t = OK e := by
  unfold expect
  split
  · rfl
  · rename_i h _; exact absurd rfl h

theorem type_expr_complete {a t} (hwt : wt_expr env a t) :
    ∀ e, S.satisf env e → ∃ e', type_expr e a t = OK e' ∧ S.satisf env e' := by
  induction hwt with
  | wt_Evar id => intro e hs; exact set_complete' hs rfl
  | wt_Econst c => intro e hs; exact ⟨e, expect_complete _ _, hs⟩
  | wt_Eunop op a1 targ1 tres hop _ ih =>
      intro e hs
      obtain ⟨e1, h1, hs1⟩ := ih e hs
      refine ⟨e1, ?_, hs1⟩
      simp only [type_expr, hop, h1, expect_complete]
  | wt_Ebinop op a1 a2 targ1 targ2 tres hop _ _ ih1 ih2 =>
      intro e hs
      obtain ⟨e1, h1, hs1⟩ := ih1 e hs
      obtain ⟨e2, h2, hs2⟩ := ih2 e1 hs1
      refine ⟨e2, ?_, hs2⟩
      simp only [type_expr, hop, h1, h2, expect_complete]
  | wt_Eload chunk a1 _ ih =>
      intro e hs
      obtain ⟨e1, h1, hs1⟩ := ih e hs
      refine ⟨e1, ?_, hs1⟩
      simp only [type_expr, h1, expect_complete]

theorem type_exprlist_complete :
    ∀ {al tl}, list_forall2 (wt_expr env) al tl →
      ∀ e, S.satisf env e → ∃ e', type_exprlist e al tl = OK e' ∧ S.satisf env e'
  | [], [], _, e, hs => ⟨e, rfl, hs⟩
  | a :: al, t :: tl, h, e, hs => by
      cases h with
      | cons _ _ ha hl =>
          obtain ⟨e1, h1, hs1⟩ := type_expr_complete ha e hs
          obtain ⟨e2, h2, hs2⟩ := type_exprlist_complete hl e1 hs1
          exact ⟨e2, by simp only [type_exprlist]; rw [h1]; exact h2, hs2⟩
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

theorem type_assign_complete {id a t} (hwt : wt_expr env a t) (ht : t = env id)
    (e : S.typenv) (hs : S.satisf env e) :
    ∃ e', type_assign e id a = OK e' ∧ S.satisf env e' := by
  cases hwt with
  | wt_Evar id' =>
      obtain ⟨c, e1, h1, hs1⟩ :=
        UniSolver.move_complete RTLtypes.algebra env e id id' hs ht.symm
      have h1' : S.move e id id' = OK (c, e1) := h1
      exact ⟨e1, by simp only [type_assign, h1'], hs1⟩
  | wt_Econst c => exact set_complete' hs ht.symm
  | wt_Eunop op a1 targ1 tres hop ha =>
      obtain ⟨e1, h1, hs1⟩ := type_expr_complete ha e hs
      obtain ⟨e2, h2, hs2⟩ := set_complete' (x := id) hs1 ht.symm
      exact ⟨e2, by simp only [type_assign, hop, h1, h2], hs2⟩
  | wt_Ebinop op a1 a2 targ1 targ2 tres hop ha1 ha2 =>
      obtain ⟨e1, h1, hs1⟩ := type_expr_complete ha1 e hs
      obtain ⟨e2, h2, hs2⟩ := type_expr_complete ha2 e1 hs1
      obtain ⟨e3, h3, hs3⟩ := set_complete' (x := id) hs2 ht.symm
      exact ⟨e3, by simp only [type_assign, hop, h1, h2, h3], hs3⟩
  | wt_Eload chunk a1 ha =>
      obtain ⟨e1, h1, hs1⟩ := type_expr_complete ha e hs
      obtain ⟨e2, h2, hs2⟩ := set_complete' (x := id) hs1 (ty := type_of_chunk chunk) ht.symm
      exact ⟨e2, by simp only [type_assign, h1, h2], hs2⟩

theorem opt_set_complete {optid ty} (h : wt_opt_assign env optid ty) (e : S.typenv)
    (hs : S.satisf env e) : ∃ e', opt_set e optid (proj_xtype ty) = OK e' ∧ S.satisf env e' := by
  cases optid with
  | none => exact ⟨e, rfl, hs⟩
  | some id => exact set_complete' hs h.symm

theorem type_stmt_complete {tret s} (hwt : wt_stmt env tret s) :
    ∀ e, S.satisf env e → ∃ e', type_stmt tret e s = OK e' ∧ S.satisf env e' := by
  induction hwt with
  | wt_Sskip | wt_Sexit | wt_Sreturn_none | wt_Sgoto => intro e hs; exact ⟨e, rfl, hs⟩
  | wt_Sassign id a ha => intro e hs; exact type_assign_complete ha rfl e hs
  | wt_Sstore chunk a1 a2 h1 h2 =>
      intro e hs
      obtain ⟨e1, k1, hs1⟩ := type_expr_complete h1 e hs
      obtain ⟨e2, k2, hs2⟩ := type_expr_complete h2 e1 hs1
      exact ⟨e2, by simp only [type_stmt, k1, k2], hs2⟩
  | wt_Scall optid sg a1 al h1 hl ho =>
      intro e hs
      obtain ⟨e1, k1, hs1⟩ := type_expr_complete h1 e hs
      obtain ⟨e2, k2, hs2⟩ := type_exprlist_complete hl e1 hs1
      obtain ⟨e3, k3, hs3⟩ := opt_set_complete ho e2 hs2
      exact ⟨e3, by simp only [type_stmt, k1, k2]; exact k3, hs3⟩
  | wt_Stailcall sg a1 al h1 hl hres =>
      intro e hs
      obtain ⟨e1, k1, hs1⟩ := type_expr_complete h1 e hs
      obtain ⟨e2, k2, hs2⟩ := type_exprlist_complete hl e1 hs1
      exact ⟨e2, by simp only [type_stmt, hres, k1, k2, ite_true], hs2⟩
  | wt_Sbuiltin optid ef al hl ho =>
      intro e hs
      obtain ⟨e1, k1, hs1⟩ := type_exprlist_complete hl e hs
      obtain ⟨e2, k2, hs2⟩ := opt_set_complete ho e1 hs1
      exact ⟨e2, by simp only [type_stmt, k1]; exact k2, hs2⟩
  | wt_Sseq s1 s2 _ _ ih1 ih2 =>
      intro e hs
      obtain ⟨e1, k1, hs1⟩ := ih1 e hs
      obtain ⟨e2, k2, hs2⟩ := ih2 e1 hs1
      exact ⟨e2, by simp only [type_stmt, k1, k2], hs2⟩
  | wt_Sifthenelse a s1 s2 ha _ _ ih1 ih2 =>
      intro e hs
      obtain ⟨e0, k0, hs0⟩ := type_expr_complete ha e hs
      obtain ⟨e1, k1, hs1⟩ := ih1 e0 hs0
      obtain ⟨e2, k2, hs2⟩ := ih2 e1 hs1
      exact ⟨e2, by simp only [type_stmt, k0, k1, k2], hs2⟩
  | wt_Sloop s1 _ ih => intro e hs; exact ih e hs
  | wt_Sblock s1 _ ih => intro e hs; exact ih e hs
  | wt_Slabel l s1 _ ih => intro e hs; exact ih e hs
  | wt_Sswitch sz a tbl dfl ha => intro e hs; exact type_expr_complete ha e hs
  | wt_Sreturn_some a ha => intro e hs; exact type_expr_complete ha e hs

/-- `type_function` succeeds on every function that is well typed under some
environment. -/
theorem type_function_complete {f : function}
    (hp : List.map env f.fn_params = proj_sig_args f.fn_sig)
    (hb : wt_stmt env f.fn_sig.sig_res f.fn_body) : ∃ env', type_function f = OK env' := by
  obtain ⟨e1, h1, hs1⟩ := UniSolver.set_list_complete RTLtypes.algebra env f.fn_params
    (proj_sig_args f.fn_sig) (UniSolver.initial RTLtypes.algebra)
    (UniSolver.satisf_initial RTLtypes.algebra env) hp
  obtain ⟨e2, h2, hs2⟩ := type_stmt_complete hb e1 hs1
  obtain ⟨te, h3⟩ := UniSolver.solve_complete RTLtypes.algebra env e2 hs2
  refine ⟨te, ?_⟩
  unfold type_function
  have h1' : S.set_list S.initial f.fn_params (proj_sig_args f.fn_sig) = OK e1 := h1
  have h3' : S.solve e2 = OK te := h3
  simp only [h1', h2, h3']; rfl

end CompCert4Lean.Backend.Cminortyping
