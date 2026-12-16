import CompCert4Lean.Backend.RTLtyping

/-!
# Completeness of RTL type inference

Port of the completeness section of upstream `backend/RTLtyping.v`:
if a function is well typed under some environment, `type_function`
succeeds.
-/

namespace CompCert4Lean.Backend.RTLtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Common.Unityping
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Conventions
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.X86.Op

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig

theorem S_set_complete' : S.set_complete := by
  intro te e x ty hs hx
  exact UniSolver.set_complete RTLtypes.algebra te e x ty hs hx

theorem S_set_list_complete' : S.set_list_complete := by
  intro te xs tys e hs hx
  exact UniSolver.set_list_complete RTLtypes.algebra te xs tys e hs hx

theorem S_move_complete' : S.move_complete := by
  intro te e r1 r2 hs hx
  exact UniSolver.move_complete RTLtypes.algebra te e r1 r2 hs hx

theorem S_solve_complete' : S.solve_complete := by
  intro te e hs
  exact UniSolver.solve_complete RTLtypes.algebra te e hs

theorem type_ros_complete (te : S.typassign) (ros : Sum reg ident) (e : S.typenv)
    (hs : S.satisf te e)
    (h : match ros with | .inl r => te r = Tptr | .inr _ => True) :
    ∃ e', type_ros e ros = OK e' ∧ S.satisf te e' := by
  cases ros with
  | inl r => exact S_set_complete' te e r Tptr hs h
  | inr _ => exact ⟨e, rfl, hs⟩

theorem check_successor_complete (f : function) (s : node)
    (h : valid_successor f s) : check_successor f s = OK () := by
  obtain ⟨i, hi⟩ := h
  simp [check_successor, hi]

theorem check_successors_complete (f : function) :
    ∀ (tbl : List node), (∀ s, s ∈ tbl → valid_successor f s) →
      check_successors f tbl = OK ()
  | [], _ => rfl
  | s :: rest, h => by
      simp only [check_successors,
        check_successor_complete f s (h s (List.mem_cons_self ..))]
      exact check_successors_complete f rest (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))

theorem type_expect_complete (e : S.typenv) (ty : typ) : type_expect e ty ty = OK e := by
  unfold type_expect
  split
  · rfl
  · rename_i hne _
    exact absurd rfl hne

theorem type_builtin_arg_complete (te : S.typassign) (a : builtin_arg reg) (e : S.typenv)
    (hs : S.satisf te e) :
    ∃ e', type_builtin_arg e a (type_of_builtin_arg te a) = OK e' ∧ S.satisf te e' := by
  cases a <;> simp only [type_builtin_arg, type_of_builtin_arg] <;> first
    | exact S_set_complete' te e _ _ hs rfl
    | exact ⟨e, type_expect_complete e _, hs⟩

theorem type_builtin_args_complete (te : S.typassign) :
    ∀ (al : List (builtin_arg reg)) (e : S.typenv), S.satisf te e →
      ∃ e', type_builtin_args e al (List.map (type_of_builtin_arg te) al) = OK e' ∧
        S.satisf te e'
  | [], e, hs => ⟨e, rfl, hs⟩
  | a :: al, e, hs => by
      obtain ⟨e1, h1, hs1⟩ := type_builtin_arg_complete te a e hs
      obtain ⟨e2, h2, hs2⟩ := type_builtin_args_complete te al e1 hs1
      exact ⟨e2, by simp [type_builtin_args, h1, h2], hs2⟩

theorem type_builtin_res_complete (te : S.typassign) (a : builtin_res reg) (e : S.typenv)
    (hs : S.satisf te e) :
    ∃ e', type_builtin_res e a (type_of_builtin_res te a) = OK e' ∧ S.satisf te e' := by
  cases a with
  | BR r => exact S_set_complete' te e r _ hs rfl
  | BR_none => exact ⟨e, by simp only [type_builtin_res, type_of_builtin_res]; exact type_expect_complete e _, hs⟩
  | BR_splitlong _ _ => exact ⟨e, by simp only [type_builtin_res, type_of_builtin_res]; exact type_expect_complete e _, hs⟩

theorem tailcall_is_possible_complete (cfg : Cfg) (sg : signature)
    (h : tailcall_possible cfg sg) : tailcall_is_possible cfg sg = true := by
  unfold tailcall_is_possible
  apply (CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.List.forallb_forall _ _).mpr
  intro l hl
  have := h l hl
  cases l with
  | R _ => rfl
  | S _ _ _ => exact this.elim

theorem type_instr_complete (cfg : Cfg) (f : function) (te : S.typassign) (e : S.typenv)
    (i : instruction) (hs : S.satisf te e) (hwt : wt_instr cfg f te i) :
    ∃ e', type_instr cfg f e i = OK e' ∧ S.satisf te e' := by
  cases hwt with
  | wt_Inop s hsucc =>
      exact ⟨e, by simp [type_instr, check_successor_complete f s hsucc], hs⟩
  | wt_Iopmove r1 r s hty hsucc =>
      obtain ⟨changed, e', hm, hs'⟩ := S_move_complete' te e r r1 hs hty
      exact ⟨e', by simp [type_instr, check_successor_complete f s hsucc, is_move, hm], hs'⟩
  | wt_Iop op args res s hop hargs hres hsucc =>
      obtain ⟨e1, h1, hs1⟩ := S_set_list_complete' te args _ e hs hargs
      obtain ⟨e2, h2, hs2⟩ := S_set_complete' te e1 res _ hs1 hres
      have hmv : is_move op = false := by
        cases op <;> simp_all [is_move]
      exact ⟨e2, by simp [type_instr, check_successor_complete f s hsucc, hmv, h1, h2], hs2⟩
  | wt_Iload chunk addr args dst s hargs hdst hsucc =>
      obtain ⟨e1, h1, hs1⟩ := S_set_list_complete' te args _ e hs hargs
      obtain ⟨e2, h2, hs2⟩ := S_set_complete' te e1 dst _ hs1 hdst
      exact ⟨e2, by simp [type_instr, check_successor_complete f s hsucc, h1, h2], hs2⟩
  | wt_Istore chunk addr args src s hargs hsrc hsucc =>
      obtain ⟨e1, h1, hs1⟩ := S_set_list_complete' te args _ e hs hargs
      obtain ⟨e2, h2, hs2⟩ := S_set_complete' te e1 src _ hs1 hsrc
      exact ⟨e2, by simp [type_instr, check_successor_complete f s hsucc, h1, h2], hs2⟩
  | wt_Icall sg ros args res s hros hargs hres hsucc =>
      obtain ⟨e1, h1, hs1⟩ := type_ros_complete te ros e hs hros
      obtain ⟨e2, h2, hs2⟩ := S_set_list_complete' te args _ e1 hs1 hargs
      obtain ⟨e3, h3, hs3⟩ := S_set_complete' te e2 res _ hs2 hres
      exact ⟨e3, by simp [type_instr, check_successor_complete f s hsucc, h1, h2, h3], hs3⟩
  | wt_Itailcall sg ros args hros hargs hres hposs =>
      obtain ⟨e1, h1, hs1⟩ := type_ros_complete te ros e hs hros
      obtain ⟨e2, h2, hs2⟩ := S_set_list_complete' te args _ e1 hs1 hargs
      exact ⟨e2, by
        simp [type_instr, h1, h2, hres, tailcall_is_possible_complete cfg sg hposs], hs2⟩
  | wt_Ibuiltin ef args res s hargs hres hsucc =>
      obtain ⟨e1, h1, hs1⟩ := type_builtin_args_complete te args e hs
      obtain ⟨e2, h2, hs2⟩ := type_builtin_res_complete te res e1 hs1
      obtain ⟨e3, h3, hs3⟩ := type_builtin_res_complete te res e hs
      rw [hres] at h2 h3
      cases ef
      all_goals first
        | (refine ⟨e3, ?_, hs3⟩
           simp [type_instr, check_successor_complete f s hsucc, h3]
           done)
        | (simp only at hargs
           rw [hargs] at h1
           refine ⟨e2, ?_, hs2⟩
           simp [type_instr, check_successor_complete f s hsucc, h1, h2])
  | wt_Icond cond args s1 s2 hargs hsucc1 hsucc2 =>
      obtain ⟨e1, h1, hs1⟩ := S_set_list_complete' te args _ e hs hargs
      exact ⟨e1, by
        simp [type_instr, check_successor_complete f s1 hsucc1,
          check_successor_complete f s2 hsucc2, h1], hs1⟩
  | wt_Ijumptable arg tbl harg hsucc hsize =>
      obtain ⟨e1, h1, hs1⟩ := S_set_complete' te e arg _ hs harg
      refine ⟨e1, ?_, hs1⟩
      simp only [type_instr, check_successors_complete f tbl hsucc, h1]
      split
      · rfl
      · rename_i hgt _
        simp only [ZArith.BinInt.Z.gt, ZArith.BinInt.Z.lt, ZArith.BinInt.Z.le] at hgt hsize
        omega
  | wt_Ireturn_none hres =>
      exact ⟨e, by simp [type_instr, hres], hs⟩
  | wt_Ireturn_some arg ty hres harg hty =>
      obtain ⟨e1, h1, hs1⟩ := S_set_complete' te e arg _ hs harg
      exact ⟨e1, by simp [type_instr, hres, h1], hs1⟩

theorem type_code_complete (cfg : Cfg) (f : function) (te : S.typassign) (e : S.typenv)
    (hwt : ∀ pc instr, PTree.get pc f.fn_code = some instr → wt_instr cfg f te instr)
    (hs : S.satisf te e) :
    ∃ e', type_code cfg f e = OK e' ∧ S.satisf te e' := by
  unfold type_code
  apply CompCert4Lean.Lib.Maps.PTree_Properties.fold_rec_proof
    (P := fun _ re => ∃ e', re = OK e' ∧ S.satisf te e')
  · intro _ _ _ _ h
    exact h
  · exact ⟨e, rfl, hs⟩
  · intro _ a k v _ hfinal ⟨e1, ha, hs1⟩
    subst ha
    obtain ⟨e2, h2, hs2⟩ := type_instr_complete cfg f te e1 v hs1 (hwt k v hfinal)
    exact ⟨e2, by simp [h2], hs2⟩

/-- Completeness of RTL type inference (upstream `type_function_complete`). -/
theorem type_function_complete (cfg : Cfg) (f : function) (env : regenv)
    (hwt : wt_function cfg f env) : ∃ env', type_function cfg f = OK env' := by
  obtain ⟨e1, h1, hs1⟩ := type_code_complete cfg f env S.initial hwt.wt_instrs
    (UniSolver.satisf_initial RTLtypes.algebra env)
  obtain ⟨e2, h2, hs2⟩ := S_set_list_complete' env f.fn_params _ e1 hs1 hwt.wt_params
  obtain ⟨te, h3⟩ := S_solve_complete' env e2 hs2
  have hnorep : check_params_norepet f.fn_params = OK () := by
    unfold check_params_norepet
    split
    · rfl
    · rename_i hbad _
      exact absurd hwt.wt_norepet hbad
  refine ⟨te, ?_⟩
  simp [type_function, h1, h2, h3, hnorep,
    check_successor_complete f f.fn_entrypoint hwt.wt_entrypoint]

end CompCert4Lean.Backend.RTLtyping
