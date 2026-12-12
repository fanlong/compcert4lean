import CompCert4Lean.Backend.RTLgen
import CompCert4Lean.Backend.SelectionSupportedOps

/-!
# RTLgen keeps operations and chunks supported

RTL generation emits one `Iop`/`Iload`/`Istore` per CminorSel operation, load
and store, with the same operation and chunk, plus `Omove`s. So a CminorSel
program satisfying `SelectionSupportedOps.stmtOK` becomes an RTL program
satisfying `RTLSupportedOps.NoUnsupportedOps`.

The proof is a state invariant of RTLgen's monad: every instruction in the code
under construction is supported (`CodeOK`), and each monadic step keeps it
(`Pres`).
-/

namespace CompCert4Lean.Backend.RTLgenSupportedOps

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.RTLgen
open CompCert4Lean.Backend.RTLSupportedOps
open CompCert4Lean.Backend.SelectionSupportedOps
open CompCert4Lean.X86.Op

def CodeOK (c : CompCert4Lean.Backend.RTL.code) : Prop :=
  ∀ pc i, PTree.get pc c = some i → instrOK i = true

/-- A monadic step keeps every instruction of the code supported. -/
def Pres {A : Type} (m : mon A) : Prop :=
  ∀ s a s' hi, CodeOK s.st_code → m s = .OK a s' hi → CodeOK s'.st_code

theorem codeOK_set {c : CompCert4Lean.Backend.RTL.code} (hc : CodeOK c) (n : positive)
    (i : CompCert4Lean.Backend.RTL.instruction) (hi : instrOK i = true) :
    CodeOK (PTree.set n i c) := by
  intro pc j h
  rw [show PTree.get pc (PTree.set n i c) = _ from PTree.gsspec_proof pc n i c] at h
  split at h
  · cases h; exact hi
  · exact hc pc j h

theorem pres_ret {A : Type} (x : A) : Pres (ret x) := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_error {A : Type} (msg) : Pres (error msg : mon A) := by
  intro s a s' hi hc h
  cases h

theorem pres_bind {A B : Type} {m : mon A} {g : A → mon B} (hm : Pres m)
    (hg : ∀ a, Pres (g a)) : Pres (RTLgen.bind m g) := by
  intro s b s'' hi hc h
  simp only [RTLgen.bind] at h
  split at h
  · cases h
  · rename_i a s' h1 hms
    split at h
    · cases h
    · rename_i b' s2 h2 hgs
      cases h
      exact hg a _ _ _ _ (hm _ _ _ _ hc hms) hgs

theorem pres_handle_error {A : Type} {m g : mon A} (hm : Pres m) (hg : Pres g) :
    Pres (handle_error m g) := by
  intro s b s' hi hc h
  simp only [handle_error] at h
  split at h
  · rename_i a s2 h2 hms
    cases h
    exact hm _ _ _ _ hc hms
  · exact hg _ _ _ _ hc h

theorem pres_new_reg : Pres new_reg := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_reserve_instr : Pres reserve_instr := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_add_instr (i : CompCert4Lean.Backend.RTL.instruction) (hi : instrOK i = true) :
    Pres (add_instr i) := by
  intro s a s' hs hc h
  cases h
  exact codeOK_set hc _ i hi

theorem pres_update_instr (n : positive) (i : CompCert4Lean.Backend.RTL.instruction)
    (hi : instrOK i = true) : Pres (update_instr n i) := by
  intro s a s' hs hc h
  unfold update_instr at h
  rcases hp : CompCert4Lean.Lib.Coqlib.plt n s.st_nextnode with hlt | hn <;>
    rcases he : check_empty_node s n with hemp | hne <;> simp only [hp, he] at h <;> cases h
  exact codeOK_set hc _ i hi

theorem pres_find_var (map : mapping) (name : ident) : Pres (find_var map name) := by
  unfold find_var
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_find_letvar (map : mapping) (idx : Nat) : Pres (find_letvar map idx) := by
  unfold find_letvar
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_alloc_reg (map : mapping) (a : CminorSel.expr) : Pres (alloc_reg map a) := by
  unfold alloc_reg
  split
  · exact pres_find_var _ _
  · exact pres_find_letvar _ _
  · exact pres_new_reg

theorem pres_alloc_regs (map : mapping) : ∀ al, Pres (alloc_regs map al)
  | .Enil => pres_ret _
  | .Econs a bl => by
      unfold alloc_regs
      exact pres_bind (pres_alloc_reg map a) fun _ =>
        pres_bind (pres_alloc_regs map bl) fun _ => pres_ret _

theorem pres_alloc_optreg (map : mapping) (o : Option ident) : Pres (alloc_optreg map o) := by
  cases o
  · exact pres_new_reg
  · exact pres_find_var _ _

theorem pres_add_move (rs rd : CompCert4Lean.Backend.Registers.reg) (nd : positive) :
    Pres (add_move rs rd nd) := by
  unfold add_move
  split
  · exact pres_ret _
  · exact pres_add_instr _ rfl

attribute [local simp] exprOK exprlistOK condexprOK

mutual
theorem pres_transl_expr : ∀ (map : mapping) (a : CminorSel.expr) rd nd, exprOK a = true →
    Pres (transl_expr map a rd nd)
  | map, .Evar v, rd, nd, _ => by
      unfold transl_expr
      exact pres_bind (pres_find_var _ _) fun _ => pres_add_move _ _ _
  | map, .Eop op al, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (by simpa [instrOK] using h.1)) fun _ =>
          pres_transl_exprlist _ _ _ _ h.2
  | map, .Eload chunk addr al, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (by simpa [instrOK] using h.1)) fun _ =>
          pres_transl_exprlist _ _ _ _ h.2
  | map, .Econdition a b c, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind (pres_transl_expr _ c _ _ h.2) fun _ =>
        pres_bind (pres_transl_expr _ b _ _ h.1.2) fun _ =>
          pres_transl_condexpr _ a _ _ h.1.1
  | map, .Elet b c, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind pres_new_reg fun _ =>
        pres_bind (pres_transl_expr _ c _ _ h.2) fun _ => pres_transl_expr _ b _ _ h.1
  | map, .Eletvar n, rd, nd, _ => by
      unfold transl_expr
      exact pres_bind (pres_find_letvar _ _) fun _ => pres_add_move _ _ _
  | map, .Ebuiltin ef al, rd, nd, h => by
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ rfl) fun _ => pres_transl_exprlist _ _ _ _ (by simpa using h)
  | map, .Eexternal id sg al, rd, nd, h => by
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ rfl) fun _ => pres_transl_exprlist _ _ _ _ (by simp at h; exact h.2)

theorem pres_transl_exprlist : ∀ (map : mapping) (al : exprlist) rl nd, exprlistOK al = true →
    Pres (transl_exprlist map al rl nd)
  | map, .Enil, [], nd, _ => by unfold transl_exprlist; exact pres_ret _
  | map, .Econs b bs, r :: rs, nd, h => by
      simp only [exprlistOK, Bool.and_eq_true] at h
      unfold transl_exprlist
      exact pres_bind (pres_transl_exprlist _ bs _ _ h.2) fun _ => pres_transl_expr _ b _ _ h.1
  | map, .Enil, _ :: _, nd, _ => by unfold transl_exprlist; exact pres_error _
  | map, .Econs _ _, [], nd, _ => by unfold transl_exprlist; exact pres_error _

theorem pres_transl_condexpr : ∀ (map : mapping) (a : condexpr) ntrue nfalse,
    condexprOK a = true → Pres (transl_condexpr map a ntrue nfalse)
  | map, .CEcond c al, nt, nf, h => by
      unfold transl_condexpr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ rfl) fun _ => pres_transl_exprlist _ _ _ _ (by simpa using h)
  | map, .CEcondition a b c, nt, nf, h => by
      simp only [condexprOK, Bool.and_eq_true] at h
      unfold transl_condexpr
      exact pres_bind (pres_transl_condexpr _ c _ _ h.2) fun _ =>
        pres_bind (pres_transl_condexpr _ b _ _ h.1.2) fun _ =>
          pres_transl_condexpr _ a _ _ h.1.1
  | map, .CElet b c, nt, nf, h => by
      simp only [condexprOK, Bool.and_eq_true] at h
      unfold transl_condexpr
      exact pres_bind pres_new_reg fun _ =>
        pres_bind (pres_transl_condexpr _ c _ _ h.2) fun _ => pres_transl_expr _ b _ _ h.1
end

theorem pres_transl_exit (nexits : List positive) (n : Nat) : Pres (transl_exit nexits n) := by
  unfold transl_exit
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_transl_jumptable (nexits : List positive) :
    ∀ tbl, Pres (transl_jumptable nexits tbl)
  | [] => pres_ret _
  | t :: tl => by
      exact pres_bind (pres_transl_exit _ _) fun _ =>
        pres_bind (pres_transl_jumptable nexits tl) fun _ => pres_ret _

theorem pres_transl_exitexpr : ∀ (map : mapping) (a : exitexpr) nexits, exitexprOK a = true →
    Pres (transl_exitexpr map a nexits)
  | map, .XEexit n, nexits, _ => by unfold transl_exitexpr; exact pres_transl_exit _ _
  | map, .XEjumptable a tbl, nexits, h => by
      unfold transl_exitexpr
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_transl_jumptable _ _) fun _ =>
          pres_bind (pres_add_instr _ rfl) fun _ =>
            pres_transl_expr _ _ _ _ (by simpa [exitexprOK] using h)
  | map, .XEcondition a b c, nexits, h => by
      simp only [exitexprOK, Bool.and_eq_true] at h
      unfold transl_exitexpr
      exact pres_bind (pres_transl_exitexpr _ c _ h.2) fun _ =>
        pres_bind (pres_transl_exitexpr _ b _ h.1.2) fun _ =>
          pres_transl_condexpr _ a _ _ h.1.1
  | map, .XElet a b, nexits, h => by
      simp only [exitexprOK, Bool.and_eq_true] at h
      unfold transl_exitexpr
      exact pres_bind pres_new_reg fun _ =>
        pres_bind (pres_transl_exitexpr _ b _ h.2) fun _ => pres_transl_expr _ a _ _ h.1

theorem pres_convert_builtin_res (map : mapping) (ty) (res : builtin_res ident) :
    Pres (convert_builtin_res map ty res) := by
  unfold convert_builtin_res
  split
  · exact pres_bind (pres_find_var _ _) fun _ => pres_ret _
  · split
    · exact pres_ret _
    · exact pres_bind pres_new_reg fun _ => pres_ret _
  · exact pres_error _

theorem params_of_builtin_arg_ok : ∀ (a : builtin_arg CminorSel.expr), baOK a = true →
    ∀ e ∈ params_of_builtin_arg a, exprOK e = true
  | .BA x, h, e, he => by simp_all [params_of_builtin_arg, baOK]
  | .BA_splitlong a b, h, e, he => by
      simp only [baOK, Bool.and_eq_true] at h
      simp only [params_of_builtin_arg, List.mem_append] at he
      rcases he with he | he
      · exact params_of_builtin_arg_ok a h.1 e he
      · exact params_of_builtin_arg_ok b h.2 e he
  | .BA_addptr a b, h, e, he => by
      simp only [baOK, Bool.and_eq_true] at h
      simp only [params_of_builtin_arg, List.mem_append] at he
      rcases he with he | he
      · exact params_of_builtin_arg_ok a h.1 e he
      · exact params_of_builtin_arg_ok b h.2 e he
  | .BA_int _, _, e, he | .BA_long _, _, e, he | .BA_float _, _, e, he
  | .BA_single _, _, e, he | .BA_loadstack _ _, _, e, he | .BA_addrstack _, _, e, he
  | .BA_loadglobal _ _ _, _, e, he | .BA_addrglobal _ _, _, e, he => by
      simp [params_of_builtin_arg] at he

theorem params_of_builtin_args_ok : ∀ (al : List (builtin_arg CminorSel.expr)),
    al.all baOK = true → ∀ e ∈ params_of_builtin_args al, exprOK e = true
  | [], _, e, he => by simp [params_of_builtin_args] at he
  | a :: rest, h, e, he => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at he
      rcases he with he | he
      · exact params_of_builtin_arg_ok a h.1 e he
      · exact params_of_builtin_args_ok rest h.2 e he

theorem exprlist_of_expr_list_ok : ∀ (l : List CminorSel.expr), (∀ e ∈ l, exprOK e = true) →
    exprlistOK (exprlist_of_expr_list l) = true
  | [], _ => by simp [exprlist_of_expr_list]
  | a :: rest, h => by
      have := exprlist_of_expr_list_ok rest (fun e he => h e (List.mem_cons_of_mem _ he))
      simp only [exprlist_of_expr_list, List.foldr_cons] at this ⊢
      simp [h a (List.mem_cons_self ..), this]

attribute [local simp] stmtOK calleeOK

theorem pres_transl_stmt : ∀ (map : mapping) (s : CminorSel.stmt) nd nexits ngoto nret rret,
    stmtOK s = true → Pres (transl_stmt map s nd nexits ngoto nret rret)
  | map, .Sskip, nd, nexits, ngoto, nret, rret, _ => by
      rw [transl_stmt]; exact pres_ret _
  | map, .Sassign v b, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]
      exact pres_bind (pres_find_var _ _) fun _ => pres_transl_expr _ _ _ _ (by simpa using h)
  | map, .Sstore chunk addr al b, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_alloc_reg _ _) fun _ =>
          pres_bind (pres_add_instr _ (by simpa [instrOK] using h.1.1)) fun _ =>
            pres_bind (pres_transl_expr _ _ _ _ h.2) fun _ =>
              pres_transl_exprlist _ _ _ _ h.1.2
  | map, .Scall optid sig (.inl b) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_alloc_regs _ _) fun _ =>
          pres_bind (pres_alloc_optreg _ _) fun _ =>
            pres_bind (pres_add_instr _ rfl) fun _ =>
              pres_bind (pres_transl_exprlist _ _ _ _ h.2) fun _ =>
                pres_transl_expr _ _ _ _ h.1
  | map, .Scall optid sig (.inr id) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_alloc_optreg _ _) fun _ =>
          pres_bind (pres_add_instr _ rfl) fun _ => pres_transl_exprlist _ _ _ _ h.2
  | map, .Stailcall sig (.inl b) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_alloc_regs _ _) fun _ =>
          pres_bind (pres_add_instr _ rfl) fun _ =>
            pres_bind (pres_transl_exprlist _ _ _ _ h.2) fun _ =>
              pres_transl_expr _ _ _ _ h.1
  | map, .Stailcall sig (.inr id) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ rfl) fun _ => pres_transl_exprlist _ _ _ _ h.2
  | map, .Sbuiltin result ef args, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_convert_builtin_res _ _ _) fun _ =>
          pres_bind (pres_add_instr _ rfl) fun _ =>
            pres_transl_exprlist _ _ _ _
              (exprlist_of_expr_list_ok _ (params_of_builtin_args_ok _ h))
  | map, .Sseq s1 s2, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_transl_stmt _ s2 _ _ _ _ _ h.2) fun _ =>
        pres_transl_stmt _ s1 _ _ _ _ _ h.1
  | map, .Sifthenelse c s1 s2, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      split
      · exact pres_bind (pres_transl_stmt _ s2 _ _ _ _ _ h.2) fun _ =>
          pres_bind (pres_transl_stmt _ s1 _ _ _ _ _ h.1.2) fun _ =>
            pres_transl_condexpr _ _ _ _ h.1.1
      · exact pres_bind (pres_transl_stmt _ s1 _ _ _ _ _ h.1.2) fun _ =>
          pres_bind (pres_transl_stmt _ s2 _ _ _ _ _ h.2) fun _ =>
            pres_transl_condexpr _ _ _ _ h.1.1
  | map, .Sloop body, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]
      exact pres_bind pres_reserve_instr fun _ =>
        pres_bind (pres_transl_stmt _ body _ _ _ _ _ (by simpa using h)) fun _ =>
          pres_bind (pres_update_instr _ _ rfl) fun _ => pres_add_instr _ rfl
  | map, .Sblock body, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]
      exact pres_transl_stmt _ body _ _ _ _ _ (by simpa using h)
  | map, .Sexit n, nd, nexits, ngoto, nret, rret, _ => by
      rw [transl_stmt]; exact pres_transl_exit _ _
  | map, .Sswitch a, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]; exact pres_transl_exitexpr _ _ _ (by simpa using h)
  | map, .Sreturn opta, nd, nexits, ngoto, nret, rret, h => by
      unfold transl_stmt
      split
      all_goals first
        | exact pres_ret _
        | exact pres_error _
        | exact pres_transl_expr _ _ _ _ (by simpa using h)
  | map, .Slabel lbl body, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]
      refine pres_bind (pres_transl_stmt _ body _ _ _ _ _ (by simpa using h)) fun _ => ?_
      split
      · exact pres_error _
      · exact pres_bind (pres_handle_error (pres_update_instr _ _ rfl) (pres_error _))
          fun _ => pres_ret _
  | map, .Sgoto lbl, nd, nexits, ngoto, nret, rret, _ => by
      rw [transl_stmt]
      split
      · exact pres_error _
      · exact pres_ret _

theorem pres_reserve_labels : ∀ (s : CminorSel.stmt) lm, Pres (reserve_labels s lm)
  | .Sseq s1 s2, lm | .Sifthenelse _ s1 s2, lm => by
      rw [reserve_labels]
      exact pres_bind (pres_reserve_labels s2 lm) fun _ => pres_reserve_labels s1 _
  | .Sloop s1, lm | .Sblock s1, lm => by
      rw [reserve_labels]; exact pres_reserve_labels s1 lm
  | .Slabel lbl s1, lm => by
      rw [reserve_labels]
      exact pres_bind (pres_reserve_labels s1 lm) fun _ => by
        unfold alloc_label
        exact pres_bind pres_reserve_instr fun _ => pres_ret _
  | .Sskip, lm | .Sassign .., lm | .Sstore .., lm | .Scall .., lm | .Stailcall .., lm
  | .Sbuiltin .., lm | .Sexit .., lm | .Sswitch .., lm | .Sreturn .., lm | .Sgoto .., lm => by
      unfold reserve_labels; exact pres_ret _

theorem pres_add_vars (map : mapping) : ∀ l, Pres (add_vars map l)
  | [] => pres_ret _
  | n :: nl => by
      unfold add_vars
      exact pres_bind (pres_add_vars map nl) fun _ =>
        pres_bind (by unfold add_var; exact pres_bind pres_new_reg fun _ => pres_ret _)
          fun _ => pres_ret _

theorem pres_transl_fun (f : CminorSel.function) (h : stmtOK f.fn_body = true) :
    Pres (transl_fun f) := by
  unfold transl_fun
  exact pres_bind (pres_reserve_labels _ _) fun _ =>
    pres_bind (pres_add_vars _ _) fun _ =>
      pres_bind (pres_add_vars _ _) fun _ =>
        pres_bind pres_new_reg fun _ =>
          pres_bind (pres_add_instr _ rfl) fun _ =>
            pres_bind (pres_transl_stmt _ _ _ _ _ _ _ h) fun _ => pres_ret _

theorem transl_function_ok (f : CminorSel.function) (f' : CompCert4Lean.Backend.RTL.function)
    (hf : stmtOK f.fn_body = true) (h : transl_function f = .OK f') : NoUnsupportedOps f' := by
  unfold transl_function at h
  split at h
  · cases h
  · rename_i x s hi hfun
    cases h
    exact pres_transl_fun f hf init_state _ s hi
      (fun pc i h => by simp [init_state, show PTree.get pc (PTree.empty _) = none from
        PTree.gempty _ pc] at h) hfun

/-- RTL generation turns a supported CminorSel program into a supported RTL
program. -/
theorem transl_program_ok (p : CminorSel.program) (p' : CompCert4Lean.Backend.RTL.program)
    (hp : CminorSelProgramOK p) (h : transl_program p = .OK p') : NoUnsupportedOpsProgram p' := by
  intro i fd hm
  cases fd with
  | External _ => trivial
  | Internal f' =>
      obtain ⟨f, hin, hf⟩ := transform_partial_program_internal _ p p' h i f' hm
      exact transl_function_ok f f' (hp i f hin) hf

/-- Selection followed by RTL generation yields a supported RTL program from a
Cminor program with no `Many32`/`Many64` chunk. -/
theorem sel_transl_program_ok
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
    [CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : CompCert4Lean.Backend.Selection.SelectionOracle)
    (p : CompCert4Lean.Backend.Cminor.program) (p1 : CminorSel.program)
    (p2 : CompCert4Lean.Backend.RTL.program) (hp : CminorProgramOK p)
    (h1 : CompCert4Lean.Backend.Selection.sel_program cfg oracle p = .OK p1)
    (h2 : transl_program p1 = .OK p2) : NoUnsupportedOpsProgram p2 :=
  transl_program_ok p1 p2 (sel_program_ok cfg oracle p p1 hp h1) h2

end CompCert4Lean.Backend.RTLgenSupportedOps
