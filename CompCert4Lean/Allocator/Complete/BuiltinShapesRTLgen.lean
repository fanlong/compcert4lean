import CompCert4Lean.Backend.RTLgenSupportedOps
import CompCert4Lean.Allocator.Complete.BuiltinShapesPasses

/-!
# RTLgen produces ready builtin shapes

RTLgen emits an `Ibuiltin` for each CminorSel `Sbuiltin`, with the operand
leaves replaced by fresh registers (`convert_builtin_args`) and the result
converted by `convert_builtin_res`, and one for each `Ebuiltin`, which
`SelectionSupportedOps.exprOK` excludes. Neither conversion changes a shape.
So if every `Sbuiltin` of a CminorSel function is ready (`selStmtReady`), so
is every builtin of the RTL function.

The proof reuses the state invariant of `RTLgenSupportedOps`, with "every
builtin of the code is ready" as the invariant.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinShapesRTLgen

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.RTLgen
open CompCert4Lean.Backend.SelectionSupportedOps
open CompCert4Lean.Backend.RTLgenSupportedOps (params_of_builtin_args_ok exprlist_of_expr_list_ok)
open CompCert4Lean.Allocator.Complete.BridgeAllocation
open CompCert4Lean.Allocator.Complete.BuiltinReadiness
open CompCert4Lean.Allocator.Complete.BuiltinShapesPasses

/-! ## Shapes survive RTLgen's conversions -/

/-- The result `convert_builtin_res` produces, up to its register. -/
def resShape (ty : xtype) : builtin_res ident → builtin_res Reg
  | .BR id => .BR id
  | .BR_none => if ty = .Xvoid then .BR_none else .BR .xH
  | .BR_splitlong a b => .BR_splitlong a b

/-- A CminorSel builtin is ready if its RTL image is. -/
def selReady (v : Bool) (ef : external_function) (args : List (builtin_arg CminorSel.expr))
    (res : builtin_res ident) : Bool :=
  ShapeReady v ef args (resShape (ef_sig ef).sig_res res) && SigReady ef

/-- Every builtin of a CminorSel statement is ready. -/
def selStmtReady (v : Bool) : CminorSel.stmt → Bool
  | .Sbuiltin res ef args => selReady v ef args res
  | .Sseq a b | .Sifthenelse _ a b => selStmtReady v a && selStmtReady v b
  | .Sloop a | .Sblock a | .Slabel _ a => selStmtReady v a
  | _ => true

/-- The shape of an operand: its leaves erased. -/
abbrev skel {A : Type} (a : builtin_arg A) : builtin_arg Unit := map_builtin_arg (fun _ => ()) a

theorem shapeOK_skel {A : Type} (c : builtin_arg_constraint) (a : builtin_arg A) :
    shapeOK c (skel a) = shapeOK c a := by
  cases c <;> cases a <;> try rfl
  all_goals
    rename_i a1 a2
    cases a1 <;> cases a2 <;> rfl

theorem isBA_skel {A : Type} (a : builtin_arg A) : isBA (skel a) = isBA a := by
  cases a <;> rfl

theorem convert_arg {A : Type} : ∀ (a : builtin_arg CminorSel.expr) (rl : List A),
    (params_of_builtin_arg a).length ≤ rl.length →
    skel (convert_builtin_arg a rl).1 = skel a ∧
      (convert_builtin_arg a rl).2.length = rl.length - (params_of_builtin_arg a).length
  | .BA _, r :: rs, _ => ⟨rfl, by simp [convert_builtin_arg, params_of_builtin_arg]⟩
  | .BA _, [], h => by simp [params_of_builtin_arg] at h
  | .BA_splitlong hi lo, rl, h | .BA_addptr hi lo, rl, h => by
      simp only [params_of_builtin_arg, List.length_append] at h
      obtain ⟨s1, h1⟩ := convert_arg hi rl (by omega)
      obtain ⟨s2, h2⟩ := convert_arg lo (convert_builtin_arg hi rl).2 (by rw [h1]; omega)
      refine ⟨?_, ?_⟩
      · simp only [skel] at s1 s2
        simp only [skel, convert_builtin_arg, map_builtin_arg]
        rw [s1, s2]
      · simp only [convert_builtin_arg, h2, h1, params_of_builtin_arg, List.length_append]
        omega
  | .BA_int _, rl, _ | .BA_long _, rl, _ | .BA_float _, rl, _ | .BA_single _, rl, _
  | .BA_loadstack _ _, rl, _ | .BA_addrstack _, rl, _ | .BA_loadglobal _ _ _, rl, _
  | .BA_addrglobal _ _, rl, _ => ⟨rfl, by simp [convert_builtin_arg, params_of_builtin_arg]⟩

theorem convert_args {A : Type} (cl : List builtin_arg_constraint) :
    ∀ (al : List (builtin_arg CminorSel.expr)) (rl : List A),
    (params_of_builtin_args al).length ≤ rl.length →
    shapesOK cl (convert_builtin_args al rl) = shapesOK cl al ∧
      (convert_builtin_args al rl).all isBA = al.all isBA ∧
      (convert_builtin_args al rl).length = al.length
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | a :: al, rl, h => by
      simp only [params_of_builtin_args, List.foldr_cons, List.length_append] at h
      obtain ⟨k, hd⟩ := convert_arg a rl (by omega)
      have ih := convert_args cl.tail al (convert_builtin_arg a rl).2
        (by rw [hd]; simp only [params_of_builtin_args]; omega)
      have k1 : ∀ c, shapeOK c (convert_builtin_arg a rl).1 = shapeOK c a := fun c => by
        rw [← shapeOK_skel, k, shapeOK_skel]
      have k2 : isBA (convert_builtin_arg a rl).1 = isBA a := by
        rw [← isBA_skel, k, isBA_skel]
      simp only [convert_builtin_args, shapesOK, List.all_cons, List.length_cons, k1, k2,
        ih.1, ih.2.1, ih.2.2]
      exact ⟨trivial, trivial, trivial⟩

theorem convert_args_shape (v : Bool) (ef : external_function)
    (al : List (builtin_arg CminorSel.expr)) (rl : List Reg) (r : builtin_res Reg)
    (h : (params_of_builtin_args al).length ≤ rl.length) :
    ShapeReady v ef (convert_builtin_args al rl) r = ShapeReady v ef al r := by
  have k := fun cl => convert_args cl al rl h
  have hl := (k []).2.2
  have e : (convert_builtin_args al rl).isEmpty = al.isEmpty := by
    revert hl
    generalize convert_builtin_args al rl = cl'
    intro hl
    cases al <;> cases cl' <;> simp_all
  cases ef <;> simp only [ShapeReady, inlineShape, (k _).1, (k []).2.1, hl, e]

/-- `ShapeReady` sees a result only through its form. -/
def resForm : builtin_res Reg → Nat
  | .BR _ => 0
  | .BR_none => 1
  | .BR_splitlong _ _ => 2

theorem shape_res {v : Bool} {ef : external_function} {al : List (builtin_arg CminorSel.expr)}
    {r r' : builtin_res Reg} (h : resForm r = resForm r') :
    ShapeReady v ef al r = ShapeReady v ef al r' := by
  cases r <;> cases r' <;> simp [resForm] at h <;>
    cases ef <;> simp [ShapeReady, inlineShape, simpleRes, isBR, isNone]

/-! ## The state invariant -/

variable {v : Bool}

theorem nb : ∀ {v : Bool} (i : CompCert4Lean.Backend.RTL.instruction),
    (∀ ef args res s, i ≠ .Ibuiltin ef args res s) → BuiltinIn (Ready v) i :=
  fun _ h ef args res s he => absurd he (h ef args res s)

def CodeOK (v : Bool) (c : CompCert4Lean.Backend.RTL.code) : Prop :=
  ∀ pc i, PTree.get pc c = some i → BuiltinIn (Ready v) i

/-- A monadic step keeps every instruction of the code supported. -/
def Pres (v : Bool) {A : Type} (m : mon A) : Prop :=
  ∀ s a s' hi, CodeOK v s.st_code → m s = .OK a s' hi → CodeOK v s'.st_code

theorem codeOK_set {c : CompCert4Lean.Backend.RTL.code} (hc : CodeOK v c) (n : positive)
    (i : CompCert4Lean.Backend.RTL.instruction) (hi : BuiltinIn (Ready v) i) :
    CodeOK v (PTree.set n i c) := by
  intro pc j h
  rw [show PTree.get pc (PTree.set n i c) = _ from PTree.gsspec_proof pc n i c] at h
  split at h
  · cases h; exact hi
  · exact hc pc j h

theorem pres_ret {A : Type} (x : A) : Pres v (ret x) := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_error {A : Type} (msg) : Pres v (error msg : mon A) := by
  intro s a s' hi hc h
  cases h

theorem pres_bind {A B : Type} {m : mon A} {g : A → mon B} (hm : Pres v m)
    (hg : ∀ a, Pres v (g a)) : Pres v (RTLgen.bind m g) := by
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

theorem pres_handle_error {A : Type} {m g : mon A} (hm : Pres v m) (hg : Pres v g) :
    Pres v (handle_error m g) := by
  intro s b s' hi hc h
  simp only [handle_error] at h
  split at h
  · rename_i a s2 h2 hms
    cases h
    exact hm _ _ _ _ hc hms
  · exact hg _ _ _ _ hc h

theorem pres_new_reg : Pres v new_reg := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_reserve_instr : Pres v reserve_instr := by
  intro s a s' hi hc h
  cases h; exact hc

theorem pres_add_instr (i : CompCert4Lean.Backend.RTL.instruction) (hi : BuiltinIn (Ready v) i) :
    Pres v (add_instr i) := by
  intro s a s' hs hc h
  cases h
  exact codeOK_set hc _ i hi

theorem pres_update_instr (n : positive) (i : CompCert4Lean.Backend.RTL.instruction)
    (hi : BuiltinIn (Ready v) i) : Pres v (update_instr n i) := by
  intro s a s' hs hc h
  unfold update_instr at h
  rcases hp : CompCert4Lean.Lib.Coqlib.plt n s.st_nextnode with hlt | hn <;>
    rcases he : check_empty_node s n with hemp | hne <;> simp only [hp, he] at h <;> cases h
  exact codeOK_set hc _ i hi

theorem pres_find_var (map : mapping) (name : ident) : Pres v (find_var map name) := by
  unfold find_var
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_find_letvar (map : mapping) (idx : Nat) : Pres v (find_letvar map idx) := by
  unfold find_letvar
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_alloc_reg (map : mapping) (a : CminorSel.expr) : Pres v (alloc_reg map a) := by
  unfold alloc_reg
  split
  · exact pres_find_var _ _
  · exact pres_find_letvar _ _
  · exact pres_new_reg

theorem pres_alloc_regs (map : mapping) : ∀ al, Pres v (alloc_regs map al)
  | .Enil => pres_ret _
  | .Econs a bl => by
      unfold alloc_regs
      exact pres_bind (pres_alloc_reg map a) fun _ =>
        pres_bind (pres_alloc_regs map bl) fun _ => pres_ret _

theorem pres_alloc_optreg (map : mapping) (o : Option ident) : Pres v (alloc_optreg map o) := by
  cases o
  · exact pres_new_reg
  · exact pres_find_var _ _

theorem pres_add_move (rs rd : CompCert4Lean.Backend.Registers.reg) (nd : positive) :
    Pres v (add_move rs rd nd) := by
  unfold add_move
  split
  · exact pres_ret _
  · exact pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)

attribute [local simp] exprOK exprlistOK condexprOK

mutual
theorem pres_transl_expr : ∀ (map : mapping) (a : CminorSel.expr) rd nd, exprOK a = true →
    Pres v (transl_expr map a rd nd)
  | map, .Evar v, rd, nd, _ => by
      unfold transl_expr
      exact pres_bind (pres_find_var _ _) fun _ => pres_add_move _ _ _
  | map, .Eop op al, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
          pres_transl_exprlist _ _ _ _ h.2
  | map, .Eload chunk addr al, rd, nd, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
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
  | map, .Ebuiltin ef al, rd, nd, h => by simp [exprOK] at h
  | map, .Eexternal id sg al, rd, nd, h => by
      unfold transl_expr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
          pres_transl_exprlist _ _ _ _ (by simp [exprOK] at h; exact h.2)

theorem pres_transl_exprlist : ∀ (map : mapping) (al : exprlist) rl nd, exprlistOK al = true →
    Pres v (transl_exprlist map al rl nd)
  | map, .Enil, [], nd, _ => by unfold transl_exprlist; exact pres_ret _
  | map, .Econs b bs, r :: rs, nd, h => by
      simp only [exprlistOK, Bool.and_eq_true] at h
      unfold transl_exprlist
      exact pres_bind (pres_transl_exprlist _ bs _ _ h.2) fun _ => pres_transl_expr _ b _ _ h.1
  | map, .Enil, _ :: _, nd, _ => by unfold transl_exprlist; exact pres_error _
  | map, .Econs _ _, [], nd, _ => by unfold transl_exprlist; exact pres_error _

theorem pres_transl_condexpr : ∀ (map : mapping) (a : condexpr) ntrue nfalse,
    condexprOK a = true → Pres v (transl_condexpr map a ntrue nfalse)
  | map, .CEcond c al, nt, nf, h => by
      unfold transl_condexpr
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ => pres_transl_exprlist _ _ _ _ (by simpa using h)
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

theorem pres_transl_exit (nexits : List positive) (n : Nat) : Pres v (transl_exit nexits n) := by
  unfold transl_exit
  split
  · exact pres_error _
  · exact pres_ret _

theorem pres_transl_jumptable (nexits : List positive) :
    ∀ tbl, Pres v (transl_jumptable nexits tbl)
  | [] => pres_ret _
  | t :: tl => by
      exact pres_bind (pres_transl_exit _ _) fun _ =>
        pres_bind (pres_transl_jumptable nexits tl) fun _ => pres_ret _

theorem pres_transl_exitexpr : ∀ (map : mapping) (a : exitexpr) nexits, exitexprOK a = true →
    Pres v (transl_exitexpr map a nexits)
  | map, .XEexit n, nexits, _ => by unfold transl_exitexpr; exact pres_transl_exit _ _
  | map, .XEjumptable a tbl, nexits, h => by
      unfold transl_exitexpr
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_transl_jumptable _ _) fun _ =>
          pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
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
    Pres v (convert_builtin_res map ty res) := by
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

/-- `stmtOK` and `selStmtReady` together, by the same recursion as `transl_stmt`. -/
def stmtR (v : Bool) : CminorSel.stmt → Bool
  | .Sbuiltin r ef args => args.all baOK && selReady v ef args r
  | .Sseq a b => stmtR v a && stmtR v b
  | .Sifthenelse c a b => condexprOK c && stmtR v a && stmtR v b
  | .Sloop a | .Sblock a | .Slabel _ a => stmtR v a
  | s => stmtOK s

theorem stmtR_of : ∀ (s : CminorSel.stmt), stmtOK s = true → selStmtReady v s = true →
    stmtR v s = true
  | .Sbuiltin r ef args, h1, h2 => by simp_all [stmtR, selStmtReady]
  | .Sseq a b, h1, h2 => by
      simp only [stmtOK, selStmtReady, stmtR, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨stmtR_of a h1.1 h2.1, stmtR_of b h1.2 h2.2⟩
  | .Sifthenelse c a b, h1, h2 => by
      simp only [stmtOK, selStmtReady, stmtR, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1.1, stmtR_of a h1.1.2 h2.1⟩, stmtR_of b h1.2 h2.2⟩
  | .Sloop a, h1, h2 | .Sblock a, h1, h2 | .Slabel _ a, h1, h2 => by
      simp only [stmtOK, selStmtReady, stmtR] at h1 h2 ⊢
      exact stmtR_of a h1 h2
  | .Sskip, h1, _ | .Sassign .., h1, _ | .Sstore .., h1, _ | .Scall .., h1, _
  | .Stailcall .., h1, _ | .Sexit _, h1, _ | .Sswitch _, h1, _ | .Sreturn _, h1, _
  | .Sgoto _, h1, _ => by simpa [stmtR] using h1

attribute [local simp] stmtR

theorem pres_bind_post {A B : Type} {m : mon A} {g : A → mon B} (P : A → Prop) (hm : Pres v m)
    (hp : ∀ s a s' hi, m s = .OK a s' hi → P a)
    (hg : ∀ a, P a → Pres v (g a)) : Pres v (RTLgen.bind m g) := by
  intro s b s'' hi hc h
  simp only [RTLgen.bind] at h
  split at h
  · cases h
  · rename_i a s' h1 hms
    split at h
    · cases h
    · rename_i b' s2 h2 hgs
      cases h
      exact hg a (hp _ _ _ _ hms) _ _ _ _ (hm _ _ _ _ hc hms) hgs

def elen : exprlist → Nat
  | .Enil => 0
  | .Econs _ l => elen l + 1

theorem elen_of_list (l : List CminorSel.expr) : elen (exprlist_of_expr_list l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [exprlist_of_expr_list, elen] at ih ⊢; exact ih

theorem alloc_reg_post (map : mapping) (a : CminorSel.expr) :
    ∀ s r s' hi, alloc_reg map a s = .OK r s' hi → True := fun _ _ _ _ _ => trivial

theorem alloc_regs_len (map : mapping) : ∀ (al : exprlist) s rl s' hi,
    alloc_regs map al s = .OK rl s' hi → rl.length = elen al
  | .Enil, s, rl, s', hi, h => by
      simp only [alloc_regs, ret] at h; cases h; rfl
  | .Econs a bl, s, rl, s', hi, h => by
      simp only [alloc_regs] at h
      change RTLgen.bind _ _ s = _ at h
      simp only [RTLgen.bind] at h
      split at h
      · cases h
      · rename_i r s1 h1 _
        split at h
        · cases h
        · rename_i b s2 h2 hgs
          change RTLgen.bind _ _ s1 = _ at hgs
          simp only [RTLgen.bind] at hgs
          split at hgs
          · cases hgs
          · rename_i rl' s3 h3 hal
            simp only [ret] at hgs
            cases hgs; cases h
            simp [elen, alloc_regs_len map bl _ _ _ _ hal]

theorem convert_res_form (map : mapping) (ty : xtype) (res : builtin_res ident) :
    ∀ s r s' hi, convert_builtin_res map ty res s = .OK r s' hi →
      resForm r = resForm (resShape ty res) := by
  intro s r s' hi h
  cases res with
  | BR id =>
      simp only [convert_builtin_res] at h
      change RTLgen.bind _ _ s = _ at h
      simp only [RTLgen.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hr; simp only [ret] at hr; cases hr; cases h; rfl
  | BR_none =>
      simp only [convert_builtin_res] at h
      by_cases hv : ty = .Xvoid
      · simp only [hv, ite_true, ret] at h; cases h; subst hv; rfl
      · simp only [hv, ite_false] at h
        change RTLgen.bind _ _ s = _ at h
        simp only [RTLgen.bind] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hr; simp only [ret] at hr; cases hr; cases h; simp [resShape, hv, resForm]
  | BR_splitlong _ _ =>
      simp only [convert_builtin_res, error] at h; cases h

theorem pres_transl_stmt : ∀ (map : mapping) (s : CminorSel.stmt) nd nexits ngoto nret rret,
    stmtR v s = true → Pres v (transl_stmt map s nd nexits ngoto nret rret)
  | map, .Sskip, nd, nexits, ngoto, nret, rret, _ => by
      rw [transl_stmt]; exact pres_ret _
  | map, .Sassign v b, nd, nexits, ngoto, nret, rret, h => by
      rw [transl_stmt]
      exact pres_bind (pres_find_var _ _) fun _ => pres_transl_expr _ _ _ _ (by simpa using h)
  | map, .Sstore chunk addr al b, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_alloc_reg _ _) fun _ =>
          pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
            pres_bind (pres_transl_expr _ _ _ _ h.2) fun _ =>
              pres_transl_exprlist _ _ _ _ h.1.2
  | map, .Scall optid sig (.inl b) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_alloc_regs _ _) fun _ =>
          pres_bind (pres_alloc_optreg _ _) fun _ =>
            pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
              pres_bind (pres_transl_exprlist _ _ _ _ h.2) fun _ =>
                pres_transl_expr _ _ _ _ h.1
  | map, .Scall optid sig (.inr id) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_alloc_optreg _ _) fun _ =>
          pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ => pres_transl_exprlist _ _ _ _ h.2
  | map, .Stailcall sig (.inl b) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_reg _ _) fun _ =>
        pres_bind (pres_alloc_regs _ _) fun _ =>
          pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
            pres_bind (pres_transl_exprlist _ _ _ _ h.2) fun _ =>
              pres_transl_expr _ _ _ _ h.1
  | map, .Stailcall sig (.inr id) cl, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, calleeOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_alloc_regs _ _) fun _ =>
        pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ => pres_transl_exprlist _ _ _ _ h.2
  | map, .Sbuiltin result ef args, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, Bool.and_eq_true] at h
      obtain ⟨h, hr⟩ := h
      simp only [selReady, Bool.and_eq_true] at hr
      rw [transl_stmt]
      refine pres_bind_post _ (pres_alloc_regs _ _) (alloc_regs_len _ _) fun rargs hlen => ?_
      refine pres_bind_post _ (pres_convert_builtin_res _ _ _) (convert_res_form _ _ _)
        fun res' hform => ?_
      refine pres_bind (pres_add_instr _ ?_) fun _ =>
        pres_transl_exprlist _ _ _ _ (exprlist_of_expr_list_ok _ (params_of_builtin_args_ok _ h))
      intro ef' a' r' s' he
      cases he
      refine ⟨?_, hr.2⟩
      rw [convert_args_shape _ _ _ _ _ (by rw [hlen, elen_of_list]; omega), shape_res hform]
      exact hr.1
  | map, .Sseq s1 s2, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, Bool.and_eq_true] at h
      rw [transl_stmt]
      exact pres_bind (pres_transl_stmt _ s2 _ _ _ _ _ h.2) fun _ =>
        pres_transl_stmt _ s1 _ _ _ _ _ h.1
  | map, .Sifthenelse c s1 s2, nd, nexits, ngoto, nret, rret, h => by
      simp only [stmtR, stmtOK, Bool.and_eq_true] at h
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
          pres_bind (pres_update_instr _ _ (nb _ fun _ _ _ _ h => by cases h)) fun _ => pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)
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
      · exact pres_bind (pres_handle_error (pres_update_instr _ _ (nb _ fun _ _ _ _ h => by cases h)) (pres_error _))
          fun _ => pres_ret _
  | map, .Sgoto lbl, nd, nexits, ngoto, nret, rret, _ => by
      rw [transl_stmt]
      split
      · exact pres_error _
      · exact pres_ret _

theorem pres_reserve_labels : ∀ (s : CminorSel.stmt) lm, Pres v (reserve_labels s lm)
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

theorem pres_add_vars (map : mapping) : ∀ l, Pres v (add_vars map l)
  | [] => pres_ret _
  | n :: nl => by
      unfold add_vars
      exact pres_bind (pres_add_vars map nl) fun _ =>
        pres_bind (by unfold add_var; exact pres_bind pres_new_reg fun _ => pres_ret _)
          fun _ => pres_ret _

theorem pres_transl_fun (f : CminorSel.function) (h : stmtR v f.fn_body = true) :
    Pres v (transl_fun f) := by
  unfold transl_fun
  exact pres_bind (pres_reserve_labels _ _) fun _ =>
    pres_bind (pres_add_vars _ _) fun _ =>
      pres_bind (pres_add_vars _ _) fun _ =>
        pres_bind pres_new_reg fun _ =>
          pres_bind (pres_add_instr _ (nb _ fun _ _ _ _ h => by cases h)) fun _ =>
            pres_bind (pres_transl_stmt _ _ _ _ _ _ _ h) fun _ => pres_ret _


theorem transl_function_ready (f : CminorSel.function) (f' : CompCert4Lean.Backend.RTL.function)
    (hf : stmtOK f.fn_body = true)
    (hr : selStmtReady f.fn_sig.sig_cc.cc_vararg.isSome f.fn_body = true)
    (h : transl_function f = .OK f') : ShapesReady f' := by
  unfold transl_function at h
  split at h
  · cases h
  · rename_i x s hi hfun
    cases h
    rw [shapesReady_iff]
    exact pres_transl_fun f (stmtR_of _ hf hr) init_state _ s hi
      (fun pc i h => by simp [init_state, show PTree.get pc (PTree.empty _) = none from
        PTree.gempty _ pc] at h) hfun

/-- Every builtin of every internal function of a CminorSel program is ready. -/
def SelReadyProgram (p : CminorSel.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs →
    selStmtReady f.fn_sig.sig_cc.cc_vararg.isSome f.fn_body = true

/-- RTL generation turns a supported CminorSel program whose builtins are ready
into an RTL program whose builtins have ready shapes. -/
theorem transl_program_ready (p : CminorSel.program) (p' : CompCert4Lean.Backend.RTL.program)
    (hp : CminorSelProgramOK p) (hr : SelReadyProgram p) (h : transl_program p = .OK p') :
    ShapesReadyProgram p' := by
  intro i f' hm
  obtain ⟨f, hin, hf⟩ := transform_partial_program_internal _ p p' h i f' hm
  exact transl_function_ready f f' (hp i f hin) (hr i f hin) hf

end CompCert4Lean.Allocator.Complete.BuiltinShapesRTLgen