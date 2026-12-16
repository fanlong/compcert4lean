import CompCert4Lean.Backend.RTLgen

/-!
# RTLgen succeeds on well-formed CminorSel

`RTLgen.transl_function` fails only at these sites:
* `find_var`: a variable outside the parameters and locals;
* `find_letvar`: an `Eletvar` index beyond the enclosing `Elet`s;
* `transl_exit`: an exit (or jumptable target) beyond the enclosing blocks;
* `Sreturn (some _)` in a function whose signature returns `void`;
* `convert_builtin_res`: a `BR_splitlong` builtin result;
* `Slabel` of a label missing from the reserved label map (impossible: the map
  reserves every label of the body), a label defined twice, a `goto` to an
  undefined label;
* `transl_exprlist`'s length check and `update_instr` (internal: never fail).

`FunReady f` collects the conditions on the source, and
`transl_function_succeeds` proves RTLgen succeeds under it.
-/

namespace CompCert4Lean.Backend.RTLgenSucceeds

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLgen

/-! ## Monad results -/

/-- `m` succeeds from `s`, leaving every node below `s`'s next node unchanged
except those in `X`. -/
def Ok {A : Type} (m : mon A) (s : RTLgen.state) (X : node → Prop) (Q : A → RTLgen.state → Prop) : Prop :=
  ∃ a s' h, m s = .OK a s' h ∧
    (∀ pc, Plt pc s.st_nextnode → ¬ X pc → PTree.get pc s'.st_code = PTree.get pc s.st_code) ∧
    Q a s'

theorem incr_le {s s' : RTLgen.state} (h : state_incr s s') :
    Plt pc s.st_nextnode → Plt pc s'.st_nextnode := by
  obtain ⟨hn, _, _⟩ := h
  intro hp; change posToNat pc < posToNat _ at hp ⊢
  change posToNat _ ≤ posToNat _ at hn; omega

theorem stateIncrTrans' {s1 s2 s3 : RTLgen.state} (h1 : state_incr s1 s2)
    (h2 : state_incr s2 s3) : state_incr s1 s3 := RTLgen.state_incr_trans s1 s2 s3 h1 h2

theorem ret_ok {A} (a : A) (s X) {Q : A → RTLgen.state → Prop} (hq : Q a s) : Ok (ret a) s X Q :=
  ⟨a, s, _, rfl, fun _ _ _ => rfl, hq⟩

theorem bind_ok {A B} {m : mon A} {f : A → mon B} {s X Q}
    (h1 : Ok m s X (fun a s' => Ok (f a) s' X Q)) : Ok (RTLgen.bind m f) s X Q := by
  obtain ⟨a, s1, h, e1, k1, a1, s2, h', e2, k2, q⟩ := h1
  refine ⟨a1, s2, stateIncrTrans' h h', ?_, fun pc hp hx => ?_, q⟩
  · simp only [RTLgen.bind, e1, e2]
  · rw [k2 pc (incr_le h hp) hx, k1 pc hp hx]

theorem ok_mono {A} {m : mon A} {s X Y Q R} (h : Ok m s X Q) (hxy : ∀ pc, X pc → Y pc)
    (hq : ∀ a s', Q a s' → R a s') : Ok m s Y R := by
  obtain ⟨a, s', h, e, k, q⟩ := h
  exact ⟨a, s', h, e, fun pc hp hy => k pc hp (fun hx => hy (hxy pc hx)), hq a s' q⟩

theorem error_not_ok {A} {msg} {s X Q} : ¬ Ok (A := A) (RTLgen.error msg) s X Q := by
  rintro ⟨_, _, _, h, _⟩; cases h

theorem posToNat_succ' (p : positive) :
    posToNat (PArith.BinPos.Pos.succ p) = posToNat p + 1 := by
  induction p with
  | xH => rfl
  | xI p ih =>
      change 2 * posToNat (PArith.BinPos.Pos.succ p) = (2 * posToNat p + 1) + 1
      rw [ih]; omega
  | xO p _ => rfl

theorem add_instr_ok (i : instruction) (s X) :
    Ok (add_instr i) s X (fun n s' => n = s.st_nextnode ∧
      s'.st_nextnode = PArith.BinPos.Pos.succ s.st_nextnode) :=
  ⟨_, _, _, rfl, fun pc hp _ => PTree.gso _ _ (fun h => by subst h; exact Nat.lt_irrefl _ hp),
    rfl, rfl⟩

theorem reserve_instr_ok (s X) :
    Ok reserve_instr s X (fun n s' => n = s.st_nextnode ∧
      s'.st_nextnode = PArith.BinPos.Pos.succ s.st_nextnode ∧ s'.st_code = s.st_code) :=
  ⟨_, _, _, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem new_reg_ok (s X) : Ok new_reg s X (fun _ s' => s'.st_code = s.st_code ∧
    s'.st_nextnode = s.st_nextnode) :=
  ⟨_, _, _, rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-! ## Well-formed expressions -/

mutual
  /-- Variables satisfy `V` and let-variable indices are below the let depth `d`. -/
  def EOk (V : ident → Prop) : Nat → expr → Prop
    | _, .Evar id => V id
    | d, .Eop _ al | d, .Eload _ _ al | d, .Ebuiltin _ al | d, .Eexternal _ _ al => LOk V d al
    | d, .Econdition c a b => COk V d c ∧ EOk V d a ∧ EOk V d b
    | d, .Elet a b => EOk V d a ∧ EOk V (d + 1) b
    | d, .Eletvar n => n < d

  def LOk (V : ident → Prop) : Nat → exprlist → Prop
    | _, .Enil => True
    | d, .Econs a al => EOk V d a ∧ LOk V d al

  def COk (V : ident → Prop) : Nat → condexpr → Prop
    | d, .CEcond _ al => LOk V d al
    | d, .CEcondition a b c => COk V d a ∧ COk V d b ∧ COk V d c
    | d, .CElet a c => EOk V d a ∧ COk V (d + 1) c
end

def elen : exprlist → Nat
  | .Enil => 0
  | .Econs _ al => elen al + 1

/-- The mapping binds every variable satisfying `V` and `d` let-variables. -/
def MapOk (V : ident → Prop) (d : Nat) (map : mapping) : Prop :=
  (∀ id, V id → ∃ r, PTree.get id map.map_vars = some r) ∧ map.map_letvars.length = d

variable {V : ident → Prop}

theorem find_var_ok {map d id} (hm : MapOk V d map) (h : V id) (s X) :
    Ok (find_var map id) s X (fun _ s' => s' = s) := by
  obtain ⟨r, hr⟩ := hm.1 id h
  unfold find_var; rw [hr]; exact ret_ok r s X rfl

theorem find_letvar_ok {map d n} (hm : MapOk V d map) (h : n < d) (s X) :
    Ok (find_letvar map n) s X (fun _ s' => s' = s) := by
  unfold find_letvar
  have : n < map.map_letvars.length := hm.2 ▸ h
  rw [List.getElem?_eq_getElem this]; exact ret_ok _ s X rfl

theorem alloc_reg_ok {map d a} (hm : MapOk V d map) (h : EOk V d a) (s X) :
    Ok (alloc_reg map a) s X (fun _ _ => True) := by
  unfold alloc_reg
  split
  · exact ok_mono (find_var_ok hm h s X) (fun _ h => h) (fun _ _ _ => trivial)
  · exact ok_mono (find_letvar_ok hm h s X) (fun _ h => h) (fun _ _ _ => trivial)
  · exact ok_mono (new_reg_ok s X) (fun _ h => h) (fun _ _ _ => trivial)

theorem alloc_regs_ok {map d} (hm : MapOk V d map) :
    ∀ (al : exprlist) (s X), LOk V d al → Ok (alloc_regs map al) s X (fun rl _ => rl.length = elen al)
  | .Enil, s, X, _ => ret_ok [] s X rfl
  | .Econs a al, s, X, h => by
      apply bind_ok
      refine ok_mono (alloc_reg_ok hm h.1 s X) (fun _ h => h) (fun r s1 _ => ?_)
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm al s1 X h.2) (fun _ h => h) (fun rl s2 hl => ?_)
      exact ret_ok _ s2 X (by simp [elen, hl])

theorem add_move_ok (rs rd nd) (s X) : Ok (add_move rs rd nd) s X (fun _ _ => True) := by
  unfold add_move
  split
  · exact ret_ok _ s X trivial
  · exact ok_mono (add_instr_ok _ s X) (fun _ h => h) (fun _ _ _ => trivial)

mutual
  theorem transl_expr_ok :
      ∀ {d map} (a : expr) (rd nd) (s X), MapOk V d map → EOk V d a →
        Ok (transl_expr map a rd nd) s X (fun _ _ => True)
    | d, map, .Evar v, rd, nd, s, X, hm, h => by
        unfold transl_expr
        apply bind_ok
        refine ok_mono (find_var_ok hm h s X) (fun _ h => h) (fun r s1 _ => ?_)
        exact add_move_ok _ _ _ s1 X
    | d, map, .Eletvar n, rd, nd, s, X, hm, h => by
        unfold transl_expr
        apply bind_ok
        refine ok_mono (find_letvar_ok hm h s X) (fun _ h => h) (fun r s1 _ => ?_)
        exact add_move_ok _ _ _ s1 X
    | d, map, .Eop op al, rd, nd, s, X, hm, h
    | d, map, .Eload _ _ al, rd, nd, s, X, hm, h
    | d, map, .Ebuiltin _ al, rd, nd, s, X, hm, h
    | d, map, .Eexternal _ _ al, rd, nd, s, X, hm, h => by
        unfold transl_expr
        apply bind_ok
        refine ok_mono (alloc_regs_ok hm al s X h) (fun _ h => h) (fun rl s1 hl => ?_)
        apply bind_ok
        refine ok_mono (add_instr_ok _ s1 X) (fun _ h => h) (fun n s2 _ => ?_)
        exact transl_exprlist_ok al rl n s2 X hm h hl
    | d, map, .Econdition c a b, rd, nd, s, X, hm, h => by
        unfold transl_expr
        apply bind_ok
        refine ok_mono (transl_expr_ok b rd nd s X hm h.2.2) (fun _ h => h) (fun n1 s1 _ => ?_)
        apply bind_ok
        refine ok_mono (transl_expr_ok a rd nd s1 X hm h.2.1) (fun _ h => h) (fun n2 s2 _ => ?_)
        exact transl_condexpr_ok c n2 n1 s2 X hm h.1
    | d, map, .Elet a b, rd, nd, s, X, hm, h => by
        unfold transl_expr
        apply bind_ok
        refine ok_mono (new_reg_ok s X) (fun _ h => h) (fun r s1 _ => ?_)
        apply bind_ok
        refine ok_mono (transl_expr_ok b rd nd s1 X (map := add_letvar map r) (d := d + 1)
          ⟨hm.1, by simp [add_letvar, hm.2]⟩ h.2) (fun _ h => h) (fun n1 s2 _ => ?_)
        exact transl_expr_ok a r n1 s2 X hm h.1

  theorem transl_exprlist_ok :
      ∀ {d map} (al : exprlist) (rl : List reg) (nd) (s X), MapOk V d map → LOk V d al →
        rl.length = elen al → Ok (transl_exprlist map al rl nd) s X (fun _ _ => True)
    | d, map, .Enil, [], nd, s, X, _, _, _ => by unfold transl_exprlist; exact ret_ok _ s X trivial
    | d, map, .Enil, _ :: _, nd, s, X, _, _, hl => by simp [elen] at hl
    | d, map, .Econs _ _, [], nd, s, X, _, _, hl => by simp [elen] at hl
    | d, map, .Econs b bs, r :: rs, nd, s, X, hm, h, hl => by
        unfold transl_exprlist
        apply bind_ok
        refine ok_mono (transl_exprlist_ok bs rs nd s X hm h.2 (by simpa [elen] using hl))
          (fun _ h => h) (fun n1 s1 _ => ?_)
        exact transl_expr_ok b r n1 s1 X hm h.1

  theorem transl_condexpr_ok :
      ∀ {d map} (c : condexpr) (nt nf) (s X), MapOk V d map → COk V d c →
        Ok (transl_condexpr map c nt nf) s X (fun _ _ => True)
    | d, map, .CEcond _ al, nt, nf, s, X, hm, h => by
        unfold transl_condexpr
        apply bind_ok
        refine ok_mono (alloc_regs_ok hm al s X h) (fun _ h => h) (fun rl s1 hl => ?_)
        apply bind_ok
        refine ok_mono (add_instr_ok _ s1 X) (fun _ h => h) (fun n s2 _ => ?_)
        exact transl_exprlist_ok al rl n s2 X hm h hl
    | d, map, .CEcondition a b c, nt, nf, s, X, hm, h => by
        unfold transl_condexpr
        apply bind_ok
        refine ok_mono (transl_condexpr_ok c nt nf s X hm h.2.2) (fun _ h => h)
          (fun n1 s1 _ => ?_)
        apply bind_ok
        refine ok_mono (transl_condexpr_ok b nt nf s1 X hm h.2.1) (fun _ h => h)
          (fun n2 s2 _ => ?_)
        exact transl_condexpr_ok a n2 n1 s2 X hm h.1
    | d, map, .CElet a c, nt, nf, s, X, hm, h => by
        unfold transl_condexpr
        apply bind_ok
        refine ok_mono (new_reg_ok s X) (fun _ h => h) (fun r s1 _ => ?_)
        apply bind_ok
        refine ok_mono (transl_condexpr_ok c nt nf s1 X (map := add_letvar map r) (d := d + 1)
          ⟨hm.1, by simp [add_letvar, hm.2]⟩ h.2) (fun _ h => h) (fun n1 s2 _ => ?_)
        exact transl_expr_ok a r n1 s2 X hm h.1
end

/-! ## Exits, builtin results, updates -/

/-- Exits are below the block depth `k`. -/
def XOk (V : ident → Prop) (d k : Nat) : exitexpr → Prop
  | .XEexit n => n < k
  | .XEjumptable a tbl => EOk V d a ∧ ∀ t ∈ tbl, t < k
  | .XEcondition c a b => COk V d c ∧ XOk V d k a ∧ XOk V d k b
  | .XElet a b => EOk V d a ∧ XOk V (d + 1) k b

theorem transl_exit_ok {nexits : List node} {n} (h : n < nexits.length) (s X) :
    Ok (transl_exit nexits n) s X (fun _ s' => s' = s) := by
  unfold transl_exit; rw [List.getElem?_eq_getElem h]; exact ret_ok _ s X rfl

theorem transl_jumptable_ok {nexits : List node} :
    ∀ (tbl : List Nat) (s X), (∀ t ∈ tbl, t < nexits.length) →
      Ok (transl_jumptable nexits tbl) s X (fun _ _ => True)
  | [], s, X, _ => ret_ok _ s X trivial
  | t :: tl, s, X, h => by
      unfold transl_jumptable
      apply bind_ok
      refine ok_mono (transl_exit_ok (h t List.mem_cons_self) s X) (fun _ h => h)
        (fun _ s1 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_jumptable_ok tl s1 X (fun t ht => h t (List.mem_cons_of_mem _ ht)))
        (fun _ h => h) (fun _ s2 _ => ?_)
      exact ret_ok _ s2 X trivial

theorem transl_exitexpr_ok {nexits : List node} :
    ∀ {d map} (a : exitexpr) (s X), MapOk V d map → XOk V d nexits.length a →
      Ok (transl_exitexpr map a nexits) s X (fun _ _ => True)
  | d, map, .XEexit n, s, X, _, h => by
      unfold transl_exitexpr
      exact ok_mono (transl_exit_ok h s X) (fun _ h => h) (fun _ _ _ => trivial)
  | d, map, .XEjumptable a tbl, s, X, hm, h => by
      unfold transl_exitexpr
      apply bind_ok
      refine ok_mono (alloc_reg_ok hm h.1 s X) (fun _ h => h) (fun r s1 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_jumptable_ok tbl s1 X h.2) (fun _ h => h) (fun _ s2 _ => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s2 X) (fun _ h => h) (fun n s3 _ => ?_)
      exact transl_expr_ok a r n s3 X hm h.1
  | d, map, .XEcondition c a b, s, X, hm, h => by
      unfold transl_exitexpr
      apply bind_ok
      refine ok_mono (transl_exitexpr_ok b s X hm h.2.2) (fun _ h => h) (fun n1 s1 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_exitexpr_ok a s1 X hm h.2.1) (fun _ h => h) (fun n2 s2 _ => ?_)
      exact transl_condexpr_ok c n2 n1 s2 X hm h.1
  | d, map, .XElet a b, s, X, hm, h => by
      unfold transl_exitexpr
      apply bind_ok
      refine ok_mono (new_reg_ok s X) (fun _ h => h) (fun r s1 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_exitexpr_ok b s1 X (map := add_letvar map r) (d := d + 1)
        ⟨hm.1, by simp [add_letvar, hm.2]⟩ h.2) (fun _ h => h) (fun n1 s2 _ => ?_)
      exact transl_expr_ok a r n1 s2 X hm h.1

/-- A builtin result: a variable satisfying `V`, or none. -/
def ResOk (V : ident → Prop) : builtin_res ident → Prop
  | .BR id => V id
  | .BR_none => True
  | .BR_splitlong _ _ => False

theorem convert_builtin_res_ok {map d} (hm : MapOk V d map) (ty) :
    ∀ (r : builtin_res ident) (s X), ResOk V r → Ok (convert_builtin_res map ty r) s X
      (fun _ _ => True)
  | .BR id, s, X, h => by
      unfold convert_builtin_res
      apply bind_ok
      refine ok_mono (find_var_ok hm h s X) (fun _ h => h) (fun _ s1 _ => ?_)
      exact ret_ok _ s1 X trivial
  | .BR_none, s, X, _ => by
      simp only [convert_builtin_res]
      split
      · exact ret_ok _ s X trivial
      · apply bind_ok
        refine ok_mono (new_reg_ok s X) (fun _ h => h) (fun _ s1 _ => ?_)
        exact ret_ok _ s1 X trivial
  | .BR_splitlong _ _, _, _, h => h.elim

theorem lOk_of_list {d} : ∀ (l : List expr), (∀ e ∈ l, EOk V d e) →
    LOk V d (exprlist_of_expr_list l)
  | [], _ => trivial
  | e :: l, h => ⟨h e List.mem_cons_self, lOk_of_list l (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem elen_of_list : ∀ l : List expr, elen (exprlist_of_expr_list l) = l.length
  | [] => rfl
  | _ :: l => by simp [exprlist_of_expr_list, elen, ← elen_of_list l]

theorem check_empty_left (s : RTLgen.state) (n) (he : PTree.get n s.st_code = none) :
    ∃ p, check_empty_node s n = .left p := by
  unfold check_empty_node
  revert he
  generalize PTree.get n s.st_code = c
  intro he
  subst he
  exact ⟨_, rfl⟩

theorem plt_left {n m : positive} (h : Plt n m) : plt n m = .left h := by
  unfold plt; exact dif_pos h

theorem update_instr_ok {n : node} (i) (s : RTLgen.state) (hn : Plt n s.st_nextnode)
    (he : PTree.get n s.st_code = none) :
    Ok (update_instr n i) s (fun pc => pc = n) (fun _ s' => s'.st_nextnode = s.st_nextnode) := by
  obtain ⟨p, hp⟩ := check_empty_left s n he
  unfold Ok update_instr
  rw [plt_left hn, hp]
  exact ⟨_, _, _, rfl, fun pc _ hx => PTree.gso _ _ hx, rfl⟩

theorem handle_error_ok {A} {f g : mon A} {s X Q} (h : Ok f s X Q) :
    Ok (handle_error f g) s X Q := by
  obtain ⟨a, s', i, e, k, q⟩ := h
  exact ⟨a, s', i, by simp only [handle_error, e], k, q⟩

/-- Sequencing with a precise footprint for the first step. -/
theorem bind_ok2 {A B} {m : mon A} {f : A → mon B} {s X1 X Q1 Q}
    (h1 : Ok m s X1 Q1)
    (h2 : ∀ a s', state_incr s s' → Q1 a s' →
      (∀ pc, Plt pc s.st_nextnode → ¬ X1 pc → PTree.get pc s'.st_code = PTree.get pc s.st_code) →
      Ok (f a) s' X Q)
    (hx : ∀ pc, X1 pc → X pc) : Ok (RTLgen.bind m f) s X Q := by
  obtain ⟨a, s1, h, e1, k1, q1⟩ := h1
  obtain ⟨a1, s2, h', e2, k2, q⟩ := h2 a s1 h q1 k1
  refine ⟨a1, s2, stateIncrTrans' h h', ?_, fun pc hp hx' => ?_, q⟩
  · simp only [RTLgen.bind, e1, e2]
  · rw [k2 pc (incr_le h hp) hx', k1 pc hp (fun h => hx' (hx pc h))]

/-! ## Statements -/

def labels : stmt → List ident
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => labels s1 ++ labels s2
  | .Sloop s | .Sblock s => labels s
  | .Slabel l s => l :: labels s
  | _ => []

def gotos : stmt → List ident
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => gotos s1 ++ gotos s2
  | .Sloop s | .Sblock s | .Slabel _ s => gotos s
  | .Sgoto l => [l]
  | _ => []

def OptOk (V : ident → Prop) : Option ident → Prop
  | some id => V id
  | none => True

def CalleeOk (V : ident → Prop) : Sum expr ident → Prop
  | .inl b => EOk V 0 b
  | .inr _ => True

/-- Expressions are well formed at let depth 0, exits below the block depth `k`,
and `return e` only occurs when `R` (the function returns a value). -/
def SOk (V : ident → Prop) (R : Prop) : Nat → stmt → Prop
  | _, .Sskip | _, .Sreturn none | _, .Sgoto _ => True
  | _, .Sassign v b => V v ∧ EOk V 0 b
  | _, .Sstore _ _ al b => LOk V 0 al ∧ EOk V 0 b
  | _, .Scall optid _ fn cl => OptOk V optid ∧ CalleeOk V fn ∧ LOk V 0 cl
  | _, .Stailcall _ fn cl => CalleeOk V fn ∧ LOk V 0 cl
  | _, .Sbuiltin res _ args => ResOk V res ∧ ∀ e ∈ params_of_builtin_args args, EOk V 0 e
  | k, .Sseq s1 s2 => SOk V R k s1 ∧ SOk V R k s2
  | k, .Sifthenelse c s1 s2 => COk V 0 c ∧ SOk V R k s1 ∧ SOk V R k s2
  | k, .Sloop s | k, .Slabel _ s => SOk V R k s
  | k, .Sblock s => SOk V R (k + 1) s
  | k, .Sexit n => n < k
  | k, .Sswitch a => XOk V 0 k a
  | _, .Sreturn (some a) => R ∧ EOk V 0 a

theorem alloc_optreg_ok {map d} (hm : MapOk V d map) :
    ∀ (o : Option ident) (s X), OptOk V o → Ok (alloc_optreg map o) s X (fun _ _ => True)
  | some id, s, X, h => ok_mono (find_var_ok hm h s X) (fun _ h => h) (fun _ _ _ => trivial)
  | none, s, X, _ => ok_mono (new_reg_ok s X) (fun _ h => h) (fun _ _ _ => trivial)

/-- The label nodes of `s` under `ngoto`. -/
def LN (ngoto : labelmap) (s : stmt) (pc : node) : Prop :=
  ∃ l ∈ labels s, PTree.get l ngoto = some pc

/-- Every label of `s` has a node, below the next node and still empty; distinct labels
have distinct nodes; every `goto` has a node. -/
def LabPre (ngoto : labelmap) (s : stmt) (st : RTLgen.state) : Prop :=
  (labels s).Nodup ∧
  (∀ l ∈ labels s, ∃ n, PTree.get l ngoto = some n ∧ Plt n st.st_nextnode ∧
    PTree.get n st.st_code = none) ∧
  (∀ l1 ∈ labels s, ∀ l2 ∈ labels s, PTree.get l1 ngoto = PTree.get l2 ngoto → l1 = l2) ∧
  ∀ g ∈ gotos s, ∃ n, PTree.get g ngoto = some n

theorem labPre_left {ngoto s1 s2 st} (hn : (labels s1 ++ labels s2).Nodup)
    (hl : ∀ l ∈ labels s1 ++ labels s2, ∃ n, PTree.get l ngoto = some n ∧
      Plt n st.st_nextnode ∧ PTree.get n st.st_code = none)
    (hi : ∀ l1 ∈ labels s1 ++ labels s2, ∀ l2 ∈ labels s1 ++ labels s2,
      PTree.get l1 ngoto = PTree.get l2 ngoto → l1 = l2)
    (hg : ∀ g ∈ gotos s1 ++ gotos s2, ∃ n, PTree.get g ngoto = some n) :
    LabPre ngoto s2 st := by
  refine ⟨(List.nodup_append.mp hn).2.1, fun l h => hl l (List.mem_append_right _ h),
    fun l1 h1 l2 h2 => hi l1 (List.mem_append_right _ h1) l2 (List.mem_append_right _ h2),
    fun g h => hg g (List.mem_append_right _ h)⟩

/-- After translating `s2`, the labels of `s1` still satisfy the precondition. -/
theorem labPre_after {ngoto s1 s2 st st'} (hn : (labels s1 ++ labels s2).Nodup)
    (hl : ∀ l ∈ labels s1 ++ labels s2, ∃ n, PTree.get l ngoto = some n ∧
      Plt n st.st_nextnode ∧ PTree.get n st.st_code = none)
    (hi : ∀ l1 ∈ labels s1 ++ labels s2, ∀ l2 ∈ labels s1 ++ labels s2,
      PTree.get l1 ngoto = PTree.get l2 ngoto → l1 = l2)
    (hg : ∀ g ∈ gotos s1 ++ gotos s2, ∃ n, PTree.get g ngoto = some n)
    (hinc : state_incr st st')
    (hk : ∀ pc, Plt pc st.st_nextnode → ¬ LN ngoto s2 pc →
      PTree.get pc st'.st_code = PTree.get pc st.st_code) :
    LabPre ngoto s1 st' := by
  refine ⟨(List.nodup_append.mp hn).1, fun l h => ?_,
    fun l1 h1 l2 h2 => hi l1 (List.mem_append_left _ h1) l2 (List.mem_append_left _ h2),
    fun g h => hg g (List.mem_append_left _ h)⟩
  obtain ⟨n, hgn, hp, he⟩ := hl l (List.mem_append_left _ h)
  refine ⟨n, hgn, incr_le hinc hp, ?_⟩
  rw [hk n hp ?_, he]
  rintro ⟨l', hl', hg'⟩
  have := hi l (List.mem_append_left _ h) l' (List.mem_append_right _ hl') (hgn.trans hg'.symm)
  subst this
  exact (List.nodup_append.mp hn).2.2 l h l hl' rfl

theorem labPre_sub {ngoto s t st} (h : LabPre ngoto s st) (hl : ∀ l ∈ labels t, l ∈ labels s)
    (hg : ∀ g ∈ gotos t, g ∈ gotos s) (hn : (labels t).Nodup) : LabPre ngoto t st :=
  ⟨hn, fun l hm => h.2.1 l (hl l hm), fun l1 h1 l2 h2 => h.2.2.1 l1 (hl l1 h1) l2 (hl l2 h2),
    fun g hm => h.2.2.2 g (hg g hm)⟩

theorem labPre_keep {ngoto s st st'} {X : node → Prop} (h : LabPre ngoto s st)
    (hinc : state_incr st st')
    (hk : ∀ pc, Plt pc st.st_nextnode → ¬ X pc →
      PTree.get pc st'.st_code = PTree.get pc st.st_code)
    (hx : ∀ l ∈ labels s, ∀ n, PTree.get l ngoto = some n → ¬ X n) : LabPre ngoto s st' := by
  refine ⟨h.1, fun l hm => ?_, h.2.2.1, h.2.2.2⟩
  obtain ⟨n, hgn, hp, he⟩ := h.2.1 l hm
  exact ⟨n, hgn, incr_le hinc hp, by rw [hk n hp (hx l hm n hgn), he]⟩

/-- Disjoint label lists have disjoint label nodes. -/
theorem ln_disj {ngoto s t u st} (h : LabPre ngoto s st) (ht : ∀ l ∈ labels t, l ∈ labels s)
    (hu : ∀ l ∈ labels u, l ∈ labels s) (hd : ∀ l ∈ labels t, l ∉ labels u) :
    ∀ l ∈ labels t, ∀ n, PTree.get l ngoto = some n → ¬ LN ngoto u n := by
  rintro l hl n hn ⟨l', hl', hn'⟩
  have := h.2.2.1 l (ht l hl) l' (hu l' hl') (hn.trans hn'.symm)
  subst this
  exact hd l hl hl'

theorem ok_new {A} {m : mon A} {s X Q}
    (h : Ok m s (fun pc => X pc ∨ ¬ Plt pc s.st_nextnode) Q) : Ok m s X Q := by
  obtain ⟨a, s', i, e, k, q⟩ := h
  exact ⟨a, s', i, e, fun pc hp hx => k pc hp (fun h => h.elim hx (· hp)), q⟩

theorem not_plt_self (n : positive) : ¬ Plt n n := Nat.lt_irrefl _

theorem plt_succ (n : positive) : Plt n (PArith.BinPos.Pos.succ n) := by
  change posToNat n < posToNat _; rw [posToNat_succ']; omega

theorem empty_at_next (st : RTLgen.state) : PTree.get st.st_nextnode st.st_code = none :=
  (st.st_wf st.st_nextnode).resolve_left (not_plt_self _)

theorem nd_app {a b : List ident} (h : (a ++ b).Nodup) : a.Nodup ∧ b.Nodup ∧ ∀ l ∈ a, l ∉ b := by
  rw [List.nodup_append] at h
  exact ⟨h.1, h.2.1, fun l hl hb => h.2.2 l hl l hb rfl⟩

section Stmt

variable {map : mapping} {R : Prop} (hm : MapOk V 0 map) (ngoto : labelmap) (nret : node)
  (rret : Option reg) (hR : R → ∃ r, rret = some r)
include hm hR

theorem transl_stmt_ok :
    ∀ (s : stmt) (nd : node) (nexits : List node) (st : RTLgen.state),
      SOk V R nexits.length s → LabPre ngoto s st →
      Ok (transl_stmt map s nd nexits ngoto nret rret) st (LN ngoto s) (fun _ _ => True)
  | .Sskip, nd, nexits, st, _, _ => by
      unfold transl_stmt; exact ret_ok _ st _ trivial
  | .Sassign v b, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (find_var_ok hm h.1 st _) (fun _ h => h) (fun r s1 _ => ?_)
      exact transl_expr_ok b r nd s1 _ hm h.2
  | .Sstore chunk addr al b, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm al st _ h.1) (fun _ h => h) (fun rl s1 hl => ?_)
      apply bind_ok
      refine ok_mono (alloc_reg_ok hm h.2 s1 _) (fun _ h => h) (fun r s2 _ => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s2 _) (fun _ h => h) (fun no s3 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_expr_ok b r no s3 _ hm h.2) (fun _ h => h) (fun ns s4 _ => ?_)
      exact transl_exprlist_ok al rl ns s4 _ hm h.1 hl
  | .Scall optid sig (.inl b) cl, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (alloc_reg_ok hm h.2.1 st _) (fun _ h => h) (fun rf s1 _ => ?_)
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm cl s1 _ h.2.2) (fun _ h => h) (fun rl s2 hl => ?_)
      apply bind_ok
      refine ok_mono (alloc_optreg_ok hm optid s2 _ h.1) (fun _ h => h) (fun r s3 _ => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s3 _) (fun _ h => h) (fun n1 s4 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_exprlist_ok cl rl n1 s4 _ hm h.2.2 hl) (fun _ h => h)
        (fun n2 s5 _ => ?_)
      exact transl_expr_ok b rf n2 s5 _ hm h.2.1
  | .Scall optid sig (.inr id) cl, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm cl st _ h.2.2) (fun _ h => h) (fun rl s2 hl => ?_)
      apply bind_ok
      refine ok_mono (alloc_optreg_ok hm optid s2 _ h.1) (fun _ h => h) (fun r s3 _ => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s3 _) (fun _ h => h) (fun n1 s4 _ => ?_)
      exact transl_exprlist_ok cl rl n1 s4 _ hm h.2.2 hl
  | .Stailcall sig (.inl b) cl, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (alloc_reg_ok hm h.1 st _) (fun _ h => h) (fun rf s1 _ => ?_)
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm cl s1 _ h.2) (fun _ h => h) (fun rl s2 hl => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s2 _) (fun _ h => h) (fun n1 s4 _ => ?_)
      apply bind_ok
      refine ok_mono (transl_exprlist_ok cl rl n1 s4 _ hm h.2 hl) (fun _ h => h)
        (fun n2 s5 _ => ?_)
      exact transl_expr_ok b rf n2 s5 _ hm h.1
  | .Stailcall sig (.inr id) cl, nd, nexits, st, h, _ => by
      unfold transl_stmt
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm cl st _ h.2) (fun _ h => h) (fun rl s2 hl => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s2 _) (fun _ h => h) (fun n1 s4 _ => ?_)
      exact transl_exprlist_ok cl rl n1 s4 _ hm h.2 hl
  | .Sbuiltin res ef args, nd, nexits, st, h, _ => by
      unfold transl_stmt
      have hl := lOk_of_list (d := 0) _ h.2
      apply bind_ok
      refine ok_mono (alloc_regs_ok hm _ st _ hl) (fun _ h => h) (fun rl s1 hlen => ?_)
      apply bind_ok
      refine ok_mono (convert_builtin_res_ok hm _ res s1 _ h.1) (fun _ h => h)
        (fun r s2 _ => ?_)
      apply bind_ok
      refine ok_mono (add_instr_ok _ s2 _) (fun _ h => h) (fun n1 s3 _ => ?_)
      exact transl_exprlist_ok _ rl n1 s3 _ hm hl hlen
  | .Sseq s1 s2, nd, nexits, st, h, hp => by
      unfold transl_stmt
      have hn := nd_app hp.1
      have sub1 : ∀ l ∈ labels s1, l ∈ labels (.Sseq s1 s2) :=
        fun l h => List.mem_append_left _ h
      have sub2 : ∀ l ∈ labels s2, l ∈ labels (.Sseq s1 s2) :=
        fun l h => List.mem_append_right _ h
      refine bind_ok2 (transl_stmt_ok s2 nd nexits st h.2
        (labPre_sub hp sub2 (fun g h => List.mem_append_right _ h) hn.2.1))
        (fun ns st1 hinc _ hk => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub2 l hl, e⟩)
      refine ok_mono (transl_stmt_ok s1 ns nexits st1 h.1
        (labPre_keep (labPre_sub hp sub1 (fun g h => List.mem_append_left _ h) hn.1) hinc hk
          (ln_disj hp sub1 sub2 hn.2.2))) (fun pc ⟨l, hl, e⟩ => ⟨l, sub1 l hl, e⟩)
        (fun _ _ _ => trivial)
  | .Sifthenelse c s1 s2, nd, nexits, st, h, hp => by
      unfold transl_stmt
      have hn := nd_app hp.1
      have sub1 : ∀ l ∈ labels s1, l ∈ labels (.Sifthenelse c s1 s2) :=
        fun l h => List.mem_append_left _ h
      have sub2 : ∀ l ∈ labels s2, l ∈ labels (.Sifthenelse c s1 s2) :=
        fun l h => List.mem_append_right _ h
      have g1 : ∀ g ∈ gotos s1, g ∈ gotos (.Sifthenelse c s1 s2) :=
        fun g h => List.mem_append_left _ h
      have g2 : ∀ g ∈ gotos s2, g ∈ gotos (.Sifthenelse c s1 s2) :=
        fun g h => List.mem_append_right _ h
      split
      · refine bind_ok2 (transl_stmt_ok s2 nd nexits st h.2.2 (labPre_sub hp sub2 g2 hn.2.1))
          (fun nf st1 hinc _ hk => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub2 l hl, e⟩)
        refine bind_ok2 (transl_stmt_ok s1 nd nexits st1 h.2.1
          (labPre_keep (labPre_sub hp sub1 g1 hn.1) hinc hk (ln_disj hp sub1 sub2 hn.2.2)))
          (fun nt st2 _ _ _ => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub1 l hl, e⟩)
        exact transl_condexpr_ok c nt nf st2 _ hm h.1
      · refine bind_ok2 (transl_stmt_ok s1 nd nexits st h.2.1 (labPre_sub hp sub1 g1 hn.1))
          (fun nt st1 hinc _ hk => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub1 l hl, e⟩)
        refine bind_ok2 (transl_stmt_ok s2 nd nexits st1 h.2.2
          (labPre_keep (labPre_sub hp sub2 g2 hn.2.1) hinc hk
            (ln_disj hp sub2 sub1 (fun l h1 h2 => hn.2.2 l h2 h1))))
          (fun nf st2 _ _ _ => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub2 l hl, e⟩)
        exact transl_condexpr_ok c nt nf st2 _ hm h.1
  | .Sloop body, nd, nexits, st, h, hp => by
      unfold transl_stmt
      apply ok_new
      refine bind_ok2 (reserve_instr_ok st (fun _ => False)) (fun n1 st1 hinc q1 _ => ?_)
        (fun _ h => h.elim)
      obtain ⟨rfl, hnx1, hc1⟩ := q1
      have hp1 : LabPre ngoto body st1 :=
        labPre_keep (X := fun _ => False) hp hinc (fun pc _ _ => by rw [hc1])
          (fun _ _ _ _ h => h)
      refine bind_ok2 (transl_stmt_ok body st.st_nextnode nexits st1 h hp1) (fun n2 st2 hinc2 _ hk2 => ?_)
        (fun pc hx => .inl hx)
      have hlt1 : Plt st.st_nextnode st1.st_nextnode := hnx1 ▸ plt_succ _
      have hnl : ¬ LN ngoto body st.st_nextnode := by
        rintro ⟨l, hl, e⟩
        obtain ⟨n, e', hn, _⟩ := hp.2.1 l hl
        rw [e] at e'; cases e'
        exact not_plt_self _ hn
      have he2 : PTree.get st.st_nextnode st2.st_code = none := by
        rw [hk2 _ hlt1 hnl, hc1]; exact empty_at_next st
      refine bind_ok2 (update_instr_ok (Inop n2) st2 (incr_le hinc2 hlt1) he2)
        (fun _ st3 _ _ _ => ?_) (fun pc e => .inr (by subst e; exact not_plt_self _))
      exact ok_mono (add_instr_ok _ st3 _) (fun _ h => h) (fun _ _ _ => trivial)
  | .Sblock body, nd, nexits, st, h, hp => by
      unfold transl_stmt
      exact transl_stmt_ok body nd (nd :: nexits) st h hp
  | .Sexit n, nd, nexits, st, h, _ => by
      unfold transl_stmt
      exact ok_mono (transl_exit_ok h st _) (fun _ h => h) (fun _ _ _ => trivial)
  | .Sswitch a, nd, nexits, st, h, _ => by
      unfold transl_stmt
      exact transl_exitexpr_ok a st _ hm h
  | .Sreturn none, nd, nexits, st, _, _ => by
      unfold transl_stmt; exact ret_ok _ st _ trivial
  | .Sreturn (some a), nd, nexits, st, h, _ => by
      obtain ⟨r, hr⟩ := hR h.1
      unfold transl_stmt
      rw [hr]
      exact transl_expr_ok a r nret st _ hm h.2
  | .Slabel lbl body, nd, nexits, st, h, hp => by
      unfold transl_stmt
      have hn : lbl ∉ labels body ∧ (labels body).Nodup := List.nodup_cons.mp hp.1
      have sub : ∀ l ∈ labels body, l ∈ labels (.Slabel lbl body) :=
        fun l h => List.mem_cons_of_mem _ h
      obtain ⟨n, hgn, hpl, hen⟩ := hp.2.1 lbl List.mem_cons_self
      refine bind_ok2 (transl_stmt_ok body nd nexits st h (labPre_sub hp sub (fun g h => h) hn.2))
        (fun ns st1 hinc _ hk => ?_) (fun pc ⟨l, hl, e⟩ => ⟨l, sub l hl, e⟩)
      rw [hgn]
      have hnl : ¬ LN ngoto body n := by
        rintro ⟨l, hl, e⟩
        have := hp.2.2.1 lbl List.mem_cons_self l (sub l hl) (hgn.trans e.symm)
        subst this; exact hn.1 hl
      have he1 : PTree.get n st1.st_code = none := by rw [hk n hpl hnl, hen]
      refine bind_ok2 (handle_error_ok (update_instr_ok (Inop ns) st1 (incr_le hinc hpl) he1))
        (fun _ st2 _ _ _ => ?_) (fun pc e => ⟨lbl, List.mem_cons_self, e ▸ hgn⟩)
      exact ret_ok _ st2 _ trivial
  | .Sgoto lbl, nd, nexits, st, _, hp => by
      obtain ⟨n, hn⟩ := hp.2.2.2 lbl List.mem_cons_self
      unfold transl_stmt
      rw [hn]
      exact ret_ok _ st _ trivial

end Stmt

/-! ## Functions -/

theorem incr_ple {s s' : RTLgen.state} (h : state_incr s s') :
    posToNat s.st_nextnode ≤ posToNat s'.st_nextnode := by
  obtain ⟨hn, _, _⟩ := h; exact hn

theorem lso {l lbl : ident} (x : node) (m : labelmap) (h : l ≠ lbl) :
    PTree.get l (PTree.set lbl x m) = PTree.get l m := PTree.gso (i := l) (j := lbl) x m h

theorem lss (l : ident) (x : node) (m : labelmap) :
    PTree.get l (PTree.set l x m) = some x := PTree.gss (i := l) x m

/-- `reserve_labels` gives the labels of `s` distinct fresh nodes and leaves the code alone. -/
theorem reserve_labels_ok :
    ∀ (s : stmt) (lm : labelmap) (st : RTLgen.state), (labels s).Nodup →
      ∃ lm' st' h, reserve_labels s lm st = .OK lm' st' h ∧ st'.st_code = st.st_code ∧
        (∀ l, l ∉ labels s → PTree.get l lm' = PTree.get l lm) ∧
        (∀ l ∈ labels s, ∃ n, PTree.get l lm' = some n ∧
          posToNat st.st_nextnode ≤ posToNat n ∧ Plt n st'.st_nextnode) ∧
        (∀ l1 ∈ labels s, ∀ l2 ∈ labels s, PTree.get l1 lm' = PTree.get l2 lm' → l1 = l2)
  | .Sseq s1 s2, lm, st, hn | .Sifthenelse _ s1 s2, lm, st, hn => by
      have hd := nd_app hn
      obtain ⟨lm2, st2, h2, e2, c2, o2, n2, i2⟩ := reserve_labels_ok s2 lm st hd.2.1
      obtain ⟨lm1, st1, h1, e1, c1, o1, n1, i1⟩ := reserve_labels_ok s1 lm2 st2 hd.1
      refine ⟨lm1, st1, stateIncrTrans' h2 h1, ?_, c1.trans c2, fun l hl => ?_, fun l hl => ?_,
        fun l1 hl1 l2 hl2 he => ?_⟩
      · rw [reserve_labels]; simp only [RTLgen.bind, Bind.bind, e2, e1]
      · simp only [labels, List.mem_append, not_or] at hl
        rw [o1 l hl.1, o2 l hl.2]
      · simp only [labels, List.mem_append] at hl
        rcases hl with hl | hl
        · obtain ⟨n, e, h1', h2'⟩ := n1 l hl
          exact ⟨n, e, Nat.le_trans (incr_ple h2) h1', h2'⟩
        · obtain ⟨n, e, h1', h2'⟩ := n2 l hl
          exact ⟨n, (o1 l (fun h => hd.2.2 l h hl)).trans e, h1', incr_le h1 h2'⟩
      · simp only [labels, List.mem_append] at hl1 hl2
        rcases hl1 with hl1 | hl1 <;> rcases hl2 with hl2 | hl2
        · exact i1 l1 hl1 l2 hl2 he
        · obtain ⟨n, e, a1, _⟩ := n1 l1 hl1
          obtain ⟨m, e', _, b2⟩ := n2 l2 hl2
          rw [e, o1 l2 (fun h => hd.2.2 l2 h hl2), e'] at he; cases he
          exact absurd b2 (by change ¬ posToNat _ < _; omega)
        · obtain ⟨n, e, a1, _⟩ := n1 l2 hl2
          obtain ⟨m, e', _, b2⟩ := n2 l1 hl1
          rw [e, o1 l1 (fun h => hd.2.2 l1 h hl1), e'] at he; cases he
          exact absurd b2 (by change ¬ posToNat _ < _; omega)
        · rw [o1 l1 (fun h => hd.2.2 l1 h hl1), o1 l2 (fun h => hd.2.2 l2 h hl2)] at he
          exact i2 l1 hl1 l2 hl2 he
  | .Sloop s1, lm, st, hn | .Sblock s1, lm, st, hn => by
      obtain ⟨lm', st', h, e, c, o, n, i⟩ := reserve_labels_ok s1 lm st hn
      exact ⟨lm', st', h, by rw [reserve_labels]; exact e, c, o, n, i⟩
  | .Slabel lbl s1, lm, st, hn => by
      have hd := List.nodup_cons.mp hn
      obtain ⟨lm1, st1, h1, e1, c1, o1, n1, i1⟩ := reserve_labels_ok s1 lm st hd.2
      refine ⟨PTree.set lbl st1.st_nextnode lm1, _, stateIncrTrans' h1 (RTLgen.reserve_instr_incr st1),
        ?_, c1, fun l hl => ?_, fun l hl => ?_, fun l1 hl1 l2 hl2 he => ?_⟩
      · rw [reserve_labels]; simp only [RTLgen.bind, Bind.bind, e1, alloc_label]; rfl
      · simp only [labels, List.mem_cons, not_or] at hl
        exact (lso _ _ hl.1).trans (o1 l hl.2)
      · simp only [labels, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨_, lss _ _ _, incr_ple h1, plt_succ _⟩
        · obtain ⟨n, e, a, b⟩ := n1 l hl
          exact ⟨n, (lso _ _ (fun h : l = lbl => hd.1 (h ▸ hl))).trans e, a,
            Nat.lt_trans b (plt_succ _)⟩
      · simp only [labels, List.mem_cons] at hl1 hl2
        have key : ∀ l ∈ labels s1, PTree.get l (PTree.set lbl st1.st_nextnode lm1) ≠
            some st1.st_nextnode := by
          intro l hl he'
          obtain ⟨n, e, _, b⟩ := n1 l hl
          have h3 := ((lso _ _ (fun h : l = lbl => hd.1 (h ▸ hl))).trans e).symm.trans he'
          cases h3
          exact not_plt_self _ b
        rcases hl1 with rfl | hl1 <;> rcases hl2 with rfl | hl2
        · rfl
        · exact absurd ((lss l1 _ _).symm.trans he).symm (key l2 hl2)
        · exact absurd (he.trans (lss l2 _ _)) (key l1 hl1)
        · exact i1 l1 hl1 l2 hl2 ((lso _ _ (fun h : l1 = lbl => hd.1 (h ▸ hl1))).symm.trans
            (he.trans (lso _ _ (fun h : l2 = lbl => hd.1 (h ▸ hl2)))))
  | .Sskip, lm, st, _ | .Sassign .., lm, st, _ | .Sstore .., lm, st, _ | .Scall .., lm, st, _
  | .Stailcall .., lm, st, _ | .Sbuiltin .., lm, st, _ | .Sexit _, lm, st, _
  | .Sswitch _, lm, st, _ | .Sreturn _, lm, st, _ | .Sgoto _, lm, st, _ =>
      ⟨lm, st, _, by unfold reserve_labels; rfl, rfl, fun _ _ => rfl, fun _ h => by simp [labels] at h,
        fun _ h => by simp [labels] at h⟩

theorem add_vars_ok :
    ∀ (map : mapping) (ids : List ident) (s X), Ok (add_vars map ids) s X
      (fun p s' => s'.st_code = s.st_code ∧ p.2.map_letvars = map.map_letvars ∧
        ∀ id, (id ∈ ids ∨ ∃ r, PTree.get id map.map_vars = some r) →
          ∃ r, PTree.get id p.2.map_vars = some r)
  | map, [], s, X => ret_ok _ s X ⟨rfl, rfl, fun id h => h.resolve_left (by simp)⟩
  | map, n1 :: nl, s, X => by
      unfold add_vars
      apply bind_ok
      refine ok_mono (add_vars_ok map nl s X) (fun _ h => h) (fun ⟨rl, map1⟩ s1 q1 => ?_)
      show Ok (RTLgen.bind (add_var map1 n1) _) s1 X _
      apply bind_ok
      unfold add_var
      apply bind_ok
      refine ok_mono (new_reg_ok s1 X) (fun _ h => h) (fun r s2 q2 => ?_)
      refine ret_ok _ s2 X ?_
      refine ret_ok _ s2 X ⟨q2.1.trans q1.1, q1.2.1, fun id h => ?_⟩
      by_cases hid : id = n1
      · subst hid; exact ⟨r, PTree.gss _ _ _⟩
      · rw [show PTree.get id (PTree.set n1 r map1.map_vars) = PTree.get id map1.map_vars from
          PTree.gso _ _ hid]
        refine q1.2.2 id ?_
        rcases h with h | h
        · exact .inl ((List.mem_cons.mp h).resolve_left hid)
        · exact .inr h

/-- The conditions under which RTLgen translates a CminorSel function. -/
def FunReady (f : CminorSel.function) : Prop :=
  SOk (· ∈ f.fn_params ++ f.fn_vars) (f.fn_sig.sig_res ≠ Xvoid) 0 f.fn_body ∧
  (labels f.fn_body).Nodup ∧ ∀ g ∈ gotos f.fn_body, g ∈ labels f.fn_body

theorem transl_fun_ok (f : CminorSel.function) (hf : FunReady f) :
    Ok (transl_fun f) init_state (fun _ => True) (fun _ _ => True) := by
  obtain ⟨hs, hnd, hgo⟩ := hf
  obtain ⟨ngoto, st1, h1, e1, c1, _, n1, i1⟩ :=
    reserve_labels_ok f.fn_body (PTree.empty node) init_state hnd
  have hp1 : LabPre ngoto f.fn_body st1 := by
    refine ⟨hnd, fun l hl => ?_, i1, fun g hg => ?_⟩
    · obtain ⟨n, e, _, b⟩ := n1 l hl
      exact ⟨n, e, b, by rw [c1]; rfl⟩
    · obtain ⟨n, e, _, _⟩ := n1 g (hgo g hg); exact ⟨n, e⟩
  unfold transl_fun
  refine bind_ok2 (X1 := fun _ => False) (Q1 := fun ng s' => ng = ngoto ∧ s' = st1)
    ⟨_, _, _, e1, fun _ _ _ => by rw [c1], rfl, rfl⟩ (fun ng st1' _ q _ => ?_) (fun _ _ => trivial)
  obtain ⟨rfl, rfl⟩ := q
  refine bind_ok2 (add_vars_ok init_mapping f.fn_params _ (fun _ => False))
    (fun ⟨rparams, map1⟩ st2 hi2 q2 hk2 => ?_) (fun _ _ => trivial)
  refine bind_ok2 (add_vars_ok map1 f.fn_vars _ (fun _ => False))
    (fun ⟨rv, map2⟩ st3 hi3 q3 hk3 => ?_) (fun _ _ => trivial)
  refine bind_ok2 (new_reg_ok _ (fun _ => False)) (fun rret st4 hi4 q4 hk4 => ?_) (fun _ _ => trivial)
  refine bind_ok2 (add_instr_ok _ _ (fun _ => False)) (fun nret st5 hi5 q5 hk5 => ?_)
    (fun _ _ => trivial)
  have hp5 : LabPre ng f.fn_body st5 :=
    labPre_keep (labPre_keep (labPre_keep (labPre_keep hp1 hi2 hk2 (fun _ _ _ _ h => h))
      hi3 hk3 (fun _ _ _ _ h => h)) hi4 hk4 (fun _ _ _ _ h => h)) hi5 hk5 (fun _ _ _ _ h => h)
  have hm : MapOk (· ∈ f.fn_params ++ f.fn_vars) 0 map2 := by
    refine ⟨fun id hid => q3.2.2 id ?_, by rw [q3.2.1, q2.2.1]; rfl⟩
    rcases List.mem_append.mp hid with h | h
    · exact .inr (q2.2.2 id (.inl h))
    · exact .inl h
  have hR : f.fn_sig.sig_res ≠ Xvoid → ∃ r, ret_reg f.fn_sig rret = some r := by
    intro h; exact ⟨rret, by simp [ret_reg, h]⟩
  refine bind_ok2 (transl_stmt_ok hm ng nret _ hR f.fn_body nret [] st5 hs hp5)
    (fun _ st6 _ _ _ => ret_ok _ st6 _ trivial) (fun _ _ => trivial)

/-- RTLgen translates every `FunReady` function. -/
theorem transl_function_succeeds (f : CminorSel.function) (hf : FunReady f) :
    ∃ tf, RTLgen.transl_function f = .OK tf := by
  obtain ⟨a, s', h, e, _⟩ := transl_fun_ok f hf
  unfold RTLgen.transl_function
  rw [e]
  exact ⟨_, rfl⟩

theorem transf_globdefs_ok {A B V W : Type} (tfun : ident → A → Common.Errors.res B)
    (tvar : ident → V → Common.Errors.res W) :
    ∀ (defs : List (ident × globdef A V)),
      (∀ i f, (i, Gfun f) ∈ defs → ∃ tf, tfun i f = .OK tf) →
      (∀ i v, (i, Gvar v) ∈ defs → ∃ tv, tvar i v.gvar_info = .OK tv) →
      ∃ defs', transf_globdefs tfun tvar defs = .OK defs'
  | [], _, _ => ⟨[], rfl⟩
  | (i, .Gfun f) :: rest, hf, hv => by
      obtain ⟨tf, htf⟩ := hf i f List.mem_cons_self
      obtain ⟨tail, ht⟩ := transf_globdefs_ok tfun tvar rest
        (fun i f h => hf i f (List.mem_cons_of_mem _ h))
        (fun i v h => hv i v (List.mem_cons_of_mem _ h))
      exact ⟨_, by simp only [transf_globdefs, htf, ht]; rfl⟩
  | (i, .Gvar v) :: rest, hf, hv => by
      obtain ⟨tv, htv⟩ := hv i v List.mem_cons_self
      obtain ⟨tail, ht⟩ := transf_globdefs_ok tfun tvar rest
        (fun i f h => hf i f (List.mem_cons_of_mem _ h))
        (fun i v h => hv i v (List.mem_cons_of_mem _ h))
      exact ⟨_, by simp only [transf_globdefs, transf_globvar, htv, ht]; rfl⟩

/-- RTLgen succeeds on a CminorSel program whose internal functions are `FunReady`. -/
theorem transl_program_succeeds (p : CminorSel.program)
    (h : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → FunReady f) :
    ∃ tp, RTLgen.transl_program p = .OK tp := by
  obtain ⟨defs, hd⟩ := transf_globdefs_ok (fun _ fd => RTLgen.transl_fundef fd)
    (fun _ v => (.OK v : Common.Errors.res Unit)) p.prog_defs
    (fun i fd hm => by
      cases fd with
      | External _ => exact ⟨_, rfl⟩
      | Internal f =>
          obtain ⟨tf, e⟩ := transl_function_succeeds f (h i f hm)
          exact ⟨_, by simp only [RTLgen.transl_fundef, transf_partial_fundef, e]; rfl⟩)
    (fun _ _ _ => ⟨_, rfl⟩)
  unfold RTLgen.transl_program transform_partial_program transform_partial_program2
  simp only [hd]
  exact ⟨_, rfl⟩

end CompCert4Lean.Backend.RTLgenSucceeds
