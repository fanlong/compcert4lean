import CompCert4Lean.Cfrontend.FrontendForms
import CompCert4Lean.Cfrontend.CminorgenPremises
import CompCert4Lean.Backend.Selectiontyping
import CompCert4Lean.Prototype.SwitchBound

/-!
# Runtime-helper premises of Selection from Csyntax (§7.5)

`Selectiontyping.SelectionPremises` asks of the Cminor program that no
expression or initializer takes a runtime helper's address except as the
callee of a direct call whose signature agrees with the helper's declared
one (C2C expands `va_arg` into such calls to `__compcert_va_*`), that the
`__compcert_i64_*` helpers Selection calls agree with their declarations,
and (through `get_helpers`) that the fifteen `__compcert_i64_*` helpers are
declared.
This file states these as decidable Csyntax predicates and carries them
through SimplExpr, SimplLocals, Cshmgen and Cminorgen.

Addresses: every global whose address a Cminor expression takes is named by
an `Evar` of the Csyntax body, a parameter or a local (SimplLocals' parameter
stores and debug annotations), so `NoHelperRefs` excludes helpers there and
in initializers, except for the `Evar` callee of a direct call whose
function type gives the declared signature and argument count (`RefOk`). Definitions: the four passes map definitions pointwise and
keep external functions and initializers, so a definition's shape
(`GV`, through `gvC`/`gvA`) and hence `prog_defmap` agree between Csyntax
and Cminor.

Main results: the Csyntax predicates `NoHelperRefs`, `HelperUnique` and
`HelpersDeclared` with executable checks (`noHelperRefsB_sound`,
`helperUniqueB_sound`, `helpersDeclaredB_sound`), `selectionPremises_of_source`
(which keeps Selection's switch premise and `BuiltinSigs` as hypotheses),
`selectionPremises_of_source_prototype` (the switch premise discharged for
the prototype's oracle) and `get_helpers_succeeds`.
-/

namespace CompCert4Lean.Cfrontend.FrontendHelpers

open CompCert4Lean.Foundation.Numbers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.FrontendFresh
open CompCert4Lean.Cfrontend.FrontendForms

private abbrev ident := CompCert4Lean.Common.AST.ident

/-! ## Csharpminor: addresses taken by Cshmgen's output -/

section Csharpminor
variable (P : ident → Prop) (Q : ident → signature → Prop)

/-- Every `Eaddrof` of `e` names an identifier satisfying `P`. -/
def CsOk : Csharpminor.expr → Prop
  | .Eaddrof id => P id
  | .Evar _ | .Econst _ => True
  | .Eunop _ a | .Eload _ a => CsOk a
  | .Ebinop _ a b => CsOk a ∧ CsOk b

/-- The callee of a call with signature `sg`: a symbol whose address is the
callee satisfies `P` or `Q · sg`; any other callee satisfies `CsOk P`. -/
def CsCall (sg : signature) : Csharpminor.expr → Prop
  | .Eaddrof id => P id ∨ Q id sg
  | e => CsOk P e

mutual
  def CsOkS : Csharpminor.stmt → Prop
    | .Sskip | .Sexit _ | .Sgoto _ | .Sreturn none => True
    | .Sset _ e | .Sreturn (some e) => CsOk P e
    | .Sstore _ a b => CsOk P a ∧ CsOk P b
    | .Scall _ sg f args => CsCall P Q sg f ∧ ∀ a ∈ args, CsOk P a
    | .Sbuiltin _ _ args => ∀ a ∈ args, CsOk P a
    | .Sseq s1 s2 => CsOkS s1 ∧ CsOkS s2
    | .Sifthenelse e s1 s2 => CsOk P e ∧ CsOkS s1 ∧ CsOkS s2
    | .Sloop s | .Sblock s | .Slabel _ s => CsOkS s
    | .Sswitch _ e ls => CsOk P e ∧ CsOkLS ls

  def CsOkLS : Csharpminor.lbl_stmt → Prop
    | .LSnil => True
    | .LScons _ s rest => CsOkS s ∧ CsOkLS rest
end

end Csharpminor

section
variable {P : ident → Prop} {Q : ident → signature → Prop}

theorem cmpu_ne_zero_ok {e} (h : CsOk P e) : CsOk P (Cshmgen.make_cmpu_ne_zero e) := by
  unfold Cshmgen.make_cmpu_ne_zero; split <;> simp_all [CsOk, Cshmgen.make_intconst]

theorem cast_int_ok {e} (sz si) (h : CsOk P e) : CsOk P (Cshmgen.make_cast_int e sz si) := by
  unfold Cshmgen.make_cast_int; split <;> simp_all [CsOk, cmpu_ne_zero_ok]

/-- Proves `CsOk P e` for `e` built by constructors and pure helpers. -/
macro "csgoal" : tactic => `(tactic| repeat' (first
  | assumption
  | trivial
  | apply And.intro
  | apply cast_int_ok
  | apply cmpu_ne_zero_ok
  | split
  | simp only [CsOk, Cshmgen.make_intconst, Cshmgen.make_longconst,
      Cshmgen.make_floatconst, Cshmgen.make_singleconst, Cshmgen.make_singleoffloat,
      Cshmgen.make_floatofsingle, Cshmgen.make_floatofint, Cshmgen.make_singleofint,
      Cshmgen.make_intoffloat, Cshmgen.make_intofsingle, Cshmgen.make_longofint,
      Cshmgen.make_floatoflong, Cshmgen.make_singleoflong, Cshmgen.make_longoffloat,
      Cshmgen.make_longofsingle, Cshmgen.make_cmp_ptr, Cshmgen.make_ptrofsconst]))

/-- Closes `CsOk P r` from `H : make_X … = .OK r` after unfolding `make_X`. -/
macro "csfin" H:ident : tactic => `(tactic| (
  repeat' (first | split at $H:ident | dsimp only at $H:ident)
  all_goals first
    | (cases $H:ident; done)
    | (cases $H:ident; csgoal; done)))

/-- As `csfin`, also closing subgoals with hypotheses (lemmas put in context). -/
macro "csfin'" H:ident : tactic => `(tactic| (
  repeat' (first | split at $H:ident | dsimp only at $H:ident)
  all_goals first
    | (cases $H:ident; done)
    | (cases $H:ident; csgoal; done)
    | (cases $H:ident; csgoal; all_goals solve_by_elim (maxDepth := 6))
    | solve_by_elim (maxDepth := 6)))

theorem make_cast_ok {t1 t2 e r} (H : Cshmgen.make_cast t1 t2 e = .OK r) (h : CsOk P e) :
    CsOk P r := by
  unfold Cshmgen.make_cast at H; csfin H

theorem make_boolean_ok {e} (ty) (h : CsOk P e) : CsOk P (Cshmgen.make_boolean e ty) := by
  unfold Cshmgen.make_boolean; csgoal

theorem make_notbool_ok {e ty r} (H : Cshmgen.make_notbool e ty = .OK r) (h : CsOk P e) :
    CsOk P r := by unfold Cshmgen.make_notbool at H; csfin H
theorem make_neg_ok {e ty r} (H : Cshmgen.make_neg e ty = .OK r) (h : CsOk P e) :
    CsOk P r := by unfold Cshmgen.make_neg at H; csfin H
theorem make_absfloat_ok {e ty r} (H : Cshmgen.make_absfloat e ty = .OK r) (h : CsOk P e) :
    CsOk P r := by unfold Cshmgen.make_absfloat at H; csfin H
theorem make_notint_ok {e ty r} (H : Cshmgen.make_notint e ty = .OK r) (h : CsOk P e) :
    CsOk P r := by unfold Cshmgen.make_notint at H; csfin H

theorem make_binarith_ok {o1 o2 o3 o4 o5 o6 e1 t1 e2 t2 r}
    (H : Cshmgen.make_binarith o1 o2 o3 o4 o5 o6 e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by
  unfold Cshmgen.make_binarith at H; have := @make_cast_ok P; csfin' H

theorem make_binarith_int_ok {o1 o2 o3 o4 e1 t1 e2 t2 r}
    (H : Cshmgen.make_binarith_int o1 o2 o3 o4 e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by
  unfold Cshmgen.make_binarith_int at H; have := @make_cast_ok P; csfin' H

theorem make_add_ptr_int_ok {ce ty si e1 e2 r}
    (H : Cshmgen.make_add_ptr_int ce ty si e1 e2 = .OK r) (h1 : CsOk P e1) (h2 : CsOk P e2) :
    CsOk P r := by unfold Cshmgen.make_add_ptr_int at H; csfin H

theorem make_add_ptr_long_ok {ce ty e1 e2 r}
    (H : Cshmgen.make_add_ptr_long ce ty e1 e2 = .OK r) (h1 : CsOk P e1) (h2 : CsOk P e2) :
    CsOk P r := by unfold Cshmgen.make_add_ptr_long at H; csfin H

theorem make_add_ok {ce e1 t1 e2 t2 r} (H : Cshmgen.make_add ce e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by
  unfold Cshmgen.make_add at H
  have := @make_add_ptr_int_ok P; have := @make_add_ptr_long_ok P; have := @make_binarith_ok P; csfin' H

theorem make_sub_ok {ce e1 t1 e2 t2 r} (H : Cshmgen.make_sub ce e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by
  unfold Cshmgen.make_sub at H; have := @make_binarith_ok P; csfin' H

theorem make_shl_ok {e1 t1 e2 t2 r} (H : Cshmgen.make_shl e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by unfold Cshmgen.make_shl at H; csfin H
theorem make_shr_ok {e1 t1 e2 t2 r} (H : Cshmgen.make_shr e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by unfold Cshmgen.make_shr at H; csfin H

theorem make_cmp_ok {c e1 t1 e2 t2 r} (H : Cshmgen.make_cmp c e1 t1 e2 t2 = .OK r)
    (h1 : CsOk P e1) (h2 : CsOk P e2) : CsOk P r := by
  unfold Cshmgen.make_cmp at H; have := @make_binarith_ok P; csfin' H

theorem transl_unop_ok {op a ta r} (H : Cshmgen.transl_unop op a ta = .OK r) (h : CsOk P a) :
    CsOk P r := by
  unfold Cshmgen.transl_unop at H
  split at H
  · exact make_notbool_ok H h
  · exact make_notint_ok H h
  · exact make_neg_ok H h
  · exact make_absfloat_ok H h

theorem transl_binop_ok {ce op a ta b tb r} (H : Cshmgen.transl_binop ce op a ta b tb = .OK r)
    (ha : CsOk P a) (hb : CsOk P b) : CsOk P r := by
  unfold Cshmgen.transl_binop at H
  split at H
  all_goals first
    | exact make_add_ok H ha hb
    | exact make_sub_ok H ha hb
    | exact make_binarith_ok H ha hb
    | exact make_binarith_int_ok H ha hb
    | exact make_shl_ok H ha hb
    | exact make_shr_ok H ha hb
    | exact make_cmp_ok H ha hb

theorem make_extract_bitfield_ok {sz sg pos w a r}
    (H : Cshmgen.make_extract_bitfield sz sg pos w a = .OK r) (h : CsOk P a) : CsOk P r := by
  unfold Cshmgen.make_extract_bitfield at H; csfin H

theorem make_load_ok {a ty bf r} (H : Cshmgen.make_load a ty bf = .OK r) (h : CsOk P a) :
    CsOk P r := by
  unfold Cshmgen.make_load at H; have := @make_extract_bitfield_ok P; csfin' H

theorem make_field_access_ok {ce ty f a r bf}
    (H : Cshmgen.make_field_access ce ty f a = .OK (r, bf)) (h : CsOk P a) : CsOk P r := by
  unfold Cshmgen.make_field_access at H; csfin H


theorem make_store_ok {ce a ty bf rhs r} (H : Cshmgen.make_store ce a ty bf rhs = .OK r)
    (ha : CsOk P a) (hr : CsOk P rhs) : CsOkS P Q r := by
  unfold Cshmgen.make_store at H
  repeat' (first | split at H | dsimp only at H)
  all_goals first
    | (cases H; done)
    | (cases H; simp only [CsOkS]; exact ⟨ha, hr⟩)
    | skip
  · unfold Cshmgen.make_memcpy at H
    split at H
    · cases H
    · cases H
      simp only [CsOkS, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> assumption
  · unfold Cshmgen.make_store_bitfield at H
    split at H
    · cases H
      simp only [CsOkS]
      refine ⟨ha, ?_⟩
      csgoal
    · cases H

theorem csCall_of_ok {sg e} (h : CsOk P e) : CsCall P Q sg e := by
  cases e <;> first | exact .inl h | exact h

theorem make_funcall_ok {x tres sg fn args} (hf : CsCall P Q sg fn)
    (ha : ∀ a ∈ args, CsOk P a) :
    CsOkS P Q (Cshmgen.make_funcall x tres sg fn args) := by
  unfold Cshmgen.make_funcall
  split
  · simp only [CsOkS]
    refine ⟨⟨hf, ha⟩, ?_⟩
    unfold Cshmgen.make_normalization
    split <;> simp [CsOk]
  · simp only [CsOkS]; exact ⟨hf, ha⟩

end

/-! ## Clight: global variables named by expressions -/

section Clight
variable (P : ident → Prop) (Q : ident → signature → Prop)

/-- Every `Evar` of `e` names an identifier satisfying `P`. -/
def ClOk : Clight.expr → Prop
  | .Evar id _ => P id
  | .Econst_int _ _ | .Econst_float _ _ | .Econst_single _ _ | .Econst_long _ _
  | .Etempvar _ _ | .Esizeof _ _ | .Ealignof _ _ => True
  | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _ | .Efield a _ _ => ClOk a
  | .Ebinop _ a b _ => ClOk a ∧ ClOk b

/-- The callee `f` of a call with arguments `args`: a function-typed `Evar`
names an identifier satisfying `P`, or the call passes as many arguments as
the type has parameters and `Q` holds of the type's signature; any other
callee satisfies `ClOk P`. -/
def ClCallOk (f : Clight.expr) (args : List Clight.expr) : Prop :=
  match f with
  | .Evar id (.Tfunction targs tres cc) =>
      P id ∨ (args.length = targs.length ∧ Q id (Ctypes.signature_of_type targs tres cc))
  | f => ClOk P f

mutual
  def ClOkS : Clight.statement → Prop
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => True
    | .Sassign a b => ClOk P a ∧ ClOk P b
    | .Sset _ a | .Sreturn (some a) => ClOk P a
    | .Scall _ f args => ClCallOk P Q f args ∧ ∀ a ∈ args, ClOk P a
    | .Sbuiltin _ _ _ args => ∀ a ∈ args, ClOk P a
    | .Ssequence s1 s2 | .Sloop s1 s2 => ClOkS s1 ∧ ClOkS s2
    | .Sifthenelse a s1 s2 => ClOk P a ∧ ClOkS s1 ∧ ClOkS s2
    | .Sswitch a ls => ClOk P a ∧ ClOkLS ls
    | .Slabel _ s => ClOkS s

  def ClOkLS : Clight.labeled_statements → Prop
    | .LSnil => True
    | .LScons _ s rest => ClOkS s ∧ ClOkLS rest
end

end Clight

section
variable {P : ident → Prop} {Q : ident → signature → Prop}

mutual
theorem cshm_expr_ok (ce : Ctypes.composite_env) :
    ∀ (e : Clight.expr) {r : Csharpminor.expr}, ClOk P e → Cshmgen.transl_expr ce e = .OK r →
      CsOk P r
  | .Econst_int _ _, _, _, H | .Econst_float _ _, _, _, H | .Econst_single _ _, _, _, H
  | .Econst_long _ _, _, _, H | .Etempvar _ _, _, _, H => by
      simp only [Cshmgen.transl_expr] at H; cases H; simp [CsOk, Cshmgen.make_intconst,
        Cshmgen.make_floatconst, Cshmgen.make_singleconst, Cshmgen.make_longconst]
  | .Esizeof _ _, _, _, H | .Ealignof _ _, _, _, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · cases H; csgoal
  | .Evar id _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      exact make_load_ok H h
  | .Ederef b _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · exact make_load_ok H (cshm_expr_ok ce b h (by assumption))
  | .Eaddrof b _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · cases H; exact cshm_lvalue_ok ce b h (by assumption)
      · cases H
  | .Eunop _ b _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · exact transl_unop_ok H (cshm_expr_ok ce b h (by assumption))
  | .Ecast b _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · exact make_cast_ok H (cshm_expr_ok ce b h (by assumption))
  | .Ebinop _ b c _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · rename_i tb hb
        split at H
        · cases H
        · rename_i tc hc
          exact transl_binop_ok H (cshm_expr_ok ce b h.1 hb) (cshm_expr_ok ce c h.2 hc)
  | .Efield b _ _, _, h, H => by
      simp only [Cshmgen.transl_expr] at H
      split at H
      · cases H
      · rename_i tb hb
        split at H
        · cases H
        · rename_i addr bf hf
          exact make_load_ok H (make_field_access_ok hf (cshm_expr_ok ce b h hb))

theorem cshm_lvalue_ok (ce : Ctypes.composite_env) :
    ∀ (e : Clight.expr) {r : Csharpminor.expr} {bf : Ctypes.bitfield}, ClOk P e →
      Cshmgen.transl_lvalue ce e = .OK (r, bf) → CsOk P r
  | .Evar id _, _, _, h, H => by
      simp only [Cshmgen.transl_lvalue] at H; cases H; exact h
  | .Ederef b _, _, _, h, H => by
      simp only [Cshmgen.transl_lvalue] at H
      split at H
      · cases H
      · cases H; exact cshm_expr_ok ce b h (by assumption)
  | .Efield b _ _, _, _, h, H => by
      simp only [Cshmgen.transl_lvalue] at H
      split at H
      · cases H
      · exact make_field_access_ok H (cshm_expr_ok ce b h (by assumption))
  | .Econst_int _ _, _, _, _, H | .Econst_float _ _, _, _, _, H
  | .Econst_single _ _, _, _, _, H | .Econst_long _ _, _, _, _, H
  | .Etempvar _ _, _, _, _, H | .Esizeof _ _, _, _, _, H | .Ealignof _ _, _, _, _, H
  | .Eaddrof _ _, _, _, _, H | .Eunop _ _ _, _, _, _, H | .Ebinop _ _ _ _, _, _, _, H
  | .Ecast _ _, _, _, _, H => by simp only [Cshmgen.transl_lvalue] at H; cases H
end

theorem cshm_arglist_ok (ce : Ctypes.composite_env) :
    ∀ (al : List Clight.expr) (tys : List Ctypes.type) {r : List Csharpminor.expr},
      (∀ a ∈ al, ClOk P a) → Cshmgen.transl_arglist ce al tys = .OK r → ∀ a ∈ r, CsOk P a
  | [], [], _, _, H => by simp only [Cshmgen.transl_arglist] at H; cases H; simp
  | [], _ :: _, _, _, H => by simp only [Cshmgen.transl_arglist] at H; cases H
  | a :: al, ty :: tys, _, h, H => by
      simp only [Cshmgen.transl_arglist] at H
      split at H
      · cases H
      · rename_i ta hta
        split at H
        · cases H
        · rename_i ta' hta'
          split at H
          · cases H
          · rename_i tl htl
            cases H
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact make_cast_ok hta' (cshm_expr_ok ce a (h a List.mem_cons_self) hta)
            · exact cshm_arglist_ok ce al tys (fun b hb => h b (List.mem_cons_of_mem _ hb)) htl x hx
  | a :: al, [], _, h, H => by
      simp only [Cshmgen.transl_arglist] at H
      split at H
      · cases H
      · rename_i ta hta
        split at H
        · cases H
        · rename_i ta' hta'
          split at H
          · cases H
          · rename_i tl htl
            cases H
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact make_cast_ok hta' (cshm_expr_ok ce a (h a List.mem_cons_self) hta)
            · exact cshm_arglist_ok ce al [] (fun b hb => h b (List.mem_cons_of_mem _ hb)) htl x hx

theorem clCall_of_ok {f args} (h : ClOk P f) : ClCallOk P Q f args := by
  unfold ClCallOk; split
  · exact .inl h
  · exact h

theorem clCall_cases {f args} (h : ClCallOk P Q f args) :
    ClOk P f ∨ ∃ id targs tres cc, f = .Evar id (.Tfunction targs tres cc) ∧
      args.length = targs.length ∧ Q id (Ctypes.signature_of_type targs tres cc) := by
  unfold ClCallOk at h; split at h
  · rcases h with h | ⟨hl, hq⟩
    · exact .inl h
    · exact .inr ⟨_, _, _, _, rfl, hl, hq⟩
  · exact .inl h

theorem typlist_of_arglist_len : ∀ (cl : List Clight.expr) (targs : List Ctypes.type),
    cl.length = targs.length → Cshmgen.typlist_of_arglist cl targs = targs.map Ctypes.argtype_of_type
  | [], [], _ => rfl
  | _ :: cl, t :: ts, h => by
      simp only [Cshmgen.typlist_of_arglist, List.map_cons]
      rw [typlist_of_arglist_len cl ts (by simpa using h)]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

mutual
theorem cshm_stmt_ok (ce : Ctypes.composite_env) (tyret : Ctypes.type) :
    ∀ (nbrk ncnt : Nat) (s : Clight.statement) {r : Csharpminor.stmt}, ClOkS P Q s →
      Cshmgen.transl_statement ce tyret nbrk ncnt s = .OK r → CsOkS P Q r
  | _, _, .Sskip, _, _, H | _, _, .Sbreak, _, _, H | _, _, .Scontinue, _, _, H
  | _, _, .Sgoto _, _, _, H | _, _, .Sreturn none, _, _, H => by
      simp only [Cshmgen.transl_statement] at H; cases H; simp [CsOkS]
  | _, _, .Sassign b c, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · rename_i tb bf htb
        split at H
        · cases H
        · rename_i tc htc
          split at H
          · cases H
          · rename_i tc' htc'
            exact make_store_ok H (cshm_lvalue_ok ce b h.1 htb)
              (make_cast_ok htc' (cshm_expr_ok ce c h.2 htc))
  | _, _, .Sset _ b, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · cases H; exact cshm_expr_ok ce b h (by assumption)
  | _, _, .Scall _ b cl, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      all_goals first
        | cases H
        | (split at H
           · cases H
           · rename_i tb htb
             split at H
             · cases H
             · rename_i tcl htcl
               cases H
               refine make_funcall_ok ?_ (cshm_arglist_ok ce cl _ h.2 htcl)
               rcases clCall_cases h.1 with h1 | ⟨id, targs', tres', cc', rfl, hl, hq⟩
               · exact csCall_of_ok (cshm_expr_ok ce b h1 htb)
               · rename_i hty
                 simp only [Clight.typeof] at hty
                 cases hty
                 all_goals
                   simp only [Cshmgen.transl_expr, Cshmgen.make_load, Ctypes.access_mode] at htb
                   cases htb
                   refine .inr ?_
                   rw [typlist_of_arglist_len cl _ hl]
                   exact hq)
  | _, _, .Sbuiltin _ _ _ bl, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · cases H; exact cshm_arglist_ok ce bl _ h (by assumption)
  | nbrk, ncnt, .Ssequence s1 s2, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · split at H
        · cases H
        · cases H
          exact ⟨cshm_stmt_ok ce tyret nbrk ncnt s1 h.1 (by assumption),
            cshm_stmt_ok ce tyret nbrk ncnt s2 h.2 (by assumption)⟩
  | nbrk, ncnt, .Sifthenelse e s1 s2, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · rename_i te hte
        split at H
        · cases H
        · rename_i t1 h1
          split at H
          · cases H
          · rename_i t2 h2
            cases H
            exact ⟨make_boolean_ok _ (cshm_expr_ok ce e h.1 hte),
              cshm_stmt_ok ce tyret nbrk ncnt s1 h.2.1 h1, cshm_stmt_ok ce tyret nbrk ncnt s2 h.2.2 h2⟩
  | nbrk, ncnt, .Sloop s1 s2, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · rename_i t1 h1
        split at H
        · cases H
        · rename_i t2 h2
          cases H
          simp only [CsOkS]
          exact ⟨cshm_stmt_ok ce tyret _ _ s1 h.1 h1, cshm_stmt_ok ce tyret _ _ s2 h.2 h2⟩
  | _, _, .Sreturn (some e), _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · split at H
        · cases H
        · cases H
          exact make_cast_ok (by assumption) (cshm_expr_ok ce e h (by assumption))
  | nbrk, ncnt, .Sswitch a sl, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · rename_i ta hta
        split at H
        · cases H
        · rename_i tsl htsl
          have h1 := cshm_expr_ok ce a h.1 hta
          have h2 := cshm_lblstmt_ok ce tyret _ _ sl h.2 htsl
          split at H <;> cases H <;> exact ⟨h1, h2⟩
  | nbrk, ncnt, .Slabel _ s1, _, h, H => by
      simp only [Cshmgen.transl_statement] at H
      split at H
      · cases H
      · rename_i ts hts
        cases H; simp only [CsOkS]; exact cshm_stmt_ok ce tyret nbrk ncnt s1 h hts

theorem cshm_lblstmt_ok (ce : Ctypes.composite_env) (tyret : Ctypes.type) :
    ∀ (nbrk ncnt : Nat) (ls : Clight.labeled_statements) {r : Csharpminor.lbl_stmt},
      ClOkLS P Q ls → Cshmgen.transl_lbl_stmt ce tyret nbrk ncnt ls = .OK r → CsOkLS P Q r
  | _, _, .LSnil, _, _, H => by simp only [Cshmgen.transl_lbl_stmt] at H; cases H; trivial
  | nbrk, ncnt, .LScons _ s rest, _, h, H => by
      simp only [Cshmgen.transl_lbl_stmt] at H
      split at H
      · cases H
      · split at H
        · cases H
        · cases H
          exact ⟨cshm_stmt_ok ce tyret nbrk ncnt s h.1 (by assumption),
            cshm_lblstmt_ok ce tyret nbrk ncnt rest h.2 (by assumption)⟩
end

end

/-! ## Cminorgen: Csharpminor `Eaddrof`s become the only symbol addresses -/

open CompCert4Lean.Backend.Selectiontyping (cmAddrs AOk SelPrem notHelper agreesExt CIsHelper)
open CompCert4Lean.Cfrontend.CminorgenPremises (NoTailcall)

/-- The callee of a Cminor call with signature `sg`: a direct call
(`Selection.expr_is_addrof_ident`) is to a symbol satisfying `P` or `Q · sg`;
any other callee takes only symbol addresses satisfying `P`. -/
def CmCall (P : ident → Prop) (Q : ident → signature → Prop) (sg : signature)
    (f : Backend.Cminor.expr) : Prop :=
  match Backend.Selection.expr_is_addrof_ident f with
  | some id => P id ∨ Q id sg
  | none => ∀ id ∈ cmAddrs f, P id

/-- Every expression of the Cminor statement `s` takes only symbol addresses
satisfying `P`, except direct callees, which satisfy `P` or `Q`. -/
def CmOkS (P : ident → Prop) (Q : ident → signature → Prop) : Backend.Cminor.stmt → Prop
  | .Sassign _ a | .Sreturn (some a) | .Sswitch _ a _ _ => ∀ id ∈ cmAddrs a, P id
  | .Sstore _ a b => (∀ id ∈ cmAddrs a, P id) ∧ ∀ id ∈ cmAddrs b, P id
  | .Scall _ sg f args => CmCall P Q sg f ∧ ∀ a ∈ args, ∀ id ∈ cmAddrs a, P id
  | .Stailcall _ f args => (∀ id ∈ cmAddrs f, P id) ∧ ∀ a ∈ args, ∀ id ∈ cmAddrs a, P id
  | .Sbuiltin _ _ args => ∀ a ∈ args, ∀ id ∈ cmAddrs a, P id
  | .Sseq s1 s2 => CmOkS P Q s1 ∧ CmOkS P Q s2
  | .Sifthenelse a s1 s2 => (∀ id ∈ cmAddrs a, P id) ∧ CmOkS P Q s1 ∧ CmOkS P Q s2
  | .Sloop s | .Sblock s | .Slabel _ s => CmOkS P Q s
  | .Sskip | .Sexit _ | .Sreturn none | .Sgoto _ => True

/-- Calls that Selection turns into builtins use the builtin's signature
(the part of `SelPrem` that the frontend does not guarantee). -/
def BuiltinSigs (dm : CompCert4Lean.Lib.Maps.PTree.t Backend.Selection.globdef) :
    Backend.Cminor.stmt → Prop
  | .Scall _ sg fn _ => ∀ ef, Backend.Selection.classify_call dm fn = .Call_builtin ef →
      ef_sig ef = sg
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => BuiltinSigs dm s1 ∧ BuiltinSigs dm s2
  | .Sloop s | .Sblock s | .Slabel _ s => BuiltinSigs dm s
  | _ => True

theorem selPrem_of {ok : ident → Bool} {ext : ident → signature → Bool} {dm}
    (hoe : ∀ id sg, ok id = true → ext id sg = true) :
    ∀ s : Backend.Cminor.stmt, CmOkS (fun id => ok id = true) (fun id sg => ext id sg = true) s →
      NoTailcall s → BuiltinSigs dm s → SelPrem ok ext dm s
  | .Sskip, _, _, _ | .Sexit _, _, _, _ | .Sreturn none, _, _, _ | .Sgoto _, _, _, _ => trivial
  | .Sassign _ _, h, _, _ | .Sreturn (some _), h, _, _ | .Sswitch _ _ _ _, h, _, _ => h
  | .Sstore _ _ _, h, _, _ => h
  | .Scall _ sg fn _, h, _, hb => by
      refine ⟨?_, h.2, hb⟩
      have h1 := h.1
      unfold CmCall at h1
      unfold Backend.Selectiontyping.CallOk
      split at h1
      · rename_i id hid
        rw [hid]
        rcases h1 with h1 | h1
        · exact hoe id sg h1
        · exact h1
      · rename_i hid
        rw [hid]
        exact h1
  | .Stailcall _ _ _, _, ht, _ => ht.elim
  | .Sbuiltin _ _ _, h, _, _ => h
  | .Sseq s1 s2, h, ht, hb =>
      ⟨selPrem_of hoe s1 h.1 ht.1 hb.1, selPrem_of hoe s2 h.2 ht.2 hb.2⟩
  | .Sifthenelse _ s1 s2, h, ht, hb =>
      ⟨h.1, selPrem_of hoe s1 h.2.1 ht.1 hb.1, selPrem_of hoe s2 h.2.2 ht.2 hb.2⟩
  | .Sloop s, h, ht, hb | .Sblock s, h, ht, hb | .Slabel _ s, h, ht, hb => selPrem_of hoe s h ht hb

section
variable {P : ident → Prop} {Q : ident → signature → Prop}

theorem cm_expr_ok (cenv : Cminorgen.compilenv) :
    ∀ (e : Csharpminor.expr) {te}, CsOk P e → Cminorgen.transl_expr cenv e = .OK te →
      ∀ id ∈ cmAddrs te, P id
  | .Evar _, _, _, H => by simp only [Cminorgen.transl_expr] at H; cases H; simp [cmAddrs]
  | .Eaddrof id, _, h, H => by
      simp only [Cminorgen.transl_expr] at H; cases H
      unfold Cminorgen.var_addr
      split <;> simp_all [cmAddrs, CsOk]
  | .Econst c, _, _, H => by
      simp only [Cminorgen.transl_expr] at H; cases H
      cases c <;> simp [Cminorgen.transl_constant, cmAddrs]
  | .Eunop _ a, _, h, H => by
      simp only [Cminorgen.transl_expr] at H
      split at H
      · cases H
      · rename_i t ht; cases H; have := cm_expr_ok cenv a h ht; exact this
  | .Eload _ a, _, h, H => by
      simp only [Cminorgen.transl_expr] at H
      split at H
      · cases H
      · rename_i t ht; cases H; have := cm_expr_ok cenv a h ht; exact this
  | .Ebinop _ a b, _, h, H => by
      simp only [Cminorgen.transl_expr] at H
      split at H
      · cases H
      · rename_i t ht
        split at H
        · cases H
        · rename_i t' ht'
          cases H
          intro id hid
          simp only [cmAddrs, List.mem_append] at hid
          rcases hid with hid | hid
          · exact cm_expr_ok cenv a h.1 ht id hid
          · exact cm_expr_ok cenv b h.2 ht' id hid

theorem cm_exprlist_ok (cenv : Cminorgen.compilenv) :
    ∀ (el : List Csharpminor.expr) {tl}, (∀ a ∈ el, CsOk P a) →
      Cminorgen.transl_exprlist cenv el = .OK tl → ∀ a ∈ tl, ∀ id ∈ cmAddrs a, P id
  | [], _, _, H => by simp only [Cminorgen.transl_exprlist] at H; cases H; simp
  | e :: el, _, h, H => by
      simp only [Cminorgen.transl_exprlist] at H
      split at H
      · cases H
      · rename_i t ht
        split at H
        · cases H
        · rename_i tl htl
          cases H
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact cm_expr_ok cenv e (h e List.mem_cons_self) ht
          · exact cm_exprlist_ok cenv el (fun b hb => h b (List.mem_cons_of_mem _ hb)) htl a ha

theorem addrof_none (cenv : Cminorgen.compilenv) :
    ∀ (e : Csharpminor.expr) {te}, (∀ id, e ≠ .Eaddrof id) → Cminorgen.transl_expr cenv e = .OK te →
      Backend.Selection.expr_is_addrof_ident te = none
  | .Eaddrof id, _, hn, _ => absurd rfl (hn id)
  | .Evar _, _, _, H => by simp only [Cminorgen.transl_expr] at H; cases H; rfl
  | .Econst c, _, _, H => by
      simp only [Cminorgen.transl_expr] at H; cases H
      cases c <;> rfl
  | .Eunop _ _, _, _, H | .Eload _ _, _, _, H => by
      simp only [Cminorgen.transl_expr] at H
      split at H
      · cases H
      · cases H; rfl
  | .Ebinop _ _ _, _, _, H => by
      simp only [Cminorgen.transl_expr] at H
      split at H
      · cases H
      · split at H
        · cases H
        · cases H; rfl

theorem cm_call_ok (cenv : Cminorgen.compilenv) {sg} (e : Csharpminor.expr) {te}
    (h : CsCall P Q sg e) (H : Cminorgen.transl_expr cenv e = .OK te) : CmCall P Q sg te := by
  by_cases he : ∃ id, e = .Eaddrof id
  · obtain ⟨id, rfl⟩ := he
    simp only [Cminorgen.transl_expr] at H; cases H
    unfold Cminorgen.var_addr
    split
    · exact fun x hx => by simp [cmAddrs] at hx
    · exact h
  · have hn : ∀ id, e ≠ .Eaddrof id := fun id h' => he ⟨id, h'⟩
    have hok : CsOk P e := by cases e <;> first | exact absurd rfl (hn _) | exact h
    unfold CmCall
    rw [addrof_none cenv e hn H]
    exact cm_expr_ok cenv e hok H

mutual
theorem cm_stmt_ok (cenv : Cminorgen.compilenv) :
    ∀ (xenv : Cminorgen.exit_env) (s : Csharpminor.stmt) {s'}, CsOkS P Q s →
      Cminorgen.transl_stmt cenv xenv s = .OK s' → CmOkS P Q s'
  | _, .Sskip, _, _, H | _, .Sexit _, _, _, H | _, .Sreturn none, _, _, H
  | _, .Sgoto _, _, _, H => by simp only [Cminorgen.transl_stmt] at H; cases H; trivial
  | _, .Sset _ e, _, h, H | _, .Sreturn (some e), _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t ht; cases H; exact cm_expr_ok cenv e h ht
  | _, .Sstore _ a b, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t ht
        split at H
        · cases H
        · rename_i t' ht'
          cases H; exact ⟨cm_expr_ok cenv a h.1 ht, cm_expr_ok cenv b h.2 ht'⟩
  | _, .Scall _ _ f args, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t ht
        split at H
        · cases H
        · rename_i t' ht'
          cases H; exact ⟨cm_call_ok cenv f h.1 ht, cm_exprlist_ok cenv args h.2 ht'⟩
  | _, .Sbuiltin _ _ args, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t' ht'; cases H; exact cm_exprlist_ok cenv args h ht'
  | xenv, .Sseq s1 s2, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        split at H
        · cases H
        · rename_i t2 h2
          cases H
          exact ⟨cm_stmt_ok cenv xenv s1 h.1 h1, cm_stmt_ok cenv xenv s2 h.2 h2⟩
  | xenv, .Sifthenelse e s1 s2, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i te hte
        split at H
        · cases H
        · rename_i t1 h1
          split at H
          · cases H
          · rename_i t2 h2
            cases H
            exact ⟨cm_expr_ok cenv e h.1 hte, cm_stmt_ok cenv xenv s1 h.2.1 h1,
              cm_stmt_ok cenv xenv s2 h.2.2 h2⟩
  | xenv, .Sloop s, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t h1; cases H; have := cm_stmt_ok cenv xenv s h h1; exact this
  | xenv, .Sblock s, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t h1; cases H; have := cm_stmt_ok cenv (true :: xenv) s h h1; exact this
  | xenv, .Slabel _ s, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i t h1; cases H; have := cm_stmt_ok cenv xenv s h h1; exact this
  | xenv, .Sswitch _ e cases, _, h, H => by
      simp only [Cminorgen.transl_stmt] at H
      split at H
      · cases H
      · rename_i te hte
        exact cm_lblstmt_ok cenv _ cases (.Sswitch _ te _ _) h.2 (cm_expr_ok cenv e h.1 hte) H

theorem cm_lblstmt_ok (cenv : Cminorgen.compilenv) :
    ∀ (xenv : Cminorgen.exit_env) (ls : Csharpminor.lbl_stmt) (body : Backend.Cminor.stmt) {s'},
      CsOkLS P Q ls → CmOkS P Q body → Cminorgen.transl_lblstmt cenv xenv ls body = .OK s' →
      CmOkS P Q s'
  | _, .LSnil, _, _, _, hb, H => by
      simp only [Cminorgen.transl_lblstmt] at H; cases H; exact ⟨hb, trivial⟩
  | xenv, .LScons _ s rest, body, _, h, hb, H => by
      simp only [Cminorgen.transl_lblstmt] at H
      split at H
      · cases H
      · rename_i t h1
        exact cm_lblstmt_ok cenv xenv.tail rest (.Sseq (.Sblock body) t) h.2
          ⟨hb, cm_stmt_ok cenv xenv s h.1 h1⟩ H
end

theorem cm_function_ok {f : Csharpminor.function} {f'}
    (h : CsOkS P Q f.fn_body) (H : Cminorgen.transl_function f = .OK f') : CmOkS P Q f'.fn_body := by
  unfold Cminorgen.transl_function at H
  dsimp only at H
  split at H
  · unfold Cminorgen.transl_funbody at H
    split at H
    · cases H
    · rename_i body hb
      cases H
      exact cm_stmt_ok _ _ _ h hb
  · cases H

end

/-! ## Cshmgen and SimplLocals functions -/

section
variable {P : ident → Prop} {Q : ident → signature → Prop}

theorem cshm_function_ok {ce : Ctypes.composite_env} {f : Clight.function} {tf}
    (h : ClOkS P Q f.fn_body) (H : Cshmgen.transl_function ce f = .OK tf) : CsOkS P Q tf.fn_body := by
  unfold Cshmgen.transl_function at H
  split at H
  · cases H
  · rename_i tb hb
    split at H
    · cases H
    · cases H; exact cshm_stmt_ok ce _ 1 0 _ h hb

open CompCert4Lean.Cfrontend.SimplLocals in
theorem simpl_expr_ok (cenv : compilenv) :
    ∀ (a : Clight.expr), ClOk P a → ClOk P (simpl_expr cenv a)
  | .Evar id _, h => by
      simp only [simpl_expr]; split <;> simp_all [ClOk]
  | .Econst_int _ _, _ | .Econst_float _ _, _ | .Econst_single _ _, _ | .Econst_long _ _, _
  | .Etempvar _ _, _ | .Esizeof _ _, _ | .Ealignof _ _, _ => by simp [simpl_expr, ClOk]
  | .Ederef a _, h | .Eaddrof a _, h | .Eunop _ a _, h | .Ecast a _, h | .Efield a _ _, h => by
      simp only [simpl_expr, ClOk] at h ⊢; exact simpl_expr_ok cenv a h
  | .Ebinop _ a b _, h => by
      simp only [simpl_expr, ClOk] at h ⊢; exact ⟨simpl_expr_ok cenv a h.1, simpl_expr_ok cenv b h.2⟩

open CompCert4Lean.Cfrontend.SimplLocals in
theorem simpl_exprlist_ok (cenv : compilenv) {al : List Clight.expr}
    (h : ∀ a ∈ al, ClOk P a) : ∀ a ∈ simpl_exprlist cenv al, ClOk P a := by
  intro a ha
  simp only [simpl_exprlist, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact simpl_expr_ok cenv b (h b hb)

open CompCert4Lean.Cfrontend.SimplLocals in
theorem simpl_call_ok (cenv : compilenv) {f : Clight.expr} {args : List Clight.expr}
    (h : ClCallOk P Q f args) : ClCallOk P Q (simpl_expr cenv f) (simpl_exprlist cenv args) := by
  rcases clCall_cases h with h | ⟨id, targs, tres, cc, rfl, hl, hq⟩
  · exact clCall_of_ok (simpl_expr_ok cenv f h)
  · simp only [simpl_expr]
    split
    · exact clCall_of_ok trivial
    · exact .inr ⟨by simp [simpl_exprlist, hl], hq⟩

open CompCert4Lean.Cfrontend.SimplLocals in
theorem make_cast_okL (a : Clight.expr) (ty) (h : ClOk P a) :
    ClOk P (SimplLocals.make_cast a ty) := by
  unfold SimplLocals.make_cast; split <;> simp_all [ClOk]

open CompCert4Lean.Cfrontend.SimplLocals in
mutual
theorem simpl_stmt_cl (cfg : CompCert4Lean.Config.CompilerConfig) (cenv : compilenv) :
    ∀ (s : Clight.statement) {s'}, ClOkS P Q s → simpl_stmt cfg cenv s = .OK s' → ClOkS P Q s'
  | .Sskip, _, _, H | .Sbreak, _, _, H | .Scontinue, _, _, H | .Sgoto _, _, _, H => by
      simp only [simpl_stmt] at H; cases H; trivial
  | .Sassign a b, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
        unfold Sset_debug
        split
        · simp only [ClOkS, Sdebug_temp]
          refine ⟨make_cast_okL _ _ (simpl_expr_ok cenv b h.2), ?_⟩
          simp [ClOk]
        · exact make_cast_okL _ _ (simpl_expr_ok cenv b h.2)
      · cases H; exact ⟨simpl_expr_ok cenv a h.1, simpl_expr_ok cenv b h.2⟩
  | .Sset _ a, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · cases H; exact simpl_expr_ok cenv a h
  | .Scall _ f args, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · cases H; exact ⟨simpl_call_ok cenv h.1, simpl_exprlist_ok cenv h.2⟩
  | .Sbuiltin _ _ _ args, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · cases H; exact simpl_exprlist_ok cenv h
  | .Ssequence s1 s2, _, h, H | .Sloop s1 s2, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        split at H
        · cases H
        · rename_i t2 h2
          cases H
          exact ⟨simpl_stmt_cl cfg cenv s1 h.1 h1, simpl_stmt_cl cfg cenv s2 h.2 h2⟩
  | .Sifthenelse a s1 s2, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        split at H
        · cases H
        · rename_i t2 h2
          cases H
          exact ⟨simpl_expr_ok cenv a h.1, simpl_stmt_cl cfg cenv s1 h.2.1 h1,
            simpl_stmt_cl cfg cenv s2 h.2.2 h2⟩
  | .Sreturn none, _, _, H => by simp only [simpl_stmt] at H; cases H; trivial
  | .Sreturn (some a), _, h, H => by
      simp only [simpl_stmt] at H; cases H; exact simpl_expr_ok cenv a h
  | .Sswitch a ls, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        cases H; exact ⟨simpl_expr_ok cenv a h.1, simpl_lblstmt_cl cfg cenv ls h.2 h1⟩
  | .Slabel _ s, _, h, H => by
      simp only [simpl_stmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        cases H; have := simpl_stmt_cl cfg cenv s h h1; exact this

theorem simpl_lblstmt_cl (cfg : CompCert4Lean.Config.CompilerConfig) (cenv : compilenv) :
    ∀ (ls : Clight.labeled_statements) {ls'}, ClOkLS P Q ls → simpl_lblstmt cfg cenv ls = .OK ls' →
      ClOkLS P Q ls'
  | .LSnil, _, _, H => by simp only [simpl_lblstmt] at H; cases H; trivial
  | .LScons _ s rest, _, h, H => by
      simp only [simpl_lblstmt] at H
      split at H
      · cases H
      · rename_i t1 h1
        split at H
        · cases H
        · rename_i t2 h2
          cases H
          exact ⟨simpl_stmt_cl cfg cenv s h.1 h1, simpl_lblstmt_cl cfg cenv rest h.2 h2⟩
end

/-- SimplLocals keeps `ClOk` when parameters and locals satisfy `P`. -/
theorem simplLocals_function_cl (cfg : CompCert4Lean.Config.CompilerConfig)
    {f f' : Clight.function} (h : ClOkS P Q f.fn_body)
    (hv : ∀ x ∈ f.fn_params ++ f.fn_vars, P x.1)
    (H : SimplLocals.transf_function cfg f = .OK f') : ClOkS P Q f'.fn_body := by
  unfold SimplLocals.transf_function at H
  dsimp only at H
  split at H
  · split at H
    · cases H
    · rename_i body hb
      cases H
      have hbody := simpl_stmt_cl cfg _ _ h hb
      have hvars : ∀ s, ClOkS P Q s → ∀ vs : List (ident × Ctypes.type), (∀ x ∈ vs, P x.1) →
          ClOkS P Q (SimplLocals.add_debug_vars cfg vs s) := by
        intro s hs vs hvs
        unfold SimplLocals.add_debug_vars
        split
        · induction vs with
          | nil => exact hs
          | cons v vs ih =>
              simp only [List.foldr_cons]
              obtain ⟨id, ty⟩ := v
              simp only [List.mem_cons, forall_eq_or_imp] at hvs
              dsimp only [SimplLocals.add_debug_var]
              exact ⟨by simp [SimplLocals.Sdebug_var, ClOkS, ClOk, hvs.1], ih hvs.2⟩
        · exact hs
      have hparams : ∀ s, ClOkS P Q s → ∀ ps : List (ident × Ctypes.type), (∀ x ∈ ps, P x.1) →
          ClOkS P Q (SimplLocals.store_params (SimplLocals.cenv_for f) ps s) := by
        intro s hs ps hps
        induction ps with
        | nil => exact hs
        | cons p ps ih =>
            obtain ⟨id, ty⟩ := p
            simp only [List.mem_cons, forall_eq_or_imp] at hps
            simp only [SimplLocals.store_params]
            split
            · split
              · exact ⟨make_cast_okL _ _ trivial, ih hps.2⟩
              · exact ih hps.2
            · exact ⟨⟨hps.1, trivial⟩, ih hps.2⟩
      have hdp : ∀ s, ClOkS P Q s → ∀ ps : List (ident × Ctypes.type),
          ClOkS P Q (SimplLocals.add_debug_params cfg ps s) := by
        intro s hs ps
        unfold SimplLocals.add_debug_params
        split
        · induction ps with
          | nil => exact hs
          | cons p ps ih =>
              obtain ⟨id, ty⟩ := p
              simp only [List.foldr_cons, SimplLocals.add_debug_param]
              exact ⟨by simp [SimplLocals.Sdebug_temp, ClOkS, ClOk], ih⟩
        · exact hs
      refine hdp _ (hparams _ (hvars _ hbody _ ?_) _ ?_) _
      · intro x hx
        simp only [SimplLocals.remove_lifted, List.mem_filter] at hx
        exact hv x hx.1
      · intro x hx; exact hv x (List.mem_append_left _ hx)
  · cases H

end

/-! ## Csyntax: global variables named by expressions; SimplExpr -/

/-- The number of expressions of a Csyntax expression list. -/
def elLen : Csyntax.exprlist → Nat
  | .Enil => 0
  | .Econs _ al => elLen al + 1

/-- A global named by a Csyntax expression: an `Evar`, or the `Evar` callee
of a direct call, bare or under `Evalof` as C2C emits it (with its type and
the number of arguments). -/
inductive Ref where
  | var (x : ident)
  | call (x : ident) (ty : Ctypes.type) (n : Nat)

/-- `P` for an `Evar`; for a direct callee, `P` or, if it is function-typed,
the call passes as many arguments as there are parameters and `Q` holds of
the type's signature. -/
def RefOk (P : ident → Prop) (Q : ident → signature → Prop) : Ref → Prop
  | .var x => P x
  | .call x (.Tfunction targs tres cc) n =>
      P x ∨ (n = targs.length ∧ Q x (Ctypes.signature_of_type targs tres cc))
  | .call x _ _ => P x

/-- Executable `RefOk`. -/
def refOkB (pb : ident → Bool) (qb : ident → signature → Bool) : Ref → Bool
  | .var x => pb x
  | .call x (.Tfunction targs tres cc) n =>
      pb x || (decide (n = targs.length) && qb x (Ctypes.signature_of_type targs tres cc))
  | .call x _ _ => pb x

theorem refOkB_iff {P : ident → Prop} {Q : ident → signature → Prop} {pb qb}
    (hp : ∀ x, pb x = true ↔ P x) (hq : ∀ x sg, qb x sg = true ↔ Q x sg) (r : Ref) :
    refOkB pb qb r = true ↔ RefOk P Q r := by
  rcases r with x | ⟨x, t, n⟩
  · exact hp x
  · cases t <;> simp [refOkB, RefOk, hp, hq]

mutual
  /-- The globals named by a Csyntax expression. -/
  def evarsE : Csyntax.expr → List Ref
    | .Evar x _ => [.var x]
    | .Eval _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ => []
    | .Efield a _ _ | .Evalof a _ | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _
    | .Epostincr _ a _ | .Eparen a _ _ => evarsE a
    | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
    | .Eassignop _ a b _ _ | .Ecomma a b _ => evarsE a ++ evarsE b
    | .Econdition a b c _ => evarsE a ++ evarsE b ++ evarsE c
    | .Ecall (.Evar x ty) al _ | .Ecall (.Evalof (.Evar x ty) _) al _ =>
        .call x ty (elLen al) :: evarsEL al
    | .Ecall a al _ => evarsE a ++ evarsEL al
    | .Ebuiltin _ _ al _ => evarsEL al

  def evarsEL : Csyntax.exprlist → List Ref
    | .Enil => []
    | .Econs a al => evarsE a ++ evarsEL al
end

mutual
  /-- The globals named by a Csyntax statement. -/
  def evarsS : Csyntax.statement → List Ref
    | .Sskip | .Sbreak | .Scontinue | .Sreturn none | .Sgoto _ => []
    | .Sdo e | .Sreturn (some e) => evarsE e
    | .Ssequence s1 s2 => evarsS s1 ++ evarsS s2
    | .Sifthenelse e s1 s2 => evarsE e ++ evarsS s1 ++ evarsS s2
    | .Swhile e s | .Sdowhile e s => evarsE e ++ evarsS s
    | .Sfor s1 e s3 s4 => evarsS s1 ++ evarsE e ++ evarsS s3 ++ evarsS s4
    | .Sswitch e ls => evarsE e ++ evarsLS ls
    | .Slabel _ s => evarsS s

  def evarsLS : Csyntax.labeled_statements → List Ref
    | .LSnil => []
    | .LScons _ s rest => evarsS s ++ evarsLS rest
end

section
variable {P : ident → Prop} {Q : ident → signature → Prop}
open CompCert4Lean.Cfrontend.SimplExpr

/-- Every statement of `sl` satisfies `ClOkS P`. -/
def ClL (P : ident → Prop) (Q : ident → signature → Prop) (sl : List Clight.statement) : Prop :=
  ∀ s ∈ sl, ClOkS P Q s

@[simp] theorem clL_nil : ClL P Q [] := by simp [ClL]
@[simp] theorem clL_cons {s sl} : ClL P Q (s :: sl) ↔ ClOkS P Q s ∧ ClL P Q sl := by simp [ClL]
@[simp] theorem clL_append {a b} : ClL P Q (a ++ b) ↔ ClL P Q a ∧ ClL P Q b := by
  simp only [ClL, List.mem_append]
  constructor
  · intro h; exact ⟨fun s hs => h s (.inl hs), fun s hs => h s (.inr hs)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs
    · exact h2 s hs

theorem makeseq_ok {sl} (h : ClL P Q sl) : ClOkS P Q (makeseq sl) := by
  have : ∀ (l : List Clight.statement) (s : Clight.statement), ClOkS P Q s → ClL P Q l →
      ClOkS P Q (makeseq_rec s l) := by
    intro l
    induction l with
    | nil => intro s hs _; exact hs
    | cons s' l ih =>
        intro s hs hl
        simp only [clL_cons] at hl
        exact ih _ ⟨hs, hl.1⟩ hl.2
  exact this sl _ trivial h

theorem makeif_ok [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {a s1 s2} (ha : ClOk P a) (h1 : ClOkS P Q s1) (h2 : ClOkS P Q s2) :
    ClOkS P Q (makeif a s1 s2) := by
  unfold makeif
  repeat' split
  all_goals first | exact h1 | exact h2 | exact ⟨ha, h1, h2⟩

theorem do_set_ok : ∀ (sd : set_destination) {a}, ClOk P a → ClL P Q (do_set sd a)
  | .SDbase _ _ _, _, h => by simp only [do_set, clL_cons, clL_nil, and_true]; exact h
  | .SDcons _ _ _ sd, _, h => by
      simp only [do_set, clL_cons]; exact ⟨h, do_set_ok sd trivial⟩

theorem finish_ok1 {dst sl a} (h1 : ClL P Q sl) (h2 : ClOk P a) : ClL P Q (finish dst sl a).1 := by
  cases dst <;> simp only [finish, clL_append] <;> first | exact h1 | exact ⟨h1, do_set_ok _ h2⟩

theorem finish_ok2 {dst sl a} (h2 : ClOk P a) : ClOk P (finish dst sl a).2 := by
  cases dst <;> exact h2

theorem make_set_ok {bf t l} (h : ClOk P l) : ClOkS P Q (make_set bf t l) := by
  unfold make_set; split
  · exact h
  · simp only [ClOkS, List.mem_singleton, forall_eq]; exact h

theorem make_assign_ok {bf l r} (h1 : ClOk P l) (h2 : ClOk P r) :
    ClOkS P Q (make_assign bf l r) := by
  unfold make_assign; split
  · exact ⟨h1, h2⟩
  · simp only [ClOkS, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact h1
    · exact h2

theorem ederef'_ok {a t} (h : ClOk P a) : ClOk P (Ederef' a t) := by
  unfold Ederef'; split
  · split
    · exact h
    · exact h
  · exact h

theorem eaddrof'_ok {a t} (h : ClOk P a) : ClOk P (Eaddrof' a t) := by
  unfold Eaddrof'; split
  · split
    · exact h
    · exact h
  · exact h

theorem make_assign_value_ok {bf r} (h : ClOk P r) : ClOk P (make_assign_value bf r) := by
  unfold make_assign_value; split
  · exact h
  · unfold make_normalize; dsimp only; split <;> simp [ClOk, h]

theorem transl_incrdecr_ok {id a ty} (h : ClOk P a) : ClOk P (transl_incrdecr id a ty) := by
  cases id <;> exact ⟨h, trivial⟩

theorem transl_valof_cl {ce ty a g g' p h'} (H : transl_valof ce ty a g = .Res p g' h')
    (h : ClOk P a) : ClL P Q p.1 ∧ ClOk P p.2 := by
  unfold transl_valof at H
  split at H
  · obtain ⟨t, g1, _, _, h1, h2⟩ := bind_res H
    obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
    cases h4
    exact ⟨by simp only [clL_cons, clL_nil, and_true]; exact make_set_ok h, trivial⟩
  · cases H; exact ⟨clL_nil, h⟩

theorem evarsEL_sub_call {r : Csyntax.expr} {al ty x} (h : x ∈ evarsEL al) :
    x ∈ evarsE (.Ecall r al ty) := by
  rw [evarsE.eq_def]
  split <;> simp_all

theorem call_of_ref {x t} {al : List Clight.expr} (h : RefOk P Q (.call x t al.length)) :
    ClCallOk P Q (.Evar x t) al := by
  cases t <;> first
    | exact h
    | (rcases h with h | ⟨hn, hq⟩
       · exact .inl h
       · exact .inr ⟨hn, hq⟩)

/-- Closes a `ClL`/`ClOk` goal built from SimplExpr's constructors. -/
macro "clfin" : tactic => `(tactic| (
  repeat' (first
    | assumption
    | trivial
    | with_reducible apply finish_ok1
    | with_reducible apply finish_ok2
    | with_reducible apply makeif_ok
    | with_reducible apply makeseq_ok
    | with_reducible apply do_set_ok
    | with_reducible apply make_set_ok
    | with_reducible apply make_assign_ok
    | with_reducible apply ederef'_ok
    | with_reducible apply eaddrof'_ok
    | with_reducible apply make_assign_value_ok
    | with_reducible apply transl_incrdecr_ok
    | apply And.intro
    | simp only [clL_append, clL_cons, clL_nil, ClOkS, ClOk, dummy_expr, true_and, and_true])))

set_option hygiene false in
/-- The `evarsE` hypothesis `h` for a subterm. -/
macro "sub" : term => `((fun x hx => h x (by simp [evarsE, evarsEL, hx])))

variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

mutual
theorem transl_expr_cl (ce : Ctypes.composite_env) :
    ∀ (e : Csyntax.expr) (dst : destination) {g g' : generator}
      {p : List Clight.statement × Clight.expr} {h'},
      (∀ x ∈ evarsE e, RefOk P Q x) → transl_expr ce dst e g = .Res p g' h' → ClL P Q p.1 ∧ ClOk P p.2
  | .Eloc _ _ _ _, _, _, _, _, _, _, H => by cases H
  | .Eparen _ _ _, _, _, _, _, _, _, H => by cases H
  | .Evar _ _, dst, _, _, _, _, h, H => by
      simp only [transl_expr, ret] at H; cases H
      exact ⟨finish_ok1 clL_nil (h (.var _) (by simp [evarsE])), finish_ok2 (h (.var _) (by simp [evarsE]))⟩
  | .Esizeof _ _, dst, _, _, _, _, _, H | .Ealignof _ _, dst, _, _, _, _, _, H => by
      simp only [transl_expr, ret] at H; cases H
      exact ⟨finish_ok1 clL_nil trivial, finish_ok2 trivial⟩
  | .Eval v _, dst, _, _, _, _, _, H => by
      cases v <;> simp only [transl_expr, ret, error] at H <;> cases H <;>
        exact ⟨finish_ok1 clL_nil trivial, finish_ok2 trivial⟩
  | .Ederef r _, dst, _, _, _, _, h, H | .Efield r _ _, dst, _, _, _, _, h, H
  | .Eaddrof r _, dst, _, _, _, _, h, H | .Eunop _ r _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨i1, j1⟩ := transl_expr_cl ce r .For_val sub h1
      cases h2
      clfin
  | .Ebinop _ r1 r2 _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨i1, j1⟩ := transl_expr_cl ce r1 .For_val sub h1
      obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 .For_val sub h3
      cases h4
      clfin
  | .Evalof l _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨i1, j1⟩ := transl_expr_cl ce l .For_val sub h1
      obtain ⟨i2, j2⟩ := transl_valof_cl h3 j1
      cases h4
      clfin
  | .Ecast r ty, dst, _, _, _, _, h, H => by
      cases dst with
      | For_effects => exact transl_expr_cl ce r .For_effects sub H
      | _ =>
          simp only [transl_expr] at H
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
          obtain ⟨i1, j1⟩ := transl_expr_cl ce r .For_val sub h1
          cases h2
          clfin
  | .Ecomma r1 r2 _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨i1, j1⟩ := transl_expr_cl ce r1 .For_effects sub h1
      obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 dst sub h3
      cases h4
      clfin
  | .Eseqand r1 r2 ty, dst, _, _, _, _, h, H | .Eseqor r1 r2 ty, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨i1, j1⟩ := transl_expr_cl ce r1 .For_val sub h1
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 _ sub h5
          cases h6
          clfin
      | _ =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 _ sub h5
          cases h6
          clfin
  | .Econdition r1 r2 r3 ty, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨i1, j1⟩ := transl_expr_cl ce r1 .For_val sub h1
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 _ sub h5
          obtain ⟨i3, j3⟩ := transl_expr_cl ce r3 _ sub h7
          cases h8
          clfin
      | _ =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 _ sub h5
          obtain ⟨i3, j3⟩ := transl_expr_cl ce r3 _ sub h7
          cases h8
          clfin
  | .Eassign l1 r2 _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨bf, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨i1, j1⟩ := transl_expr_cl ce l1 .For_val sub h1
      obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 .For_val sub h3
      cases dst with
      | For_effects => cases h6; clfin
      | _ =>
          obtain ⟨t, g4, _, _, h7, h8⟩ := bind_res h6
          cases h8
          clfin
  | .Eassignop _ l1 r2 _ _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨bf, g4, _, _, h7, h8⟩ := bind_res h6
      obtain ⟨i1, j1⟩ := transl_expr_cl ce l1 .For_val sub h1
      obtain ⟨i2, j2⟩ := transl_expr_cl ce r2 .For_val sub h3
      obtain ⟨i3, j3⟩ := transl_valof_cl h5 j1
      cases dst with
      | For_effects => cases h8; clfin
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h8
          cases h10
          clfin
  | .Epostincr _ l1 _, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨i1, j1⟩ := transl_expr_cl ce l1 .For_val sub h1
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨i2, j2⟩ := transl_valof_cl h5 j1
          cases h6
          clfin
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h4
          cases h10
          clfin
  | .Ecall r1 rl2 ty, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨i2, j2, l2⟩ := transl_exprlist_cl ce rl2
        (fun x hx => h x (evarsEL_sub_call hx)) h3
      have ih := fun hh => transl_expr_cl ce r1 .For_val hh h1
      have hc : ClL P Q sl1 ∧ ClCallOk P Q a1 a2 := by
        cases r1 with
        | Evar x t =>
            simp only [transl_expr, ret, finish] at h1; cases h1
            refine ⟨clL_nil, call_of_ref ?_⟩
            rw [show a2.length = elLen rl2 from l2]
            exact h (.call x t (elLen rl2)) (by simp [evarsE])
        | Evalof l ty' =>
            cases l with
            | Evar x t =>
                have hr := h (.call x t (elLen rl2)) (by simp [evarsE])
                by_cases hp : P x
                · obtain ⟨i1, j1⟩ := ih (fun r hr => by
                    simp only [evarsE, List.mem_singleton] at hr; subst hr; exact hp)
                  exact ⟨i1, clCall_of_ok j1⟩
                · cases t with
                  | Tfunction targs tres cc =>
                      simp only [transl_expr] at h1
                      obtain ⟨⟨sl1', a1'⟩, g1', _, _, k1, k2⟩ := bind_res h1
                      simp only [ret, finish] at k1; cases k1
                      obtain ⟨⟨sl2', a2'⟩, g2', _, _, k3, k4⟩ := bind_res k2
                      simp only [transl_valof, Csyntax.typeof, Ctypes.type_is_volatile,
                        Ctypes.access_mode] at k3
                      cases k3; cases k4
                      refine ⟨clL_nil, call_of_ref ?_⟩
                      rw [show a2.length = elLen rl2 from l2]
                      exact hr
                  | _ => exact absurd hr hp
            | _ =>
                obtain ⟨i1, j1⟩ := ih (fun x hx => h x (by
                  simp only [evarsE, List.mem_append] at hx ⊢; simp [hx]))
                exact ⟨i1, clCall_of_ok j1⟩
        | _ =>
            obtain ⟨i1, j1⟩ := ih (fun x hx => h x (by
              simp only [evarsE, List.mem_append] at hx ⊢; simp [hx]))
            exact ⟨i1, clCall_of_ok j1⟩
      obtain ⟨i1, j1⟩ := hc
      cases dst with
      | For_effects => cases h4; clfin
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h4
          cases h10
          clfin
  | .Ebuiltin _ _ rl ty, dst, _, _, _, _, h, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨i1, j1, -⟩ := transl_exprlist_cl ce rl sub h1
      cases dst with
      | For_effects => cases h2; clfin
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h2
          cases h10
          clfin

theorem transl_exprlist_cl (ce : Ctypes.composite_env) :
    ∀ (el : Csyntax.exprlist) {g g' : generator}
      {p : List Clight.statement × List Clight.expr} {h'},
      (∀ x ∈ evarsEL el, RefOk P Q x) → transl_exprlist ce el g = .Res p g' h' →
      ClL P Q p.1 ∧ (∀ a ∈ p.2, ClOk P a) ∧ p.2.length = elLen el
  | .Enil, _, _, _, _, _, H => by cases H; simp [elLen]
  | .Econs r rl, _, _, _, _, h, H => by
      simp only [transl_exprlist] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      have i1 := transl_expr_cl ce r .For_val sub h1
      have i2 := transl_exprlist_cl ce rl sub h3
      cases h4
      refine ⟨clL_append.mpr ⟨i1.1, i2.1⟩, ?_, by simp [elLen, i2.2.2]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact i1.2
      · exact i2.2.1 a ha
end

theorem transl_expression_cl {ce : Ctypes.composite_env} {e : Csyntax.expr} {g g' : generator}
    {p : Clight.statement × Clight.expr} {h'} (h : ∀ x ∈ evarsE e, RefOk P Q x)
    (H : transl_expression ce e g = .Res p g' h') : ClOkS P Q p.1 ∧ ClOk P p.2 := by
  unfold transl_expression at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  obtain ⟨i1, j1⟩ := transl_expr_cl ce e .For_val h h1
  cases h2
  exact ⟨makeseq_ok i1, j1⟩

theorem transl_expr_stmt_cl {ce : Ctypes.composite_env} {e : Csyntax.expr} {g g' : generator}
    {s : Clight.statement} {h'} (h : ∀ x ∈ evarsE e, RefOk P Q x)
    (H : transl_expr_stmt ce e g = .Res s g' h') : ClOkS P Q s := by
  unfold transl_expr_stmt at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  obtain ⟨i1, j1⟩ := transl_expr_cl ce e .For_effects h h1
  cases h2
  exact makeseq_ok i1

theorem transl_if_cl {ce : Ctypes.composite_env} {e : Csyntax.expr} {s1 s2 : Clight.statement}
    {g g' : generator} {s : Clight.statement} {h'} (h : ∀ x ∈ evarsE e, RefOk P Q x)
    (hs1 : ClOkS P Q s1) (hs2 : ClOkS P Q s2)
    (H : transl_if ce e s1 s2 g = .Res s g' h') : ClOkS P Q s := by
  unfold transl_if at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  obtain ⟨i1, j1⟩ := transl_expr_cl ce e .For_val h h1
  cases h2
  exact makeseq_ok (clL_append.mpr ⟨i1, clL_cons.mpr ⟨makeif_ok j1 hs1 hs2, clL_nil⟩⟩)

set_option hygiene false in
/-- The `evarsS` hypothesis `h` for a subterm. -/
macro "subS" : term => `((fun x hx => h x (by simp [evarsS, evarsLS, hx])))

mutual
theorem transl_stmt_cl (ce : Ctypes.composite_env) :
    ∀ (s : Csyntax.statement) {g g' : generator} {ts : Clight.statement} {h'},
      (∀ x ∈ evarsS s, RefOk P Q x) → transl_stmt ce s g = .Res ts g' h' → ClOkS P Q ts
  | .Sskip, _, _, _, _, _, H | .Sbreak, _, _, _, _, _, H | .Scontinue, _, _, _, _, _, H
  | .Sgoto _, _, _, _, _, _, H | .Sreturn none, _, _, _, _, _, H => by cases H; trivial
  | .Sdo e, _, _, _, _, h, H => transl_expr_stmt_cl subS H
  | .Sreturn (some e), _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact transl_expression_cl subS h1
  | .Ssequence s1 s2, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      exact ⟨transl_stmt_cl ce s1 subS h1, transl_stmt_cl ce s2 subS h3⟩
  | .Sifthenelse e s1 s2, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨s', a⟩, g3, _, _, h5, h6⟩ := bind_res h4
      have i1 := transl_stmt_cl ce s1 subS h1
      have i2 := transl_stmt_cl ce s2 subS h3
      obtain ⟨i3, j3⟩ := transl_expression_cl subS h5
      split at h6 <;> cases h6
      · exact ⟨i3, trivial⟩
      · exact ⟨i3, j3, i1, i2⟩
  | .Swhile e s1, _, _, _, _, h, H | .Sdowhile e s1, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have i1 := transl_if_cl (s1 := .Sskip) (s2 := .Sbreak) subS trivial trivial h1
      have i2 := transl_stmt_cl ce s1 subS h3
      first | exact ⟨⟨i1, i2⟩, trivial⟩ | exact ⟨i2, i1⟩
  | .Sfor s1 e2 s3 s4, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨t3, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨t4, g4, _, _, h7, h8⟩ := bind_res h6
      have i1 := transl_stmt_cl ce s1 subS h1
      have i2 := transl_if_cl (s1 := .Sskip) (s2 := .Sbreak) subS trivial trivial h3
      have i3 := transl_stmt_cl ce s3 subS h5
      have i4 := transl_stmt_cl ce s4 subS h7
      split at h8 <;> cases h8
      · exact ⟨⟨i2, i4⟩, i3⟩
      · exact ⟨i1, ⟨i2, i4⟩, i3⟩
  | .Sswitch e ls, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      obtain ⟨i1, j1⟩ := transl_expression_cl subS h1
      exact ⟨i1, j1, transl_lblstmt_cl ce ls subS h3⟩
  | .Slabel _ s1, _, _, _, _, h, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have := transl_stmt_cl ce s1 subS h1; exact this

theorem transl_lblstmt_cl (ce : Ctypes.composite_env) :
    ∀ (ls : Csyntax.labeled_statements) {g g' : generator} {tls : Clight.labeled_statements} {h'},
      (∀ x ∈ evarsLS ls, RefOk P Q x) → transl_lblstmt ce ls g = .Res tls g' h' → ClOkLS P Q tls
  | .LSnil, _, _, _, _, _, H => by cases H; trivial
  | .LScons _ s rest, _, _, _, _, h, H => by
      simp only [transl_lblstmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      exact ⟨transl_stmt_cl ce s subS h1, transl_lblstmt_cl ce rest subS h3⟩
end

theorem simplExpr_function_cl {ctx : FreshIdentContext} {ce : Ctypes.composite_env}
    {f : Csyntax.function} {tf : Clight.function} (h : ∀ x ∈ evarsS f.fn_body, RefOk P Q x)
    (H : transl_function ctx ce f = .OK tf) :
    ClOkS P Q tf.fn_body ∧ tf.fn_params = f.fn_params ∧ tf.fn_vars = f.fn_vars := by
  unfold transl_function at H
  split at H
  · cases H
  · rename_i tbody g _ hs
    cases H
    exact ⟨transl_stmt_cl ce f.fn_body h hs, rfl, rfl⟩

end

/-! ## Definitions across the four passes -/

open CompCert4Lean.Lib.Maps

/-- What the helper premises see of a global definition. -/
inductive GV where
  | ext (ef : external_function)
  | int
  | var (addrs : List ident)
deriving DecidableEq

/-- The symbols whose address an initializer takes. -/
def initAddrs (l : List init_data) : List ident :=
  l.filterMap fun d => match d with
    | .Init_addrof id _ => some id
    | _ => none

/-- View of a C-level (Csyntax, Clight) definition. -/
def gvC {F : Type} : globdef (Ctypes.fundef F) Ctypes.type → GV
  | Gfun (.External ef _ _ _) => .ext ef
  | Gfun (.Internal _) => .int
  | Gvar v => .var (initAddrs v.gvar_init)

/-- View of a Csharpminor or Cminor definition. -/
def gvA {F V : Type} : globdef (fundef F) V → GV
  | Gfun (.External ef) => .ext ef
  | Gfun (.Internal _) => .int
  | Gvar v => .var (initAddrs v.gvar_init)

def viewL {G : Type} (v : G → GV) (l : List (ident × G)) : List (ident × GV) :=
  l.map fun d => (d.1, v d.2)

theorem transf_globdefs_view {A B V W : Type} {tf : ident → A → res B} {tv : ident → V → res W}
    (va : globdef A V → GV) (vb : globdef B W → GV)
    (hf : ∀ i f f', tf i f = .OK f' → vb (Gfun f') = va (Gfun f))
    (hv : ∀ (v : globvar V) (w : globvar W), w.gvar_init = v.gvar_init →
      vb (Gvar w) = va (Gvar v)) :
    ∀ {l : List (ident × globdef A V)} {l'}, transf_globdefs tf tv l = .OK l' →
      viewL vb l' = viewL va l
  | [], l', H => by simp only [transf_globdefs] at H; cases H; rfl
  | (i, Gfun f) :: rest, l', H => by
      simp only [transf_globdefs] at H
      split at H
      · cases H
      · rename_i f' hf'
        split at H
        · cases H
        · rename_i tl htl
          cases H
          have ih := transf_globdefs_view va vb hf hv htl
          simp only [viewL, List.map_cons] at ih ⊢
          rw [hf i f f' hf', ih]
  | (i, Gvar v) :: rest, l', H => by
      simp only [transf_globdefs] at H
      split at H
      · cases H
      · rename_i w hw
        split at H
        · cases H
        · rename_i tl htl
          cases H
          have ih := transf_globdefs_view va vb hf hv htl
          have hinit : w.gvar_init = v.gvar_init := by
            unfold transf_globvar at hw
            split at hw
            · cases hw
            · cases hw; rfl
          simp only [viewL, List.map_cons] at ih ⊢
          rw [hv v w hinit, ih]

theorem get_foldl_view {G : Type} (v : G → GV) (id : positive) :
    ∀ (l : List (positive × G)) (m : PTree.tree G) (m' : PTree.tree GV),
      (PTree.get id m).map v = PTree.get id m' →
      (PTree.get id (l.foldl (fun m d => PTree.set d.1 d.2 m) m)).map v =
        PTree.get id ((l.map fun d => (d.1, v d.2)).foldl (fun m d => PTree.set d.1 d.2 m) m')
  | [], _, _, h => h
  | d :: l, m, m', h => by
      simp only [List.foldl_cons, List.map_cons]
      apply get_foldl_view v id l
      show (PTree.get id (PTree.set d.1 d.2 m)).map v = PTree.get id (PTree.set d.1 (v d.2) m')
      rw [PTree.getSet_equation, PTree.getSet_equation]
      split
      · rfl
      · exact h

/-- The definitions of `p`, seen through `gvA`, as a map. -/
theorem defmap_view {F V : Type} (p : program (fundef F) V) (id : positive) :
    (PTree.get id (prog_defmap p)).map gvA =
      PTree.get id (PTree_Properties.of_list (viewL gvA p.prog_defs)) := by
  unfold prog_defmap PTree_Properties.of_list viewL
  apply get_foldl_view
  have h1 := PTree.gempty (globdef (fundef F) V) id
  have h2 := PTree.gempty GV id
  simp only [h1, h2, Option.map_none]

theorem mem_viewL {G : Type} {v : G → GV} {l : List (positive × G)} {i : ident} {g : G}
    (h : (i, g) ∈ l) : (i, v g) ∈ viewL v l :=
  List.mem_map.mpr ⟨(i, g), h, rfl⟩

theorem of_viewL {G : Type} {v : G → GV} {l : List (positive × G)} {i : ident} {x : GV}
    (h : (i, x) ∈ viewL v l) : ∃ g, (i, g) ∈ l ∧ v g = x := by
  obtain ⟨⟨j, g⟩, hm, he⟩ := List.mem_map.mp h
  cases he
  exact ⟨g, hm, rfl⟩

theorem get_foldl_mem {A : Type} (id : positive) (x : A) :
    ∀ (l : List (positive × A)) (m : PTree.tree A),
      PTree.get id (l.foldl (fun m d => PTree.set d.1 d.2 m) m) = some x →
      (id, x) ∈ l ∨ PTree.get id m = some x
  | [], _, h => .inr h
  | d :: l, m, h => by
      simp only [List.foldl_cons] at h
      rcases get_foldl_mem id x l _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [PTree.getSet_equation] at h
        split at h
        · rename_i he
          cases h
          exact .inl (by subst he; exact List.mem_cons_self)
        · exact .inr h

theorem get_of_list_mem {A : Type} {l : List (positive × A)} {id : positive} {x : A}
    (h : PTree.get id (PTree_Properties.of_list l) = some x) : (id, x) ∈ l := by
  rcases get_foldl_mem id x l _ h with h | h
  · exact h
  · rw [PTree.gempty] at h; cases h

section
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

omit c64 c32 in
theorem cshmgen_defs {p2 : Clight.program} {p3 : Csharpminor.program}
    (H : Cshmgen.transl_program p2 = .OK p3) :
    transf_globdefs (Cshmgen.transl_fundef p2.prog_comp_env) Cshmgen.transl_globvar
      p2.prog_defs = .OK p3.prog_defs := by
  unfold Cshmgen.transl_program transform_partial_program2 at H
  split at H
  · cases H
  · rename_i defs hd; cases H; exact hd

omit c64 c32 in
theorem cminorgen_defs {p3 : Csharpminor.program} {p4 : Backend.Cminor.program}
    (H : Cminorgen.transl_program p3 = .OK p4) :
    transf_globdefs (fun _ f => Cminorgen.transl_fundef f) (fun _ v => (.OK v : res Unit))
      p3.prog_defs = .OK p4.prog_defs := by
  unfold Cminorgen.transl_program transform_partial_program transform_partial_program2 at H
  split at H
  · cases H
  · rename_i defs hd; cases H; exact hd

/-- The four passes keep every definition's view. -/
theorem frontend_view {cfg : CompCert4Lean.Config.CompilerConfig} {ctx : SimplExpr.FreshIdentContext}
    {p : Csyntax.program} {p1 p2 : Clight.program} {p3 : Csharpminor.program}
    {p4 : Backend.Cminor.program}
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) (h4 : Cminorgen.transl_program p3 = .OK p4) :
    viewL gvA p4.prog_defs = viewL gvC p.prog_defs := by
  obtain ⟨d1, hd1, he1, _⟩ := simplExpr_defs h1
  obtain ⟨d2, hd2, he2, _⟩ := simplLocals_defs h2
  have v1 := transf_globdefs_view gvC gvC (fun i f f' hf => by
      cases f with
      | Internal f =>
          simp only [SimplExpr.transl_fundef] at hf
          split at hf <;> cases hf; rfl
      | External _ _ _ _ => cases hf; rfl)
    (fun v w hw => by simp only [gvC, hw]) hd1
  have v2 := transf_globdefs_view gvC gvC (fun i f f' hf => by
      cases f with
      | Internal f =>
          simp only [SimplLocals.transf_fundef] at hf
          split at hf <;> cases hf; rfl
      | External _ _ _ _ => cases hf; rfl)
    (fun v w hw => by simp only [gvC, hw]) hd2
  have v3 := transf_globdefs_view gvC gvA (fun i f f' hf => by
      cases f with
      | Internal f =>
          simp only [Cshmgen.transl_fundef] at hf
          split at hf <;> cases hf; rfl
      | External _ _ _ _ =>
          simp only [Cshmgen.transl_fundef] at hf
          split at hf <;> cases hf; rfl)
    (fun v w hw => by simp only [gvC, gvA, hw]) (cshmgen_defs h3)
  have v4 := transf_globdefs_view gvA gvA (fun i f f' hf => by
      cases f with
      | Internal f =>
          simp only [Cminorgen.transl_fundef, transf_partial_fundef] at hf
          split at hf <;> cases hf; rfl
      | External _ => cases hf; rfl)
    (fun v w hw => by simp only [gvA, hw]) (cminorgen_defs h4)
  rw [v4, v3, he2, v2, he1, v1]

/-- An internal function of the Cminor output comes from one of the source,
through the four function translations. -/
theorem frontend_internal {cfg : CompCert4Lean.Config.CompilerConfig} {ctx : SimplExpr.FreshIdentContext}
    {p : Csyntax.program} {p1 p2 : Clight.program} {p3 : Csharpminor.program}
    {p4 : Backend.Cminor.program}
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) (h4 : Cminorgen.transl_program p3 = .OK p4)
    {i : ident} {f4 : Backend.Cminor.function} (hm : (i, Gfun (Internal f4)) ∈ p4.prog_defs) :
    ∃ f f1 f2 f3, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs ∧
      SimplExpr.transl_function ctx p.prog_comp_env f = .OK f1 ∧
      SimplLocals.transf_function cfg f1 = .OK f2 ∧
      Cshmgen.transl_function p2.prog_comp_env f2 = .OK f3 ∧
      Cminorgen.transl_function f3 = .OK f4 := by
  obtain ⟨d1, hd1, he1, _⟩ := simplExpr_defs h1
  obtain ⟨d2, hd2, he2, _⟩ := simplLocals_defs h2
  obtain ⟨g3, hm3, hg3⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ (cminorgen_defs h4) i _ hm
  cases g3 with
  | External _ => cases hg3
  | Internal f3 =>
  simp only [Cminorgen.transl_fundef, transf_partial_fundef] at hg3
  split at hg3
  · cases hg3
  rename_i f4' hf4
  cases hg3
  obtain ⟨g2, hm2, hg2⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ (cshmgen_defs h3) i _ hm3
  cases g2 with
  | External _ _ _ _ =>
      simp only [Cshmgen.transl_fundef] at hg2; split at hg2 <;> cases hg2
  | Internal f2 =>
  simp only [Cshmgen.transl_fundef] at hg2
  split at hg2
  · cases hg2
  rename_i f3' hf3
  cases hg2
  rw [he2] at hm2
  obtain ⟨g1, hm1, hg1⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd2 i _ hm2
  cases g1 with
  | External _ _ _ _ => cases hg1
  | Internal f1 =>
  simp only [SimplLocals.transf_fundef] at hg1
  split at hg1
  · cases hg1
  rename_i f2' hf2
  cases hg1
  rw [he1] at hm1
  obtain ⟨g, hm0, hg⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd1 i _ hm1
  cases g with
  | External _ _ _ _ => cases hg
  | Internal f =>
  simp only [SimplExpr.transl_fundef] at hg
  split at hg
  · rename_i f1' hf1
    cases hg
    exact ⟨f, f1, f2, f3, hm0, hf1, hf2, hf3, hf4⟩
  · cases hg

end

/-! ## The Csyntax predicates -/

/-- The definitions of `p` through `gvC`, as a map (the last definition of
an identifier wins, as in `prog_defmap`). -/
def gvmap (p : Csyntax.program) : PTree.t GV := PTree_Properties.of_list (viewL gvC p.prog_defs)

/-- The identifiers declared in `p` as runtime helpers. -/
def helperIds (p : Csyntax.program) : List ident :=
  (viewL gvC p.prog_defs).filterMap fun d => match d.2 with
    | .ext (.EF_runtime _ _) => some d.1
    | _ => none

theorem mem_helperIds {p : Csyntax.program} {id : ident} :
    id ∈ helperIds p ↔ ∃ n sg, (id, GV.ext (.EF_runtime n sg)) ∈ viewL gvC p.prog_defs := by
  unfold helperIds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, x⟩, hm, hx⟩
    match x, hx with
    | .ext (.EF_runtime n sg), hx => cases hx; exact ⟨n, sg, hm⟩
  · rintro ⟨n, sg, hm⟩
    exact ⟨_, hm, rfl⟩

/-- Every runtime-helper declaration of `id` in `p` has signature `sg`. -/
def QC (p : Csyntax.program) (id : ident) (sg : signature) : Prop :=
  ∀ n sg', (id, GV.ext (.EF_runtime n sg')) ∈ viewL gvC p.prog_defs → sg' = sg

/-- Executable `QC`. -/
def qcB (p : Csyntax.program) (id : ident) (sg : signature) : Bool :=
  (viewL gvC p.prog_defs).all fun d => match d.2 with
    | .ext (.EF_runtime _ sg') => !(decide (d.1 = id)) || decide (sg' = sg)
    | _ => true

theorem qcB_iff (p : Csyntax.program) (id : ident) (sg : signature) :
    qcB p id sg = true ↔ QC p id sg := by
  unfold qcB QC
  simp only [List.all_eq_true]
  constructor
  · intro h n sg' hm
    simpa using h _ hm
  · rintro h ⟨j, x⟩ hm
    match x, hm with
    | .ext (.EF_runtime n sg'), hm =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        by_cases hj : j = id
        · subst hj; exact Or.inr (h n sg' hm)
        · exact Or.inl hj
    | .ext (.EF_external _ _), _ | .ext (.EF_builtin _ _), _ | .ext (.EF_vload _), _
    | .ext (.EF_vstore _), _ | .ext .EF_malloc, _ | .ext .EF_free, _
    | .ext (.EF_memcpy _ _), _ | .ext (.EF_annot _ _ _), _ | .ext (.EF_annot_val _ _ _), _
    | .ext (.EF_inline_asm _ _ _), _ | .ext (.EF_debug _ _ _), _ | .int, _ | .var _, _ => rfl

/-- No parameter, local or initializer of `p` names a runtime helper, and
bodies name one only as the callee of a direct call whose (function-typed)
callee type gives the helper's declared signature and the right number of
arguments (C2C's calls to `__compcert_va_*`): the helper-address part of
`SelPrem` and `SelectionPremises.vars`. -/
def NoHelperRefs (p : Csyntax.program) : Prop :=
  (∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    (∀ r ∈ evarsS f.fn_body, RefOk (fun x => x ∉ helperIds p) (QC p) r) ∧
    ∀ x ∈ f.fn_params ++ f.fn_vars, x.1 ∉ helperIds p) ∧
  ∀ i v, (i, Gvar v) ∈ p.prog_defs → ∀ x ∈ initAddrs v.gvar_init, x ∉ helperIds p

/-- Executable check of `NoHelperRefs`. -/
def noHelperRefsB (p : Csyntax.program) : Bool :=
  let hs := helperIds p
  p.prog_defs.all fun d => match d.2 with
    | Gfun (Ctypes.fundef.Internal f) =>
        (evarsS f.fn_body).all (refOkB (fun x => decide (x ∉ hs)) (qcB p)) &&
          (f.fn_params ++ f.fn_vars).all (fun x => decide (x.1 ∉ hs))
    | Gfun (Ctypes.fundef.External _ _ _ _) => true
    | Gvar v => (initAddrs v.gvar_init).all fun x => decide (x ∉ hs)

theorem noHelperRefsB_iff (p : Csyntax.program) : noHelperRefsB p = true ↔ NoHelperRefs p := by
  have hr : ∀ r, refOkB (fun x => decide (x ∉ helperIds p)) (qcB p) r = true ↔
      RefOk (fun x => x ∉ helperIds p) (QC p) r :=
    refOkB_iff (fun x => decide_eq_true_iff) (qcB_iff p)
  unfold noHelperRefsB NoHelperRefs
  simp only [List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun i f hm => ?_, fun i v hm => ?_⟩
    · have := h _ hm
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hr] at this
      exact this
    · have := h _ hm
      simpa using this
  · rintro ⟨hf, hv⟩ ⟨i, g⟩ hm
    match g, hm with
    | Gfun (Ctypes.fundef.Internal f), hm =>
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hr]; exact hf i f hm
    | Gfun (Ctypes.fundef.External _ _ _ _), _ => rfl
    | Gvar v, hm => simpa using hv i v hm

theorem noHelperRefsB_sound {p : Csyntax.program} (h : noHelperRefsB p = true) :
    NoHelperRefs p := (noHelperRefsB_iff p).mp h

instance (p : Csyntax.program) : Decidable (NoHelperRefs p) :=
  decidable_of_iff _ (noHelperRefsB_iff p)

/-- Each runtime-helper declaration is the last definition of its
identifier, so the `get_helpers` helpers agree with every declaration
(`SelectionPremises.helpers`). -/
def HelperUnique (p : Csyntax.program) : Prop :=
  ∀ id n sg, (id, GV.ext (.EF_runtime n sg)) ∈ viewL gvC p.prog_defs →
    PTree.get id (gvmap p) = some (.ext (.EF_runtime n sg))

/-- Executable check of `HelperUnique`. -/
def helperUniqueB (p : Csyntax.program) : Bool :=
  let m := gvmap p
  (viewL gvC p.prog_defs).all fun d => match d.2 with
    | .ext (.EF_runtime _ _) => decide (PTree.get d.1 m = some d.2)
    | _ => true

theorem helperUniqueB_iff (p : Csyntax.program) : helperUniqueB p = true ↔ HelperUnique p := by
  unfold helperUniqueB HelperUnique
  simp only [List.all_eq_true]
  constructor
  · intro h id n sg hm
    simpa using h _ hm
  · rintro h ⟨id, x⟩ hm
    match x, hm with
    | .ext (.EF_runtime n sg), hm => simpa using h id n sg hm
    | .ext (.EF_external _ _), _ | .ext (.EF_builtin _ _), _ | .ext (.EF_vload _), _
    | .ext (.EF_vstore _), _ | .ext .EF_malloc, _ | .ext .EF_free, _
    | .ext (.EF_memcpy _ _), _ | .ext (.EF_annot _ _ _), _ | .ext (.EF_annot_val _ _ _), _
    | .ext (.EF_inline_asm _ _ _), _ | .ext (.EF_debug _ _ _), _ | .int, _ | .var _, _ => rfl

theorem helperUniqueB_sound {p : Csyntax.program} (h : helperUniqueB p = true) :
    HelperUnique p := (helperUniqueB_iff p).mp h

instance (p : Csyntax.program) : Decidable (HelperUnique p) :=
  decidable_of_iff _ (helperUniqueB_iff p)

private def ofString (s : String) : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  (String.toUTF8 s).toList.foldr (fun b tail => .String b tail) .EmptyString

open CompCert4Lean.Backend.SplitLong (sig_f_l sig_l_f sig_l_s sig_ll_l sig_li_l) in
/-- The runtime helpers `Selection.get_helpers` looks up. -/
def helperSpecs : List (CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string × signature) :=
  [(ofString "__compcert_i64_dtos", sig_f_l), (ofString "__compcert_i64_dtou", sig_f_l),
   (ofString "__compcert_i64_stod", sig_l_f), (ofString "__compcert_i64_utod", sig_l_f),
   (ofString "__compcert_i64_stof", sig_l_s), (ofString "__compcert_i64_utof", sig_l_s),
   (ofString "__compcert_i64_sdiv", sig_ll_l), (ofString "__compcert_i64_udiv", sig_ll_l),
   (ofString "__compcert_i64_smod", sig_ll_l), (ofString "__compcert_i64_umod", sig_ll_l),
   (ofString "__compcert_i64_shl", sig_li_l), (ofString "__compcert_i64_shr", sig_li_l),
   (ofString "__compcert_i64_sar", sig_li_l), (ofString "__compcert_i64_umulh", sig_ll_l),
   (ofString "__compcert_i64_smulh", sig_ll_l)]

/-- Every helper `get_helpers` looks up is the last definition of some
identifier, with the expected signature. -/
def HelpersDeclared (p : Csyntax.program) : Prop :=
  ∀ ns ∈ helperSpecs, ∃ id, PTree.get id (gvmap p) = some (.ext (.EF_runtime ns.1 ns.2))

/-- Executable check of `HelpersDeclared`. -/
def helpersDeclaredB (p : Csyntax.program) : Bool :=
  let m := gvmap p
  helperSpecs.all fun ns => p.prog_defs.any fun d =>
    decide (PTree.get d.1 m = some (.ext (.EF_runtime ns.1 ns.2)))

theorem helpersDeclaredB_iff (p : Csyntax.program) :
    helpersDeclaredB p = true ↔ HelpersDeclared p := by
  unfold helpersDeclaredB HelpersDeclared
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h ns hns
    obtain ⟨d, _, hd⟩ := h ns hns
    exact ⟨_, hd⟩
  · intro h ns hns
    obtain ⟨id, hid⟩ := h ns hns
    obtain ⟨g, hg, _⟩ := of_viewL (get_of_list_mem hid)
    exact ⟨_, hg, hid⟩

theorem helpersDeclaredB_sound {p : Csyntax.program} (h : helpersDeclaredB p = true) :
    HelpersDeclared p := (helpersDeclaredB_iff p).mp h

instance (p : Csyntax.program) : Decidable (HelpersDeclared p) :=
  decidable_of_iff _ (helpersDeclaredB_iff p)

/-! ## `get_helpers` succeeds -/

theorem record_globdefs_complete (dm : PTree.t Backend.Selection.globdef) {id : ident}
    {gd : Backend.Selection.globdef} (h : PTree.get id dm = some gd)
    (hi : Backend.Selection.globdef_of_interest gd = true) :
    PTree.get id (Backend.Selection.record_globdefs dm) = some gd := by
  unfold Backend.Selection.record_globdefs
  let Q := fun (m a : PTree.t Backend.Selection.globdef) =>
    ∀ (id : positive) gd, PTree.get id m = some gd →
      Backend.Selection.globdef_of_interest gd = true → PTree.get id a = some gd
  have hfold : Q dm (PTree.fold (fun m id gd =>
      if Backend.Selection.globdef_of_interest gd then PTree.set id gd m else m)
      dm (PTree.empty _)) := by
    apply PTree_Properties.fold_rec_proof
    · intro m m' a heq hP id gd hm hi
      rw [← heq id] at hm
      exact hP id gd hm hi
    · intro id gd hm
      rw [PTree.gempty] at hm; cases hm
    · intro m a k v _ _ hP id gd hm hi
      have hcase (x : PTree.tree Backend.Selection.globdef) :
          PTree.get id (PTree.set k v x) = if id = k then some v else PTree.get id x :=
        PTree.getSet_equation id k v x
      change PTree.get id (PTree.set k v m) = some gd at hm
      rw [hcase m] at hm
      by_cases hik : id = k
      · subst hik
        simp only [↓reduceIte, Option.some.injEq] at hm
        subst hm
        simp only [hi, ↓reduceIte]
        exact (hcase a).trans (by simp)
      · simp only [hik, ↓reduceIte] at hm
        have := hP id gd hm hi
        by_cases hvi : Backend.Selection.globdef_of_interest v = true
        · exact (congrArg (PTree.get id) (ite_eq_left_of_eq_true _ _ (eq_true hvi))).trans ((hcase a).trans (by simp [hik, this]))
        · exact (congrArg (PTree.get id) (ite_eq_right_of_eq_false _ _ (eq_false hvi))).trans this
  exact hfold id gd h hi

theorem isSome_ite {α : Type} {c : Prop} [Decidable c] {k : α} {y : Option α}
    (ha : y.isSome = true) : (if c then some k else y).isSome = true := by
  split
  · rfl
  · exact ha

theorem aux_isSome (name name' : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string)
    (sg sg' : signature) (a : Option CompCert4Lean.Common.AST.ident) (k : CompCert4Lean.Common.AST.ident)
    (hn : name = name') (hs : sg = sg') :
    (Backend.Selection.lookup_helper_aux name sg a k
      (Gfun (External (.EF_runtime name' sg')))).isSome = true := by
  change (if (match CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string_dec name name'
      with | .left _ => true | .right _ => false) &&
      (match signature_eq sg sg' with | .left _ => true | .right _ => false)
    then some k else a).isSome = true
  cases CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string_dec name name' with
  | right hne => exact absurd hn hne
  | left _ =>
      cases signature_eq sg sg' with
      | right hse => exact absurd hs hse
      | left _ => rfl

theorem lookup_helper_ok (globs : PTree.t Backend.Selection.globdef) (name sg) {id : ident}
    (h : PTree.get id globs = some (Gfun (External (.EF_runtime name sg)))) :
    ∃ id', Backend.Selection.lookup_helper globs name sg = .OK id' := by
  unfold Backend.Selection.lookup_helper
  let Q := fun (m : PTree.t Backend.Selection.globdef) (a : Option positive) =>
    (∃ id : positive, PTree.get id m = some (Gfun (External (.EF_runtime name sg)))) → a.isSome
  have hfold : Q globs (PTree.fold (Backend.Selection.lookup_helper_aux name sg) globs none) := by
    apply PTree_Properties.fold_rec_proof
    · intro m m' a heq hP ⟨id, hm⟩
      exact hP ⟨id, by rw [heq id]; exact hm⟩
    · rintro ⟨id, hm⟩
      rw [PTree.gempty] at hm; cases hm
    · intro m a k v _ _ hP ⟨id, hm⟩
      have hcase : PTree.get id (PTree.set k v m) = if id = k then some v else PTree.get id m :=
        PTree.getSet_equation id k v m
      rw [hcase] at hm
      have keep : a.isSome → (Backend.Selection.lookup_helper_aux name sg a k v).isSome := by
        intro ha
        rcases v with ⟨_ | ef⟩ | w
        · exact ha
        · cases ef <;> first
            | exact ha
            | exact isSome_ite ha
        · exact ha
      by_cases hik : id = k
      · simp only [hik, ↓reduceIte] at hm
        obtain rfl := Option.some.inj hm
        exact aux_isSome name name sg sg a k rfl rfl
      · simp only [hik, ↓reduceIte] at hm
        exact keep (hP ⟨id, hm⟩)
  have hs := hfold ⟨id, h⟩
  split
  · exact ⟨_, rfl⟩
  · rename_i heq
    exact absurd ((congrArg Option.isSome heq).symm.trans hs) (by simp)

/-- `get_helpers` succeeds when each helper is the last definition of an
identifier. -/
theorem get_helpers_ok (dm : PTree.t Backend.Selection.globdef)
    (h : ∀ ns ∈ helperSpecs, ∃ id : ident,
      PTree.get id dm = some (Gfun (External (.EF_runtime ns.1 ns.2)))) :
    ∃ hf, Backend.Selection.get_helpers dm = .OK hf := by
  have lk : ∀ n sg, (n, sg) ∈ helperSpecs → ∀ msg,
      Backend.Selection.lookup_helper (Backend.Selection.record_globdefs dm) n sg ≠ .Error msg := by
    intro n sg hm msg he
    obtain ⟨id, hid⟩ := h _ hm
    obtain ⟨id', h'⟩ := lookup_helper_ok _ n sg (record_globdefs_complete dm hid rfl)
    rw [he] at h'; cases h'
  unfold Backend.Selection.get_helpers
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; rename_i hm; refine lk _ _ ?_ _ hm
       simp only [helperSpecs, List.mem_cons, List.not_mem_nil, or_false]
       repeat (first | exact Or.inl rfl | refine Or.inr ?_)
       try rfl)

/-! ## The Selection premises -/

theorem cmOkS_mono {P P' : ident → Prop} {Q Q' : ident → signature → Prop}
    (hpq : ∀ x, P x → P' x) (hqq : ∀ x sg, Q x sg → Q' x sg) :
    ∀ s : Backend.Cminor.stmt, CmOkS P Q s → CmOkS P' Q' s
  | .Sskip, _ | .Sexit _, _ | .Sreturn none, _ | .Sgoto _, _ => trivial
  | .Sassign _ _, h | .Sreturn (some _), h | .Sswitch _ _ _ _, h =>
      fun x hx => hpq x (h x hx)
  | .Sstore _ _ _, h => ⟨fun x hx => hpq x (h.1 x hx), fun x hx => hpq x (h.2 x hx)⟩
  | .Scall _ sg f _, h => by
      refine ⟨?_, fun a ha x hx => hpq x (h.2 a ha x hx)⟩
      revert h
      unfold CmOkS CmCall
      split
      · exact fun h => h.1.imp (hpq _) (hqq _ _)
      · exact fun h x hx => hpq x (h.1 x hx)
  | .Stailcall _ _ _, h =>
      ⟨fun x hx => hpq x (h.1 x hx), fun a ha x hx => hpq x (h.2 a ha x hx)⟩
  | .Sbuiltin _ _ _, h => fun a ha x hx => hpq x (h a ha x hx)
  | .Sseq s1 s2, h => ⟨cmOkS_mono hpq hqq s1 h.1, cmOkS_mono hpq hqq s2 h.2⟩
  | .Sifthenelse _ s1 s2, h =>
      ⟨fun x hx => hpq x (h.1 x hx), cmOkS_mono hpq hqq s1 h.2.1, cmOkS_mono hpq hqq s2 h.2.2⟩
  | .Sloop s, h | .Sblock s, h | .Slabel _ s, h => cmOkS_mono hpq hqq s h

section
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  {cfg : CompCert4Lean.Config.CompilerConfig} {ctx : SimplExpr.FreshIdentContext}
  {p : Csyntax.program} {p1 p2 : Clight.program} {p3 : Csharpminor.program}
  {p4 : Backend.Cminor.program}

omit c64 c32 in
theorem notHelper_of (hv : viewL gvA p4.prog_defs = viewL gvC p.prog_defs) {id : ident}
    (h : id ∉ helperIds p) : ∀ sg, ¬ CIsHelper p4 id sg := by
  rintro sg ⟨n, hm⟩
  have := mem_viewL (v := gvA) hm
  rw [hv] at this
  exact h (mem_helperIds.mpr ⟨n, sg, this⟩)

omit c64 c32 in
/-- A helper declared last with `sg` agrees with every declaration of it. -/
theorem agreesExt_of_declared (hv : viewL gvA p4.prog_defs = viewL gvC p.prog_defs)
    (hu : HelperUnique p) {id : ident} {name sg}
    (hd : PTree.get id (prog_defmap p4) = some (Gfun (External (.EF_runtime name sg)))) :
    agreesExt p4 id sg = true := by
  simp only [agreesExt, decide_eq_true_eq]
  rintro sg' ⟨n', hm⟩
  have hm' := mem_viewL (v := gvA) hm
  rw [hv] at hm'
  have hg := hu id n' sg' hm'
  have hdv := defmap_view p4 id
  rw [show PTree_Properties.of_list (viewL gvA p4.prog_defs) = gvmap p by
    unfold gvmap; rw [hv], hg] at hdv
  obtain ⟨g, hget, hgv⟩ := Option.map_eq_some_iff.mp hdv
  have : g = Gfun (External (.EF_runtime name sg)) := Option.some.inj (hget.symm.trans hd)
  subst this
  cases hgv
  rfl

omit c64 c32 in
theorem agreesExt_of_qc (hv : viewL gvA p4.prog_defs = viewL gvC p.prog_defs) {id : ident} {sg}
    (h : QC p id sg) : agreesExt p4 id sg = true := by
  simp only [agreesExt, decide_eq_true_eq]
  rintro sg' ⟨n', hm⟩
  have hm' := mem_viewL (v := gvA) hm
  rw [hv] at hm'
  exact h n' sg' hm'

/-- §7.5: the frontend establishes Selection's helper premises, given
`NoHelperRefs` and `HelperUnique` on the source, Selection's switch
premise, and builtin calls through function pointers using the builtin's
signature (`BuiltinSigs`, which the frontend does not guarantee). -/
theorem selectionPremises_of_source {oracle : Backend.Selection.SelectionOracle}
    (hn : NoHelperRefs p) (hu : HelperUnique p)
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) (h4 : Cminorgen.transl_program p3 = .OK p4)
    (hb : ∀ i f, (i, Gfun (Internal f)) ∈ p4.prog_defs →
      BuiltinSigs (prog_defmap p4) f.fn_body)
    (hsw : Backend.Selectiontyping.SwitchOk oracle) :
    Backend.Selectiontyping.SelectionPremises oracle p4 := by
  have hv := frontend_view h1 h2 h3 h4
  have hnot : ∀ id, id ∉ helperIds p → notHelper p4 id = true := fun id h => by
    simp only [notHelper, decide_eq_true_eq]; exact notHelper_of hv h
  refine ⟨?_, ?_, ?_, hsw⟩
  · intro hf hg
    obtain ⟨-, d2, -, d4, -, d6, -⟩ := Backend.Selectionproof.get_helpers_correct p4 hf hg
    exact ⟨agreesExt_of_declared hv hu d2, agreesExt_of_declared hv hu d4,
      agreesExt_of_declared hv hu d6⟩
  · intro i f4 hm
    obtain ⟨f, f1, f2, f3, hm0, hf1, hf2, hf3, hf4⟩ := frontend_internal h1 h2 h3 h4 hm
    obtain ⟨hbody, hpar⟩ := hn.1 i f hm0
    obtain ⟨c1, e1, e2⟩ := simplExpr_function_cl hbody hf1
    have c2 := simplLocals_function_cl cfg c1 (by rw [e1, e2]; exact hpar) hf2
    have c3 := cshm_function_ok c2 hf3
    have c4 := cm_function_ok c3 hf4
    have hoe : ∀ id sg, notHelper p4 id = true → agreesExt p4 id sg = true := by
      intro id sg h
      simp only [notHelper, agreesExt, decide_eq_true_eq] at h ⊢
      exact fun sg' h' => absurd h' (h sg')
    exact selPrem_of hoe _ (cmOkS_mono hnot (fun _ _ => agreesExt_of_qc hv) _ c4)
      (CminorgenPremises.transl_program_noTailcall h4 i f4 hm) (hb i f4 hm)
  · intro i v hm id ofs hin
    have hm' := mem_viewL (v := gvA) hm
    rw [hv] at hm'
    obtain ⟨g, hg, hgv⟩ := of_viewL hm'
    rcases g with ⟨_ | _⟩ | w
    · cases hgv
    · cases hgv
    · simp only [gvC, gvA, GV.var.injEq] at hgv
      apply notHelper_of hv
      apply hn.2 i w hg
      rw [hgv]
      simp only [initAddrs, List.mem_filterMap]
      exact ⟨_, hin, rfl⟩

/-- §7.5: under `HelpersDeclared`, Selection's `get_helpers` succeeds on the
frontend's Cminor output. -/
theorem get_helpers_succeeds (hd : HelpersDeclared p)
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) (h4 : Cminorgen.transl_program p3 = .OK p4) :
    ∃ hf, Backend.Selection.get_helpers (prog_defmap p4) = .OK hf := by
  have hv := frontend_view h1 h2 h3 h4
  apply get_helpers_ok
  intro ns hns
  obtain ⟨id, hid⟩ := hd ns hns
  refine ⟨id, ?_⟩
  have hdm := defmap_view p4 id
  rw [show PTree_Properties.of_list (viewL gvA p4.prog_defs) = gvmap p by
    unfold gvmap; rw [hv], hid] at hdm
  obtain ⟨g, hget, hgv⟩ := Option.map_eq_some_iff.mp hdm
  rcases g with ⟨_ | _⟩ | _
  · cases hgv
  · cases hgv; exact hget
  · cases hgv

/-- `selectionPremises_of_source` for the prototype's Selection oracle,
whose switch premise is `Prototype.selectionFor_switchOk`. -/
theorem selectionPremises_of_source_prototype (scfg : CompCert4Lean.Config.CompilerConfig)
    (hn : NoHelperRefs p) (hu : HelperUnique p)
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) (h4 : Cminorgen.transl_program p3 = .OK p4)
    (hb : ∀ i f, (i, Gfun (Internal f)) ∈ p4.prog_defs →
      BuiltinSigs (prog_defmap p4) f.fn_body) :
    Backend.Selectiontyping.SelectionPremises (Prototype.selectionFor scfg) p4 :=
  selectionPremises_of_source hn hu h1 h2 h3 h4 hb (Prototype.selectionFor_switchOk scfg)

end

end CompCert4Lean.Cfrontend.FrontendHelpers
