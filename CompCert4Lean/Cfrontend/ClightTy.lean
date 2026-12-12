import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.CminorgenPremises
import CompCert4Lean.Backend.CminortypingComplete

/-!
# A Clight typing check under which Cminorgen output is well typed

`ClightTy.programTy` is an executable check on Clight programs. It asks that
the Cminor types Cshmgen gives to the Clight types (`typ_of_type`) agree
with the operators Cshmgen emits:
* temporaries are used at the type of their first declaration;
* every cast, operator, conversion and load works on values of the Cminor
  types of its operands' C types, and produces the Cminor type of its own
  annotation;
* call results, builtin arguments and results, and returned values have
  the types the signatures give them;
* switch case labels lie in `[0, 2^64)` on a `long` scrutinee and in
  `[0, 2^32)` otherwise.

`cminor_wt` proves that every function of the Cminor program obtained by
Cshmgen and Cminorgen from a checked program is well typed (`wt_stmt` under
an environment that gives its parameters the signature's types), and
`cminor_type_function` concludes that Selection's `type_function` succeeds.
`cminor_keys` proves that every Cminor switch table has its keys in
`[0, modulus)` (`SwKeys`), as Selection's switch compiler needs.
-/

namespace CompCert4Lean.Cfrontend.ClightTy

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.ClightOk
open CompCert4Lean.Backend.Cminortyping (type_unop type_binop)

abbrev T : type → typ := typ_of_type

def tEq (a b : typ) : Bool := decide (a = b)

@[simp] theorem tEq_iff {a b : typ} : tEq a b = true ↔ a = b := by simp [tEq]

/-! ## The Clight typing check -/

def io (t1 t2 : type) (a b : typ) : Bool := tEq (T t1) a && tEq (T t2) b

/-- The cast emitted for `t1 → t2` maps values of `T t1` to `T t2`. -/
def castTy (t1 t2 : type) : Bool :=
  match classify_cast t1 t2 with
  | .cast_case_pointer | .cast_case_f2f | .cast_case_s2s | .cast_case_l2l
  | .cast_case_struct _ _ | .cast_case_union _ _ | .cast_case_void => tEq (T t1) (T t2)
  | .cast_case_i2i _ _ | .cast_case_i2bool => io t1 t2 .Tint .Tint
  | .cast_case_f2s => io t1 t2 .Tfloat .Tsingle
  | .cast_case_s2f => io t1 t2 .Tsingle .Tfloat
  | .cast_case_i2f _ => io t1 t2 .Tint .Tfloat
  | .cast_case_i2s _ => io t1 t2 .Tint .Tsingle
  | .cast_case_f2i _ _ | .cast_case_f2bool => io t1 t2 .Tfloat .Tint
  | .cast_case_s2i _ _ | .cast_case_s2bool => io t1 t2 .Tsingle .Tint
  | .cast_case_i2l _ => io t1 t2 .Tint .Tlong
  | .cast_case_l2i _ _ | .cast_case_l2bool => io t1 t2 .Tlong .Tint
  | .cast_case_l2f _ => io t1 t2 .Tlong .Tfloat
  | .cast_case_l2s _ => io t1 t2 .Tlong .Tsingle
  | .cast_case_f2l _ => io t1 t2 .Tfloat .Tlong
  | .cast_case_s2l _ => io t1 t2 .Tsingle .Tlong
  | .cast_case_default => false

def chk (b : Bool) (t : typ) : Option typ := if b then some t else none

/-- The tested value of a condition of type `t` has the type the test expects. -/
def boolTy (t : type) : Bool :=
  match classify_bool t with
  | .bool_case_i | .bool_default => tEq (T t) .Tint
  | .bool_case_f => tEq (T t) .Tfloat
  | .bool_case_s => tEq (T t) .Tsingle
  | .bool_case_l => tEq (T t) .Tlong

/-- The Cminor type of the result of a unary operator on an operand of type `t`. -/
def unopTy : unary_operation → type → Option typ
  | .Onotbool, t =>
      match classify_bool t with
      | .bool_case_i => chk (tEq (T t) .Tint) .Tint
      | .bool_case_f => chk (tEq (T t) .Tfloat) .Tint
      | .bool_case_s => chk (tEq (T t) .Tsingle) .Tint
      | .bool_case_l => chk (tEq (T t) .Tlong) .Tint
      | .bool_default => none
  | .Onotint, t =>
      match classify_notint t with
      | .notint_case_i _ => chk (tEq (T t) .Tint) .Tint
      | .notint_case_l _ => chk (tEq (T t) .Tlong) .Tlong
      | .notint_default => none
  | .Oneg, t =>
      match classify_neg t with
      | .neg_case_i _ => chk (tEq (T t) .Tint) .Tint
      | .neg_case_f => chk (tEq (T t) .Tfloat) .Tfloat
      | .neg_case_s => chk (tEq (T t) .Tsingle) .Tsingle
      | .neg_case_l _ => chk (tEq (T t) .Tlong) .Tlong
      | .neg_default => none
  | .Oabsfloat, t =>
      match classify_neg t with
      | .neg_case_i _ => chk (tEq (T t) .Tint) .Tfloat
      | .neg_case_f => chk (tEq (T t) .Tfloat) .Tfloat
      | .neg_case_s => chk (tEq (T t) .Tsingle) .Tfloat
      | .neg_case_l _ => chk (tEq (T t) .Tlong) .Tfloat
      | .neg_default => none

/-- The usual arithmetic conversions followed by an operator; `cmp` for
comparisons (result `int`), `fl` when float operands are allowed. -/
def binarithTy (cmp fl : Bool) (t1 t2 : type) : Option typ :=
  let c := classify_binarith t1 t2
  if castTy t1 (binarith_type c) && castTy t2 (binarith_type c) then
    match c with
    | .bin_case_i _ => some .Tint
    | .bin_case_l _ => some (if cmp then .Tint else .Tlong)
    | .bin_case_f => if fl then some (if cmp then .Tint else .Tfloat) else none
    | .bin_case_s => if fl then some (if cmp then .Tint else .Tsingle) else none
    | .bin_default => none
  else none

def addTy (t1 t2 : type) : Option typ :=
  match typeconv t1, typeconv t2 with
  | .Tpointer _ _, .Tint _ _ _ => chk (io t1 t2 .Tlong .Tint) .Tlong
  | .Tpointer _ _, .Tlong _ _ => chk (io t1 t2 .Tlong .Tlong) .Tlong
  | .Tint _ _ _, .Tpointer _ _ => chk (io t1 t2 .Tint .Tlong) .Tlong
  | .Tlong _ _, .Tpointer _ _ => chk (io t1 t2 .Tlong .Tlong) .Tlong
  | _, _ => binarithTy false true t1 t2

def subTy (t1 t2 : type) : Option typ :=
  match typeconv t1, typeconv t2 with
  | .Tpointer _ _, .Tint _ _ _ => chk (io t1 t2 .Tlong .Tint) .Tlong
  | .Tpointer _ _, .Tpointer _ _ => chk (io t1 t2 .Tlong .Tlong) .Tlong
  | .Tpointer _ _, .Tlong _ _ => chk (io t1 t2 .Tlong .Tlong) .Tlong
  | _, _ => binarithTy false true t1 t2

def shiftTy (t1 t2 : type) : Option typ :=
  match typeconv t1, typeconv t2 with
  | .Tint _ _ _, .Tint _ _ _ => chk (io t1 t2 .Tint .Tint) .Tint
  | .Tlong _ _, .Tint _ _ _ => chk (io t1 t2 .Tlong .Tint) .Tlong
  | .Tint _ _ _, .Tlong _ _ => chk (io t1 t2 .Tint .Tlong) .Tint
  | .Tlong _ _, .Tlong _ _ => chk (io t1 t2 .Tlong .Tlong) .Tlong
  | _, _ => none

def cmpTy (t1 t2 : type) : Option typ :=
  match typeconv t1, typeconv t2 with
  | .Tpointer _ _, .Tpointer _ _ => chk (io t1 t2 .Tlong .Tlong) .Tint
  | .Tpointer _ _, .Tint _ _ _ => chk (io t1 t2 .Tlong .Tint) .Tint
  | .Tint _ _ _, .Tpointer _ _ => chk (io t1 t2 .Tint .Tlong) .Tint
  | .Tpointer _ _, .Tlong _ _ => chk (io t1 t2 .Tlong .Tlong) .Tint
  | .Tlong _ _, .Tpointer _ _ => chk (io t1 t2 .Tlong .Tlong) .Tint
  | _, _ => binarithTy true true t1 t2

/-- The Cminor type of the result of a binary operator. -/
def binopTy : binary_operation → type → type → Option typ
  | .Oadd => addTy
  | .Osub => subTy
  | .Omul | .Odiv => binarithTy false true
  | .Omod | .Oand | .Oor | .Oxor => binarithTy false false
  | .Oshl | .Oshr => shiftTy
  | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge => cmpTy

/-- A bitfield of field `f` of `t`, accessed at type `ty`, is an `int`. -/
def bfTy (ce : composite_env) (t : type) (f : ident) (ty : type) : Bool :=
  match fieldBf ce t f with
  | some (.Bits _ _ _ _) => tEq (T ty) .Tint
  | _ => true

/-! ### Switch case labels

Cshmgen, Cminorgen and Selection pass case labels through unchanged, and
Selection's switch compiler works modulo `2^32` or `2^64`. So the check asks
that every label already lies in `[0, modulus)` for the switch's width. -/

/-- The modulus of a switch of width `isLong`. -/
def modOf (isLong : Bool) : Z :=
  if isLong then Lib.Integers.Int64.modulus else Lib.Integers.Int.modulus

/-- Cshmgen emits a 64-bit switch on `Tlong` and a 32-bit one on `Tint`. -/
def swLong : type → Bool
  | .Tlong _ _ => true
  | _ => false

/-- A case label lies in `[0, m)`. -/
def keyOk (m : Z) : Option Z → Bool
  | none => true
  | some n => decide (0 ≤ intOfZ n ∧ intOfZ n < intOfZ m)

/-- Every case label of a Clight switch body lies in `[0, m)`. -/
def lblKeys (m : Z) : labeled_statements → Bool
  | .LSnil => true
  | .LScons c _ sl => keyOk m c && lblKeys m sl

section Check

variable (ce : composite_env) (te : ident → typ)

def exprTy : expr → Bool
  | .Econst_int _ ty => tEq (T ty) .Tint
  | .Econst_float _ ty => tEq (T ty) .Tfloat
  | .Econst_single _ ty => tEq (T ty) .Tsingle
  | .Econst_long _ ty => tEq (T ty) .Tlong
  | .Evar _ _ => true
  | .Etempvar id ty => tEq (te id) (T ty)
  | .Ederef b _ => exprTy b && tEq (T (typeof b)) Tptr
  | .Eaddrof b ty =>
      tEq (T ty) Tptr &&
        match b with
        | .Ederef c _ => exprTy c && tEq (T (typeof c)) Tptr
        | .Efield c f ty' => exprTy c && tEq (T (typeof c)) Tptr && bfTy ce (typeof c) f ty'
        | _ => true
  | .Eunop op b ty => exprTy b && unopTy op (typeof b) == some (T ty)
  | .Ebinop op b c ty =>
      exprTy b && exprTy c && binopTy op (typeof b) (typeof c) == some (T ty)
  | .Ecast b ty => exprTy b && castTy (typeof b) ty
  | .Efield b f ty => exprTy b && tEq (T (typeof b)) Tptr && bfTy ce (typeof b) f ty
  | .Esizeof _ ty | .Ealignof _ ty => tEq (T ty) .Tlong

/-- The address of lvalue `b` is a pointer. -/
def lvTy (b : expr) : Bool :=
  match b with
  | .Ederef c _ => exprTy ce te c && tEq (T (typeof c)) Tptr
  | .Efield c _ _ => exprTy ce te c && tEq (T (typeof c)) Tptr
  | _ => true

/-- A bitfield lvalue `b` is an `int`. -/
def bfOkTy (b : expr) : Bool :=
  match b with
  | .Efield c f ty => bfTy ce (typeof c) f ty
  | _ => true

def argsTy : List expr → List type → Bool
  | [], _ => true
  | a :: as, t :: ts => exprTy ce te a && castTy (typeof a) t && argsTy as ts
  | a :: as, [] =>
      exprTy ce te a && castTy (typeof a) (default_argument_conversion (typeof a)) &&
        argsTy as []

/-- The Cminor types of the converted arguments. -/
def argTys : List expr → List type → List typ
  | [], _ => []
  | _ :: as, t :: ts => T t :: argTys as ts
  | a :: as, [] => T (default_argument_conversion (typeof a)) :: argTys as []

def optTyB : Option ident → typ → Bool
  | none, _ => true
  | some id, t => tEq (te id) t

mutual
  def stmtTy (tyret : type) : statement → Bool
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
    | .Sassign b c =>
        lvTy ce te b && bfOkTy ce b && exprTy ce te c && castTy (typeof c) (typeof b)
    | .Sset x b => exprTy ce te b && tEq (te x) (T (typeof b))
    | .Scall x b cl =>
        exprTy ce te b &&
          match typeof b with
          | .Tfunction args rt _ | .Tpointer (.Tfunction args rt _) _ =>
              argsTy ce te cl args && optTyB te x (proj_xtype (rettype_of_type rt))
          | _ => true
    | .Sbuiltin x ef tys bl =>
        argsTy ce te bl tys && (ef_sig ef).sig_args.map proj_xtype == argTys bl tys &&
          optTyB te x (proj_xtype (ef_sig ef).sig_res)
    | .Ssequence s1 s2 | .Sloop s1 s2 => stmtTy tyret s1 && stmtTy tyret s2
    | .Sifthenelse e s1 s2 =>
        exprTy ce te e && boolTy (typeof e) && stmtTy tyret s1 && stmtTy tyret s2
    | .Sreturn (some e) =>
        exprTy ce te e && castTy (typeof e) tyret &&
          tEq (T tyret) (proj_xtype (rettype_of_type tyret))
    | .Sswitch a sl =>
        exprTy ce te a && lblTy tyret sl && lblKeys (modOf (swLong (typeof a))) sl
    | .Slabel _ s => stmtTy tyret s

  def lblTy (tyret : type) : labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s sl => stmtTy tyret s && lblTy tyret sl
end

end Check

/-- The Cminor type of an identifier: that of its first declaration. -/
def lookupTy : List (ident × type) → ident → typ
  | [], _ => .Tint
  | (x, t) :: l, id => if x = id then T t else lookupTy l id

/-- The temporary environment of a Clight function. -/
def tenv (f : function) : ident → typ := lookupTy (f.fn_params ++ f.fn_temps)

def functionTy (ce : composite_env) (f : function) : Bool :=
  stmtTy ce (tenv f) f.fn_return f.fn_body &&
    f.fn_params.all (fun p => tEq (tenv f p.1) (T p.2))

def programTy (p : program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => functionTy p.prog_comp_env f
    | _ => true

/-! ## Csharpminor typing -/

section Csharpminor

open CompCert4Lean.Cfrontend.Csharpminor

/-- Every case label of a Csharpminor switch body lies in `[0, m)`. -/
def lKeys (m : Z) : Csharpminor.lbl_stmt → Bool
  | .LSnil => true
  | .LScons c _ rest => keyOk m c && lKeys m rest

def constTy : Csharpminor.constant → typ
  | .Ointconst _ => .Tint
  | .Ofloatconst _ => .Tfloat
  | .Osingleconst _ => .Tsingle
  | .Olongconst _ => .Tlong

/-- The Cminor type of a Csharpminor expression, if it is well typed. -/
def cty (te : ident → typ) : Csharpminor.expr → Option typ
  | .Evar id => some (te id)
  | .Eaddrof _ => some Tptr
  | .Econst c => some (constTy c)
  | .Eunop op a =>
      if cty te a = some (type_unop op).1 then some (type_unop op).2 else none
  | .Ebinop op a b =>
      if cty te a = some (type_binop op).1.1 ∧ cty te b = some (type_binop op).1.2 then
        some (type_binop op).2
      else none
  | .Eload chunk a => if cty te a = some Tptr then some (type_of_chunk chunk) else none

def optTy (te : ident → typ) : Option ident → typ → Prop
  | none, _ => True
  | some id, t => te id = t

mutual
  /-- Well-typedness of a Csharpminor statement, mirroring Cminor's `wt_stmt`. -/
  def sTy (te : ident → typ) (tret : xtype) : Csharpminor.stmt → Prop
    | .Sskip | .Sexit _ | .Sgoto _ | .Sreturn none => True
    | .Sset id e => cty te e = some (te id)
    | .Sstore chunk a v => cty te a = some Tptr ∧ cty te v = some (type_of_chunk chunk)
    | .Scall optid sg f args =>
        cty te f = some Tptr ∧ args.map (cty te) = (proj_sig_args sg).map some ∧
          optTy te optid (proj_xtype sg.sig_res)
    | .Sbuiltin optid ef args =>
        args.map (cty te) = (proj_sig_args (ef_sig ef)).map some ∧
          optTy te optid (proj_xtype (ef_sig ef).sig_res)
    | .Sseq s1 s2 => sTy te tret s1 ∧ sTy te tret s2
    | .Sifthenelse e s1 s2 => cty te e = some .Tint ∧ sTy te tret s1 ∧ sTy te tret s2
    | .Sloop s | .Sblock s | .Slabel _ s => sTy te tret s
    | .Sswitch isLong e cases =>
        cty te e = some (if isLong then .Tlong else .Tint) ∧ lTy te tret cases ∧
          lKeys (modOf isLong) cases = true
    | .Sreturn (some e) => cty te e = some (proj_xtype tret)

  def lTy (te : ident → typ) (tret : xtype) : Csharpminor.lbl_stmt → Prop
    | .LSnil => True
    | .LScons _ s rest => sTy te tret s ∧ lTy te tret rest
end

end Csharpminor

/-! ## Cminorgen preserves typing -/

section Cminorgen

open CompCert4Lean.Cfrontend.Cminorgen
open CompCert4Lean.Backend.Cminortyping

variable {te : ident → typ}

theorem transl_expr_wt (cenv : compilenv) :
    ∀ (a : Csharpminor.expr) {b t}, transl_expr cenv a = .OK b → cty te a = some t →
      wt_expr te b t
  | .Evar id, b, t, h, hc => by
      simp only [transl_expr] at h; cases h
      simp only [cty, Option.some.injEq] at hc; subst hc; exact wt_Evar _ _
  | .Eaddrof id, b, t, h, hc => by
      simp only [transl_expr] at h; cases h
      simp only [cty, Option.some.injEq] at hc; subst hc
      unfold var_addr; split
      · exact wt_Econst _ (.Oaddrstack _)
      · exact wt_Econst _ (.Oaddrsymbol _ _)
  | .Econst c, b, t, h, hc => by
      simp only [transl_expr] at h; cases h
      simp only [cty, Option.some.injEq] at hc; subst hc
      cases c <;> exact wt_Econst _ _
  | .Eunop op a, b, t, h, hc => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i a' ha; cases h
        simp only [cty] at hc; split at hc
        · rename_i h1; cases hc
          exact wt_Eunop _ _ _ _ _ rfl (transl_expr_wt cenv a ha h1)
        · cases hc
  | .Ebinop op a1 a2, b, t, h, hc => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i a1' ha1
        split at h
        · cases h
        · rename_i a2' ha2; cases h
          simp only [cty] at hc; split at hc
          · rename_i h1; cases hc
            exact wt_Ebinop _ _ _ _ _ _ _ rfl (transl_expr_wt cenv a1 ha1 h1.1)
              (transl_expr_wt cenv a2 ha2 h1.2)
          · cases hc
  | .Eload chunk a, b, t, h, hc => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i a' ha; cases h
        simp only [cty] at hc; split at hc
        · rename_i h1; cases hc
          exact wt_Eload _ _ _ (transl_expr_wt cenv a ha h1)
        · cases hc

theorem transl_exprlist_wt (cenv : compilenv) :
    ∀ (al : List Csharpminor.expr) {bl tl}, transl_exprlist cenv al = .OK bl →
      al.map (cty te) = tl.map some → Lib.Coqlib.list_forall2 (wt_expr te) bl tl
  | [], bl, tl, h, hc => by
      simp only [transl_exprlist] at h; cases h
      cases tl with
      | nil => exact .nil _
      | cons => simp at hc
  | a :: al, bl, tl, h, hc => by
      simp only [transl_exprlist] at h
      split at h
      · cases h
      · rename_i a' ha
        split at h
        · cases h
        · rename_i al' hal; cases h
          cases tl with
          | nil => simp at hc
          | cons t tl =>
              simp only [List.map_cons, List.cons.injEq] at hc
              exact .cons _ _ (transl_expr_wt cenv a ha hc.1)
                (transl_exprlist_wt cenv al hal hc.2)

theorem optTy_wt {optid : Option ident} {x : xtype} (h : optTy te optid (proj_xtype x)) :
    wt_opt_assign te optid x := by
  cases optid with
  | none => trivial
  | some id => exact h.symm

mutual
  theorem transl_stmt_wt (cenv : compilenv) {tret : xtype} :
      ∀ (xenv : exit_env) (s : Csharpminor.stmt) {s' : Backend.Cminor.stmt},
        transl_stmt cenv xenv s = .OK s' → sTy te tret s → wt_stmt te tret s'
    | xenv, .Sskip, s', h, _ => by simp only [transl_stmt] at h; cases h; exact wt_Sskip _ _
    | xenv, .Sset id e, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i e' he; cases h
          exact wt_Sassign _ _ _ _ (transl_expr_wt cenv e he hs)
    | xenv, .Sstore chunk a v, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i a' ha
          split at h
          · cases h
          · rename_i v' hv; cases h
            exact wt_Sstore _ _ _ _ _ (transl_expr_wt cenv a ha hs.1)
              (transl_expr_wt cenv v hv hs.2)
    | xenv, .Scall optid sg f args, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i f' hf
          split at h
          · cases h
          · rename_i args' hargs; cases h
            exact wt_Scall _ _ _ _ _ _ (transl_expr_wt cenv f hf hs.1)
              (transl_exprlist_wt cenv args hargs hs.2.1) (optTy_wt hs.2.2)
    | xenv, .Sbuiltin optid ef args, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i args' hargs; cases h
          exact wt_Sbuiltin _ _ _ _ _ (transl_exprlist_wt cenv args hargs hs.1)
            (optTy_wt hs.2)
    | xenv, .Sseq s1 s2, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact wt_Sseq _ _ _ _ (transl_stmt_wt cenv xenv s1 h1 hs.1)
              (transl_stmt_wt cenv xenv s2 h2 hs.2)
    | xenv, .Sifthenelse e s1 s2, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i e' he
          split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              exact wt_Sifthenelse _ _ _ _ _ (transl_expr_wt cenv e he hs.1)
                (transl_stmt_wt cenv xenv s1 h1 hs.2.1) (transl_stmt_wt cenv xenv s2 h2 hs.2.2)
    | xenv, .Sloop s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact wt_Sloop _ _ _ (transl_stmt_wt cenv xenv s h1 hs)
    | xenv, .Sblock s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact wt_Sblock _ _ _ (transl_stmt_wt cenv (true :: xenv) s h1 hs)
    | xenv, .Sexit n, s', h, _ => by simp only [transl_stmt] at h; cases h; exact wt_Sexit _ _ _
    | xenv, .Sswitch isLong e cases, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i e' he
          exact transl_lblstmt_wt cenv _ cases _ h
            (wt_Sswitch _ _ _ _ _ _ (transl_expr_wt cenv e he hs.1)) hs.2.1
    | xenv, .Sreturn none, s', h, _ => by
        simp only [transl_stmt] at h; cases h; exact wt_Sreturn_none _ _
    | xenv, .Sreturn (some e), s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i e' he; cases h
          exact wt_Sreturn_some _ _ _ (transl_expr_wt cenv e he hs)
    | xenv, .Slabel l s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact wt_Slabel _ _ _ _ (transl_stmt_wt cenv xenv s h1 hs)
    | xenv, .Sgoto l, s', h, _ => by simp only [transl_stmt] at h; cases h; exact wt_Sgoto _ _ _

  theorem transl_lblstmt_wt (cenv : compilenv) {tret : xtype} :
      ∀ (xenv : exit_env) (ls : Csharpminor.lbl_stmt) (body : Backend.Cminor.stmt)
        {s' : Backend.Cminor.stmt},
        transl_lblstmt cenv xenv ls body = .OK s' → wt_stmt te tret body → lTy te tret ls →
          wt_stmt te tret s'
    | xenv, .LSnil, body, s', h, hb, _ => by
        simp only [transl_lblstmt] at h; cases h
        exact wt_Sseq _ _ _ _ (wt_Sblock _ _ _ hb) (wt_Sskip _ _)
    | xenv, .LScons _ s rest, body, s', h, hb, hl => by
        simp only [transl_lblstmt] at h
        split at h
        · cases h
        · rename_i t ht
          exact transl_lblstmt_wt cenv xenv.tail rest _ h
            (wt_Sseq _ _ _ _ (wt_Sblock _ _ _ hb) (transl_stmt_wt cenv xenv s ht hl.1)) hl.2
end

/-- Every switch of a Cminor statement has its case keys in `[0, modulus)`. -/
def SwKeys : Backend.Cminor.stmt → Prop
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => SwKeys s1 ∧ SwKeys s2
  | .Sloop s | .Sblock s | .Slabel _ s => SwKeys s
  | .Sswitch isLong _ cases _ =>
      ∀ p ∈ cases, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ (modOf isLong)
  | _ => True

theorem switch_table_keys {m : Z} :
    ∀ (ls : Csharpminor.lbl_stmt) (k : Nat), lKeys m ls = true →
      ∀ p ∈ (switch_table ls k).1, 0 ≤ intOfZ p.1 ∧ intOfZ p.1 < intOfZ m
  | .LSnil, _, _, p, hp => by simp [switch_table] at hp
  | .LScons none _ rest, k, h, p, hp => by
      simp only [lKeys, keyOk, Bool.true_and] at h
      exact switch_table_keys rest (k + 1) h p hp
  | .LScons (some n) _ rest, k, h, p, hp => by
      simp only [lKeys, keyOk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [switch_table, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1
      · exact switch_table_keys rest (k + 1) h.2 p hp

mutual
  theorem transl_stmt_keys (cenv : compilenv) {tret : xtype} :
      ∀ (xenv : exit_env) (s : Csharpminor.stmt) {s' : Backend.Cminor.stmt},
        transl_stmt cenv xenv s = .OK s' → sTy te tret s → SwKeys s'
    | xenv, .Sskip, s', h, _ => by simp only [transl_stmt] at h; cases h; trivial
    | xenv, .Sset id e, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; trivial
    | xenv, .Sstore chunk a v, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; trivial
    | xenv, .Scall optid sg f args, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; trivial
    | xenv, .Sbuiltin optid ef args, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; trivial
    | xenv, .Sseq s1 s2, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨transl_stmt_keys cenv xenv s1 h1 hs.1, transl_stmt_keys cenv xenv s2 h2 hs.2⟩
    | xenv, .Sifthenelse e s1 s2, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              exact ⟨transl_stmt_keys cenv xenv s1 h1 hs.2.1,
                transl_stmt_keys cenv xenv s2 h2 hs.2.2⟩
    | xenv, .Sloop s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_keys (s' := t1) cenv xenv s h1 hs
    | xenv, .Sblock s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_keys (s' := t1) cenv (true :: xenv) s h1 hs
    | xenv, .Sexit n, s', h, _ => by simp only [transl_stmt] at h; cases h; trivial
    | xenv, .Sswitch isLong e cases, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · exact transl_lblstmt_keys cenv _ cases _ h
            (switch_table_keys cases 0 hs.2.2) hs.2.1
    | xenv, .Sreturn none, s', h, _ => by
        simp only [transl_stmt] at h; cases h; trivial
    | xenv, .Sreturn (some e), s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; trivial
    | xenv, .Slabel l s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_keys (s' := t1) cenv xenv s h1 hs
    | xenv, .Sgoto l, s', h, _ => by simp only [transl_stmt] at h; cases h; trivial

  theorem transl_lblstmt_keys (cenv : compilenv) {tret : xtype} :
      ∀ (xenv : exit_env) (ls : Csharpminor.lbl_stmt) (body : Backend.Cminor.stmt)
        {s' : Backend.Cminor.stmt},
        transl_lblstmt cenv xenv ls body = .OK s' → SwKeys body → lTy te tret ls → SwKeys s'
    | xenv, .LSnil, body, s', h, hb, _ => by
        simp only [transl_lblstmt] at h; cases h
        exact ⟨hb, trivial⟩
    | xenv, .LScons _ s rest, body, s', h, hb, hl => by
        simp only [transl_lblstmt] at h
        split at h
        · cases h
        · rename_i t ht
          exact transl_lblstmt_keys cenv xenv.tail rest _ h
            ⟨hb, transl_stmt_keys cenv xenv s ht hl.1⟩ hl.2
end

end Cminorgen

/-! ## Cshmgen produces well-typed Csharpminor -/

section Cshmgen

open CompCert4Lean.Cfrontend.Cshmgen

variable {ce : composite_env} {te : ident → typ}

local macro "cty_simp" : tactic =>
  `(tactic| simp_all [cty, type_unop, type_binop, constTy, make_intconst, make_longconst,
    make_floatconst, make_singleconst, make_singleoffloat, make_floatofsingle, Tptr,
    X86_64.Archi.ptr64])

theorem cmpu_ne_zero_ty {e} (h : cty te e = some .Tint) :
    cty te (make_cmpu_ne_zero e) = some .Tint := by
  unfold make_cmpu_ne_zero; split
  all_goals first | exact h | cty_simp

theorem cast_int_ty {e sz si} (h : cty te e = some .Tint) :
    cty te (make_cast_int e sz si) = some .Tint := by
  cases sz <;> cases si <;> simp only [make_cast_int] <;> first
    | exact h | exact cmpu_ne_zero_ty h | cty_simp

section Conv
variable {e : Csharpminor.expr} (sg : signedness)
theorem floatofint_ty (h : cty te e = some .Tint) : cty te (make_floatofint e sg) = some .Tfloat := by
  cases sg <;> simp_all [make_floatofint, cty, type_unop]
theorem singleofint_ty (h : cty te e = some .Tint) : cty te (make_singleofint e sg) = some .Tsingle := by
  cases sg <;> simp_all [make_singleofint, cty, type_unop]
theorem intoffloat_ty (h : cty te e = some .Tfloat) : cty te (make_intoffloat e sg) = some .Tint := by
  cases sg <;> simp_all [make_intoffloat, cty, type_unop]
theorem intofsingle_ty (h : cty te e = some .Tsingle) : cty te (make_intofsingle e sg) = some .Tint := by
  cases sg <;> simp_all [make_intofsingle, cty, type_unop]
theorem longofint_ty (h : cty te e = some .Tint) : cty te (make_longofint e sg) = some .Tlong := by
  cases sg <;> simp_all [make_longofint, cty, type_unop]
theorem floatoflong_ty (h : cty te e = some .Tlong) : cty te (make_floatoflong e sg) = some .Tfloat := by
  cases sg <;> simp_all [make_floatoflong, cty, type_unop]
theorem singleoflong_ty (h : cty te e = some .Tlong) : cty te (make_singleoflong e sg) = some .Tsingle := by
  cases sg <;> simp_all [make_singleoflong, cty, type_unop]
theorem longoffloat_ty (h : cty te e = some .Tfloat) : cty te (make_longoffloat e sg) = some .Tlong := by
  cases sg <;> simp_all [make_longoffloat, cty, type_unop]
theorem longofsingle_ty (h : cty te e = some .Tsingle) : cty te (make_longofsingle e sg) = some .Tlong := by
  cases sg <;> simp_all [make_longofsingle, cty, type_unop]
end Conv

theorem make_cast_ty {t1 t2 e e'} (h : make_cast t1 t2 e = .OK e')
    (he : cty te e = some (T t1)) (hc : castTy t1 t2 = true) : cty te e' = some (T t2) := by
  unfold make_cast at h; unfold castTy at hc
  split at h <;> rename_i hcl <;> simp only [hcl, io, Bool.and_eq_true, tEq_iff] at hc <;>
    cases h
  all_goals first
    | (rw [← hc]; exact he)
    | (obtain ⟨h1, h2⟩ := hc; rw [h1] at he; rw [h2]
       first
         | exact cast_int_ty he | exact cmpu_ne_zero_ty he
         | exact cast_int_ty (intoffloat_ty _ he) | exact cast_int_ty (intofsingle_ty _ he)
         | exact cast_int_ty (by cty_simp)
         | exact floatofint_ty _ he | exact singleofint_ty _ he
         | exact longofint_ty _ he | exact floatoflong_ty _ he | exact singleoflong_ty _ he
         | exact longoffloat_ty _ he | exact longofsingle_ty _ he
         | cty_simp)
    | cases hc

@[simp] theorem chk_eq {b : Bool} {t r : typ} : chk b t = some r ↔ b = true ∧ t = r := by
  unfold chk; split <;> simp_all

theorem make_boolean_ty {e t} (h : cty te e = some (T t)) (hb : boolTy t = true) :
    cty te (make_boolean e t) = some .Tint := by
  unfold make_boolean; unfold boolTy at hb
  split <;> rename_i hc <;> simp only [hc, tEq_iff] at hb <;> rw [hb] at h
  · exact cmpu_ne_zero_ty h
  all_goals first | exact h | cty_simp

theorem transl_unop_ty {op e t e' r} (h : transl_unop op e t = .OK e')
    (he : cty te e = some (T t)) (hr : unopTy op t = some r) : cty te e' = some r := by
  cases op <;> simp only [transl_unop, unopTy, make_notbool, make_notint, make_neg,
    make_absfloat] at h hr <;> split at h <;> rename_i hc <;> simp only [hc] at hr <;>
    cases h
  all_goals first
    | (simp at hr; done)
    | (simp only [chk_eq, tEq_iff] at hr
       obtain ⟨h1, rfl⟩ := hr
       rw [h1] at he
       first
         | (simp [cty, type_unop, floatofint_ty _ he]; done)
         | (simp [cty, type_unop, floatoflong_ty _ he]; done)
         | cty_simp)

theorem make_binarith_ty {cmp iop iopu fop sop lop lopu e1 t1 e2 t2 e' r}
    (h : make_binarith iop iopu fop sop lop lopu e1 t1 e2 t2 = .OK e')
    (h1 : cty te e1 = some (T t1)) (h2 : cty te e2 = some (T t2))
    (hr : binarithTy cmp true t1 t2 = some r)
    (hi : type_binop iop = ((.Tint, .Tint), .Tint))
    (hiu : type_binop iopu = ((.Tint, .Tint), .Tint))
    (hf : type_binop fop = ((.Tfloat, .Tfloat), if cmp then .Tint else .Tfloat))
    (hs : type_binop sop = ((.Tsingle, .Tsingle), if cmp then .Tint else .Tsingle))
    (hl : type_binop lop = ((.Tlong, .Tlong), if cmp then .Tint else .Tlong))
    (hlu : type_binop lopu = ((.Tlong, .Tlong), if cmp then .Tint else .Tlong)) :
    cty te e' = some r := by
  unfold binarithTy at hr
  unfold make_binarith at h
  dsimp only at h hr
  split at hr
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · cases h
    rename_i x1 hx1
    split at h
    · cases h
    rename_i x2 hx2
    have k1 := make_cast_ty hx1 h1 hc.1
    have k2 := make_cast_ty hx2 h2 hc.2
    generalize classify_binarith t1 t2 = c at *
    cases c with
    | bin_case_i s => cases s <;> cases h <;> cases hr <;> simp_all [cty, binarith_type, typ_of_type]
    | bin_case_l s =>
        cases s <;> cases h <;> cases hr <;> cases cmp <;> simp_all [cty, binarith_type, typ_of_type]
    | bin_case_f | bin_case_s => cases h <;> cases hr <;> cases cmp <;> simp_all [cty, binarith_type, typ_of_type]
    | bin_default => cases hr
  · cases hr

theorem make_binarith_int_ty {iop iopu lop lopu e1 t1 e2 t2 e' r}
    (h : make_binarith_int iop iopu lop lopu e1 t1 e2 t2 = .OK e')
    (h1 : cty te e1 = some (T t1)) (h2 : cty te e2 = some (T t2))
    (hr : binarithTy false false t1 t2 = some r)
    (hi : type_binop iop = ((.Tint, .Tint), .Tint))
    (hiu : type_binop iopu = ((.Tint, .Tint), .Tint))
    (hl : type_binop lop = ((.Tlong, .Tlong), .Tlong))
    (hlu : type_binop lopu = ((.Tlong, .Tlong), .Tlong)) :
    cty te e' = some r := by
  unfold binarithTy at hr
  unfold make_binarith_int at h
  dsimp only at h hr
  split at hr
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · cases h
    rename_i x1 hx1
    split at h
    · cases h
    rename_i x2 hx2
    have k1 := make_cast_ty hx1 h1 hc.1
    have k2 := make_cast_ty hx2 h2 hc.2
    generalize classify_binarith t1 t2 = c at *
    cases c with
    | bin_case_i s => cases s <;> cases h <;> cases hr <;> simp_all [cty, binarith_type, typ_of_type]
    | bin_case_l s => cases s <;> cases h <;> cases hr <;> simp_all [cty, binarith_type, typ_of_type]
    | _ => cases hr
  · cases hr

set_option hygiene false in
local macro "ptr_case" : tactic => `(tactic| (
  simp only [chk_eq, io, Bool.and_eq_true, tEq_iff] at hr
  obtain ⟨⟨k1, k2⟩, rfl⟩ := hr
  rw [k1] at he1; rw [k2] at he2
  try simp only [make_add_ptr_int, make_add_ptr_long, make_cmp_ptr] at h
  repeat (first | (split at h; (try cases h)) | cases h)
  all_goals simp_all [cty, constTy, type_unop, type_binop, make_longconst, make_intconst, longofint_ty,
    X86_64.Archi.ptr64]))

set_option maxHeartbeats 1000000 in
theorem transl_binop_ty {op e1 t1 e2 t2 e' r} (h : transl_binop ce op e1 t1 e2 t2 = .OK e')
    (he1 : cty te e1 = some (T t1)) (he2 : cty te e2 = some (T t2))
    (hr : binopTy op t1 t2 = some r) : cty te e' = some r := by
  cases op <;> simp only [binopTy, transl_binop, make_mul, make_div, make_mod, make_and,
    make_or, make_xor] at h hr
  case Oadd =>
    unfold addTy at hr; unfold make_add at h
    cases k1 : typeconv t1 <;> cases k2 : typeconv t2 <;> (try simp only [k1, k2] at h hr)
    all_goals first
      | exact make_binarith_ty h he1 he2 hr rfl rfl rfl rfl rfl rfl
      | ptr_case
  case Osub =>
    unfold subTy at hr; unfold make_sub at h
    cases k1 : typeconv t1 <;> cases k2 : typeconv t2 <;> (try simp only [k1, k2] at h hr)
    all_goals first
      | exact make_binarith_ty h he1 he2 hr rfl rfl rfl rfl rfl rfl
      | ptr_case
  case Oshl =>
    unfold shiftTy at hr; unfold make_shl at h
    cases k1 : typeconv t1 <;> cases k2 : typeconv t2 <;> (try simp only [k1, k2] at h hr)
    all_goals first
      | (simp at hr; done)
      | ptr_case
      | cases h
  case Oshr =>
    unfold shiftTy at hr; unfold make_shr at h
    generalize typeconv t1 = u1 at h hr
    generalize typeconv t2 = u2 at h hr
    rcases u1 with _ | ⟨sz1, sg1, _⟩ | ⟨sg1, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases u2 with _ | ⟨sz2, sg2, _⟩ | ⟨sg2, _⟩ | _ | _ | _ | _ | _ | _ <;>
      (try simp only at h hr) <;> (try cases sz1) <;> (try cases sg1) <;> (try simp only at h hr)
    all_goals first
      | (simp at hr; done)
      | ptr_case
      | cases h
  all_goals first
    | exact make_binarith_ty h he1 he2 hr rfl rfl rfl rfl rfl rfl
    | exact make_binarith_int_ty h he1 he2 hr rfl rfl rfl rfl
    | (unfold cmpTy at hr; unfold make_cmp at h
       cases k1 : typeconv t1 <;> cases k2 : typeconv t2 <;> (try simp only [k1, k2] at h hr)
       all_goals first
         | exact make_binarith_ty h he1 he2 hr rfl rfl rfl rfl rfl rfl
         | ptr_case)

theorem access_mode_value {ty chunk} (h : access_mode ty = .By_value chunk) :
    type_of_chunk chunk = T ty := by
  unfold access_mode at h; split at h <;> cases h <;> rfl

theorem access_mode_ref {ty} (h : access_mode ty = .By_reference ∨ access_mode ty = .By_copy) :
    T ty = Tptr := by
  unfold access_mode at h; split at h <;> simp at h <;> rfl

theorem carrier_ty (sz : intsize) : type_of_chunk (chunk_for_carrier sz) = .Tint := by
  cases sz <;> rfl

theorem make_load_ty {addr ty bf c} (h : make_load addr ty bf = .OK c)
    (ha : cty te addr = some Tptr)
    (hb : ∀ sz sg pos w, bf = .Bits sz sg pos w → T ty = .Tint) :
    cty te c = some (T ty) := by
  cases bf with
  | Full =>
      simp only [make_load] at h
      split at h <;> rename_i hm <;> cases h
      · simp [cty, ha, access_mode_value hm]
      · rw [access_mode_ref (.inl hm)]; exact ha
      · rw [access_mode_ref (.inr hm)]; exact ha
  | Bits sz sg pos w =>
      rw [hb _ _ _ _ rfl]
      simp only [make_load, make_extract_bitfield] at h
      split at h
      · cases h
        have hc := carrier_ty sz
        by_cases hop : (decide (sz = .IBool) || decide (sg = .Unsigned)) = true <;>
          simp_all [cty, type_binop, make_intconst, constTy]
      · cases h

theorem make_field_access_ty {t f a a' bf} (h : make_field_access ce t f a = .OK (a', bf))
    (ha : cty te a = some Tptr) : cty te a' = some Tptr ∧ fieldBf ce t f = some bf := by
  unfold make_field_access at h
  dsimp only at h
  split at h
  · cases h
  · rename_i ofs bf' hoff
    simp only [X86_64.Archi.ptr64, ite_true, Common.Errors.res.OK.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cty_simp, ?_⟩
    unfold fieldBf
    split at hoff
    · split at hoff
      · cases hoff
      · rename_i co hco; simp [hco, hoff]
    · split at hoff
      · cases hoff
      · rename_i co hco; simp [hco, hoff]
    · cases hoff

theorem exprTy_addrof {b ty} :
    exprTy ce te (.Eaddrof b ty) = (tEq (T ty) Tptr && lvTy ce te b && bfOkTy ce b) := by
  cases b <;> simp [exprTy, lvTy, bfOkTy, Bool.and_assoc]

mutual
  theorem transl_expr_ty :
      ∀ (e : expr) {c}, transl_expr ce e = .OK c → exprTy ce te e = true →
        cty te c = some (T (typeof e))
    | .Econst_int _ ty, c, h, hy | .Econst_float _ ty, c, h, hy
    | .Econst_single _ ty, c, h, hy | .Econst_long _ ty, c, h, hy => by
        simp only [transl_expr] at h; cases h
        simp only [exprTy, tEq_iff] at hy
        simp [cty, constTy, typeof, hy, make_intconst, make_floatconst, make_singleconst,
          make_longconst]
    | .Evar id ty, c, h, _ => by
        simp only [transl_expr] at h
        exact make_load_ty h rfl (fun _ _ _ _ h => by cases h)
    | .Etempvar id ty, c, h, hy => by
        simp only [transl_expr] at h; cases h
        simp only [exprTy, tEq_iff] at hy
        simp [cty, typeof, hy]
    | .Ederef b ty, c, h, hy => by
        simp only [exprTy, Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb hb
          have k := transl_expr_ty b hb hy.1
          rw [hy.2] at k
          exact make_load_ty h k (fun _ _ _ _ h => by cases h)
    | .Eaddrof b ty, c, h, hy => by
        rw [exprTy_addrof] at hy
        simp only [Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb hb; cases h
          simp only [typeof, hy.1.1]
          exact (transl_lvalue_ty b hb hy.1.2).1
        · cases h
    | .Eunop op b ty, c, h, hy => by
        simp only [exprTy, Bool.and_eq_true, beq_iff_eq] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb hb
          exact transl_unop_ty h (transl_expr_ty b hb hy.1) hy.2
    | .Ebinop op b1 b2 ty, c, h, hy => by
        simp only [exprTy, Bool.and_eq_true, beq_iff_eq] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb1 hb1
          split at h
          · cases h
          · rename_i tb2 hb2
            exact transl_binop_ty h (transl_expr_ty b1 hb1 hy.1.1)
              (transl_expr_ty b2 hb2 hy.1.2) hy.2
    | .Ecast b ty, c, h, hy => by
        simp only [exprTy, Bool.and_eq_true] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb hb
          exact make_cast_ty h (transl_expr_ty b hb hy.1) hy.2
    | .Efield b f ty, c, h, hy => by
        simp only [exprTy, Bool.and_eq_true, tEq_iff] at hy
        obtain ⟨⟨hb1, hb2⟩, hbf⟩ := hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · rename_i tb hb
          split at h
          · cases h
          · rename_i addr bf hfa
            have k := transl_expr_ty b hb hb1
            rw [hb2] at k
            obtain ⟨ka, kf⟩ := make_field_access_ty hfa k
            refine make_load_ty h ka (fun sz sg pos w hbits => ?_)
            subst hbits
            simp only [bfTy, kf, tEq_iff] at hbf
            exact hbf
    | .Esizeof ty' ty, c, h, hy | .Ealignof ty' ty, c, h, hy => by
        simp only [exprTy, tEq_iff] at hy
        simp only [transl_expr] at h
        split at h
        · cases h
        · cases h; simp [typeof, hy, cty, constTy, make_ptrofsconst, make_longconst,
            X86_64.Archi.ptr64]

  theorem transl_lvalue_ty :
      ∀ (e : expr) {c bf}, transl_lvalue ce e = .OK (c, bf) → lvTy ce te e = true →
        cty te c = some Tptr ∧ lvBf ce e = some bf
    | .Evar id ty, c, bf, h, _ => by
        simp only [transl_lvalue, Common.Errors.res.OK.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
    | .Ederef b ty, c, bf, h, hy => by
        simp only [lvTy, Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_lvalue] at h
        split at h
        · cases h
        · rename_i tb hb
          simp only [Common.Errors.res.OK.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have k := transl_expr_ty b hb hy.1
          rw [hy.2] at k
          exact ⟨k, rfl⟩
    | .Efield b f ty, c, bf, h, hy => by
        simp only [lvTy, Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_lvalue] at h
        split at h
        · cases h
        · rename_i tb hb
          have k := transl_expr_ty b hb hy.1
          rw [hy.2] at k
          exact make_field_access_ty h k
    | .Econst_int .., _, _, h, _ | .Econst_float .., _, _, h, _ | .Econst_single .., _, _, h, _
    | .Econst_long .., _, _, h, _ | .Etempvar .., _, _, h, _ | .Eaddrof .., _, _, h, _
    | .Eunop .., _, _, h, _ | .Ebinop .., _, _, h, _ | .Ecast .., _, _, h, _
    | .Esizeof .., _, _, h, _ | .Ealignof .., _, _, h, _ => by
        simp [transl_lvalue] at h; cases h
end

theorem make_store_ty {tret addr ty bf rhs st} (h : make_store ce addr ty bf rhs = .OK st)
    (ha : cty te addr = some Tptr) (hr : cty te rhs = some (T ty))
    (hb : ∀ sz sg pos w, bf = .Bits sz sg pos w → T ty = .Tint) : sTy te tret st := by
  cases bf with
  | Full =>
      simp only [make_store] at h
      split at h <;> rename_i hm
      · cases h; exact ⟨ha, by rw [access_mode_value hm]; exact hr⟩
      · simp only [make_memcpy] at h
        split at h
        · cases h
        · cases h
          rw [access_mode_ref (.inr hm)] at hr
          exact ⟨by simp [ha, hr, proj_sig_args, ef_sig, proj_xtype], trivial⟩
      · cases h
  | Bits sz sg pos w =>
      rw [hb _ _ _ _ rfl] at hr
      simp only [make_store, make_store_bitfield] at h
      split at h
      · cases h
        refine ⟨ha, ?_⟩
        rw [carrier_ty]
        simp [cty, ha, hr, carrier_ty, type_binop, make_intconst, constTy]
      · cases h

theorem argtype_ty (t : type) : proj_xtype (argtype_of_type t) = T t := by
  unfold argtype_of_type; split <;> rfl

theorem typlist_ty : ∀ (al : List expr) tl,
    (typlist_of_arglist al tl).map proj_xtype = argTys al tl
  | [], _ => rfl
  | _ :: al, _ :: tl => by simp [typlist_of_arglist, argTys, argtype_ty, typlist_ty al tl]
  | _ :: al, [] => by simp [typlist_of_arglist, argTys, argtype_ty, typlist_ty al []]

theorem transl_arglist_ty : ∀ (al : List expr) tl {cl}, transl_arglist ce al tl = .OK cl →
    argsTy ce te al tl = true → cl.map (cty te) = (argTys al tl).map some
  | [], [], cl, h, _ => by simp only [transl_arglist] at h; cases h; rfl
  | [], _ :: _, cl, h, _ => by simp [transl_arglist] at h; cases h
  | a :: al, t :: tl, cl, h, hy => by
      simp only [argsTy, Bool.and_eq_true] at hy
      simp only [transl_arglist] at h
      split at h
      · cases h
      · rename_i ta hta
        split at h
        · cases h
        · rename_i ta' hta'
          split at h
          · cases h
          · rename_i tal htal; cases h
            simp only [List.map_cons, argTys, List.cons.injEq]
            exact ⟨make_cast_ty hta' (transl_expr_ty a hta hy.1.1) hy.1.2,
              transl_arglist_ty al tl htal hy.2⟩
  | a :: al, [], cl, h, hy => by
      simp only [argsTy, Bool.and_eq_true] at hy
      simp only [transl_arglist] at h
      split at h
      · cases h
      · rename_i ta hta
        split at h
        · cases h
        · rename_i ta' hta'
          split at h
          · cases h
          · rename_i tal htal; cases h
            simp only [List.map_cons, argTys, List.cons.injEq]
            exact ⟨make_cast_ty hta' (transl_expr_ty a hta hy.1.1) hy.1.2,
              transl_arglist_ty al [] htal hy.2⟩

theorem optTyB_iff {x : Option ident} {t} : optTyB te x t = true ↔ optTy te x t := by
  cases x <;> simp [optTyB, optTy]

theorem normalization_ty {id t} (h : te id = .Tint) :
    cty te (make_normalization t (.Evar id)) = some (te id) := by
  unfold make_normalization; split <;> simp [cty, type_unop, h]

theorem needs_normalization_int {x : xtype}
    (h : X86.Conventions1.return_value_needs_normalization x = true) : proj_xtype x = .Tint := by
  cases x <;> simp_all [X86.Conventions1.return_value_needs_normalization, proj_xtype]

theorem make_funcall_ty {tret x res sg fn args}
    (hf : cty te fn = some Tptr) (ha : args.map (cty te) = (proj_sig_args sg).map some)
    (ho : optTy te x (proj_xtype sg.sig_res)) :
    sTy te tret (make_funcall x res sg fn args) := by
  unfold make_funcall
  split
  · rename_i id hn
    refine ⟨⟨hf, ha, ho⟩, ?_⟩
    have : te id = .Tint := by
      simp only [optTy] at ho; rw [ho]; exact needs_normalization_int hn
    exact normalization_ty this
  · exact ⟨hf, ha, ho⟩

/-- Cshmgen copies case labels. -/
theorem transl_lbl_stmt_keys {m : Z} {tyret nbrk ncnt} :
    ∀ (sl : labeled_statements) {tsl}, Cshmgen.transl_lbl_stmt ce tyret nbrk ncnt sl = .OK tsl →
      lblKeys m sl = true → lKeys m tsl = true
  | .LSnil, tsl, h, _ => by simp only [Cshmgen.transl_lbl_stmt] at h; cases h; rfl
  | .LScons c s sl, tsl, h, hk => by
      simp only [lblKeys, Bool.and_eq_true] at hk
      simp only [Cshmgen.transl_lbl_stmt] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i tsl' h2; cases h
          simp only [lKeys, Bool.and_eq_true]
          exact ⟨hk.1, transl_lbl_stmt_keys sl h2 hk.2⟩

mutual
  theorem transl_statement_ty {tyret} :
      ∀ (s : statement) nbrk ncnt {s'}, transl_statement ce tyret nbrk ncnt s = .OK s' →
        stmtTy ce te tyret s = true → sTy te (rettype_of_type tyret) s'
    | .Sskip, _, _, s', h, _ | .Sbreak, _, _, s', h, _ | .Scontinue, _, _, s', h, _
    | .Sgoto _, _, _, s', h, _ | .Sreturn none, _, _, s', h, _ => by
        simp only [transl_statement] at h; cases h <;> trivial
    | .Sassign b c, _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        obtain ⟨⟨⟨hb, hbf⟩, hc⟩, hcast⟩ := hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i tb bf htb
          split at h
          · cases h
          · rename_i tc htc
            split at h
            · cases h
            · rename_i tc' htc'
              obtain ⟨ka, kb⟩ := transl_lvalue_ty b htb hb
              refine make_store_ty h ka (make_cast_ty htc' (transl_expr_ty c htc hc) hcast) ?_
              intro sz sg pos w hbits
              subst hbits
              cases b with
              | Efield c' f ty =>
                  simp only [lvBf] at kb
                  simp only [bfOkTy, bfTy, kb, tEq_iff] at hbf
                  exact hbf
              | Evar | Ederef => simp [lvBf] at kb
              | _ => simp [lvBf] at kb
    | .Sset x b, _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i tb htb; cases h
          show cty te tb = some (te x)
          rw [hy.2]; exact transl_expr_ty b htb hy.1
    | .Scall x b cl, _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        obtain ⟨hb, hy⟩ := hy
        simp only [transl_statement] at h
        split at h <;> rename_i heq
        all_goals first
          | cases h
          | (simp only [heq, Bool.and_eq_true, optTyB_iff] at hy
             split at h
             · cases h
             · rename_i tb htb
               split at h
               · cases h
               · rename_i tcl htcl; cases h
                 have k := transl_expr_ty b htb hb
                 rw [heq] at k
                 exact make_funcall_ty k
                   (by rw [transl_arglist_ty cl _ htcl hy.1, proj_sig_args, typlist_ty])
                   hy.2)
    | .Sbuiltin x ef tys bl, _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true, beq_iff_eq, optTyB_iff] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i tbl htbl; cases h
          exact ⟨by rw [transl_arglist_ty bl tys htbl hy.1.1, proj_sig_args, hy.1.2], hy.2⟩
    | .Ssequence s1 s2, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨transl_statement_ty (s' := t1) s1 _ _ h1 hy.1,
              transl_statement_ty (s' := t2) s2 _ _ h2 hy.2⟩
    | .Sloop s1 s2, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨transl_statement_ty (s' := t1) s1 _ _ h1 hy.1,
              transl_statement_ty (s' := t2) s2 _ _ h2 hy.2⟩
    | .Sifthenelse e s1 s2, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        obtain ⟨⟨⟨he, hbool⟩, hy1⟩, hy2⟩ := hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i te' hte
          split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              exact ⟨make_boolean_ty (transl_expr_ty e hte he) hbool,
                transl_statement_ty s1 _ _ h1 hy1, transl_statement_ty s2 _ _ h2 hy2⟩
    | .Sreturn (some e), _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true, tEq_iff] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i te' hte
          split at h
          · cases h
          · rename_i te'' hte'; cases h
            show cty te te'' = _
            rw [← hy.2]; exact make_cast_ty hte' (transl_expr_ty e hte hy.1.1) hy.1.2
    | .Sswitch a sl, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i ta hta
          split at h
          · cases h
          · rename_i tsl htsl
            have k := transl_expr_ty a hta hy.1.1
            have kl := transl_lbl_stmt_ty sl _ _ htsl hy.1.2
            have kk := transl_lbl_stmt_keys sl htsl hy.2
            split at h
            · rename_i heq; rw [heq] at k kk; cases h; exact ⟨k, kl, kk⟩
            · rename_i heq; rw [heq] at k kk; cases h; exact ⟨k, kl, kk⟩
            · cases h
    | .Slabel l s, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_statement_ty (s' := t1) s _ _ h1 hy

  theorem transl_lbl_stmt_ty {tyret} :
      ∀ (sl : labeled_statements) nbrk ncnt {sl'},
        transl_lbl_stmt ce tyret nbrk ncnt sl = .OK sl' →
        lblTy ce te tyret sl = true → lTy te (rettype_of_type tyret) sl'
    | .LSnil, _, _, sl', h, _ => by simp only [transl_lbl_stmt] at h; cases h; trivial
    | .LScons _ s sl, nbrk, ncnt, sl', h, hy => by
        simp only [lblTy, Bool.and_eq_true] at hy
        simp only [transl_lbl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            exact ⟨transl_statement_ty s _ _ h1 hy.1, transl_lbl_stmt_ty sl _ _ h2 hy.2⟩
end

end Cshmgen

/-! ## Functions and programs -/

section Program

open CompCert4Lean.Backend.Cminortyping

theorem params_ty {f : function}
    (h : f.fn_params.all (fun p => tEq (tenv f p.1) (T p.2)) = true) :
    List.map (tenv f) (f.fn_params.map Prod.fst) =
      proj_sig_args (Cshmgen.signature_of_function f) := by
  simp only [List.all_eq_true, tEq_iff] at h
  simp only [Cshmgen.signature_of_function, proj_sig_args, List.map_map]
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp, argtype_ty]
  exact h p hp

/-- The Cminor function obtained from a checked Clight function is well typed. -/
theorem function_wt {ce : composite_env} {f : function} {f' : Csharpminor.function}
    {g : Backend.Cminor.function} (hty : functionTy ce f = true)
    (h1 : Cshmgen.transl_function ce f = .OK f') (h2 : Cminorgen.transl_function f' = .OK g) :
    List.map (tenv f) g.fn_params = proj_sig_args g.fn_sig ∧
      wt_stmt (tenv f) g.fn_sig.sig_res g.fn_body := by
  simp only [functionTy, Bool.and_eq_true] at hty
  unfold Cshmgen.transl_function at h1
  split at h1
  · cases h1
  · rename_i body hbody
    split at h1
    · cases h1
    · cases h1
      have hs := transl_statement_ty _ _ _ hbody hty.1
      unfold Cminorgen.transl_function at h2
      dsimp only at h2
      split at h2
      · unfold Cminorgen.transl_funbody at h2
        split at h2
        · cases h2
        · rename_i body' hbody'
          cases h2
          exact ⟨params_ty hty.2, transl_stmt_wt _ _ _ hbody' hs⟩
      · cases h2

/-- Every internal function of the Cminor program comes from an internal Clight
function of `p` through `Cshmgen.transl_function` and `Cminorgen.transl_function`. -/
theorem cminor_source {p : program} {q : Csharpminor.program} {r : Backend.Cminor.program}
    (h1 : Cshmgen.transl_program p = .OK q) (h2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs →
      ∃ f f', (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs ∧
        Cshmgen.transl_function p.prog_comp_env f = .OK f' ∧
        Cminorgen.transl_function f' = .OK g := by
  intro i g hm
  unfold Cminorgen.transl_program transform_partial_program transform_partial_program2 at h2
  split at h2
  · cases h2
  rename_i defs2 hd2
  cases h2
  obtain ⟨fd', hm', hfd'⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd2 i _ hm
  cases fd' with
  | External ef =>
      simp only [Cminorgen.transl_fundef, transf_partial_fundef] at hfd'; cases hfd'
  | Internal f' =>
      simp only [Cminorgen.transl_fundef, transf_partial_fundef] at hfd'
      split at hfd'
      · cases hfd'
      rename_i g' hg; cases hfd'
      unfold Cshmgen.transl_program transform_partial_program2 at h1
      split at h1
      · cases h1
      rename_i defs1 hd1
      cases h1
      obtain ⟨fd, hm1, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd1 i _ hm'
      cases fd with
      | External ef args res cc =>
          simp only [Cshmgen.transl_fundef] at hfd
          split at hfd <;> cases hfd
      | Internal f =>
          simp only [Cshmgen.transl_fundef] at hfd
          split at hfd
          · cases hfd
          rename_i f'' hf; cases hfd
          exact ⟨f, f', hm1, hf, hg⟩

/-- Every function of the Cminor program that Cshmgen and Cminorgen produce from a
checked Clight program is well typed, with its parameters at the signature's
types. -/
theorem cminor_wt {p : program} {q : Csharpminor.program} {r : Backend.Cminor.program}
    (hty : programTy p = true) (h1 : Cshmgen.transl_program p = .OK q)
    (h2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs →
      ∃ env, List.map env g.fn_params = proj_sig_args g.fn_sig ∧
        wt_stmt env g.fn_sig.sig_res g.fn_body := by
  intro i g hm
  obtain ⟨f, f', hm1, hf, hg⟩ := cminor_source h1 h2 i g hm
  simp only [programTy, List.all_eq_true] at hty
  exact ⟨_, function_wt (hty _ hm1) hf hg⟩

/-- In a Cminor function obtained from a checked Clight function, every switch
has its case keys in `[0, modulus)`. -/
theorem function_keys {ce : composite_env} {f : function} {f' : Csharpminor.function}
    {g : Backend.Cminor.function} (hty : functionTy ce f = true)
    (h1 : Cshmgen.transl_function ce f = .OK f') (h2 : Cminorgen.transl_function f' = .OK g) :
    SwKeys g.fn_body := by
  simp only [functionTy, Bool.and_eq_true] at hty
  unfold Cshmgen.transl_function at h1
  split at h1
  · cases h1
  · rename_i body hbody
    split at h1
    · cases h1
    · cases h1
      have hs := transl_statement_ty _ _ _ hbody hty.1
      unfold Cminorgen.transl_function at h2
      dsimp only at h2
      split at h2
      · unfold Cminorgen.transl_funbody at h2
        split at h2
        · cases h2
        · rename_i body' hbody'
          cases h2
          exact transl_stmt_keys _ _ _ hbody' hs
      · cases h2

/-- Every switch of the Cminor program obtained from a checked Clight program has
its case keys in `[0, modulus)`. -/
theorem cminor_keys {p : program} {q : Csharpminor.program} {r : Backend.Cminor.program}
    (hty : programTy p = true) (h1 : Cshmgen.transl_program p = .OK q)
    (h2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs → SwKeys g.fn_body := by
  intro i g hm
  obtain ⟨f, f', hm1, hf, hg⟩ := cminor_source h1 h2 i g hm
  simp only [programTy, List.all_eq_true] at hty
  exact function_keys (hty _ hm1) hf hg

/-- Selection's `type_function` succeeds on every function of that Cminor program. -/
theorem cminor_type_function {p : program} {q : Csharpminor.program}
    {r : Backend.Cminor.program} (hty : programTy p = true)
    (h1 : Cshmgen.transl_program p = .OK q) (h2 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs → ∃ env, type_function g = .OK env := by
  intro i g hm
  obtain ⟨env, hp, hb⟩ := cminor_wt hty h1 h2 i g hm
  exact type_function_complete hp hb

end Program

end CompCert4Lean.Cfrontend.ClightTy
