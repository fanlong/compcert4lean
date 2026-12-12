import CompCert4Lean.Cfrontend.Cshmgen

/-!
# A Clight checker that guarantees Cshmgen succeeds

`ClightOk.programOk` is an executable check on Clight programs, stated in
terms of the type classifiers of `Cop` and the layout functions of `Ctypes`.
It asks exactly what `Cshmgen` inspects:
* every cast, operator and conversion has a non-default classification;
* pointer arithmetic is on complete types;
* loads and stores have a usable access mode, and bitfields are in range;
* `&` is applied to an lvalue that is not a bitfield;
* calls go through a function (pointer) type, with matching arity;
* `switch` scrutinises an integer;
* local variables have complete types, and parameters can be stored;
* external functions are declared with their signature.

`transl_program_ok` proves that Cshmgen succeeds on every program the checker
accepts.
-/

namespace CompCert4Lean.Cfrontend.ClightOk

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST (ident)
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.Cshmgen

abbrev res := CompCert4Lean.Common.Errors.res

/-- `r` is a success. -/
def resOk {A : Type} : res A → Bool
  | .OK _ => true
  | .Error _ => false

@[simp] theorem exists_ok {A : Type} {x : A} :
    ∃ y, (Common.Errors.res.OK x : res A) = .OK y := ⟨x, rfl⟩

theorem resOk_iff {A : Type} {r : res A} : resOk r = true ↔ ∃ a, r = .OK a := by
  cases r <;> simp [resOk]

/-! ## Type-level checks -/

def castOk (t1 t2 : type) : Bool :=
  match classify_cast t1 t2 with
  | .cast_case_default => false
  | _ => true

def boolOk (t : type) : Bool :=
  match classify_bool t with
  | .bool_default => false
  | _ => true

def unopOk : unary_operation → type → Bool
  | .Onotbool, t => boolOk t
  | .Onotint, t =>
      match classify_notint t with
      | .notint_default => false
      | _ => true
  | .Oneg, t | .Oabsfloat, t =>
      match classify_neg t with
      | .neg_default => false
      | _ => true

def binarithOk (t1 t2 : type) : Bool :=
  let c := classify_binarith t1 t2
  (match c with
   | .bin_default => false
   | _ => true) &&
    castOk t1 (binarith_type c) && castOk t2 (binarith_type c)

def binarithIntOk (t1 t2 : type) : Bool :=
  let c := classify_binarith t1 t2
  (match c with
   | .bin_case_i _ | .bin_case_l _ => true
   | _ => false) &&
    castOk t1 (binarith_type c) && castOk t2 (binarith_type c)

def addOk (ce : composite_env) (t1 t2 : type) : Bool :=
  match typeconv t1, typeconv t2 with
  | .Tpointer ty _, .Tint _ _ _ => complete_type ce ty
  | .Tpointer ty _, .Tlong _ _ => complete_type ce ty
  | .Tint _ _ _, .Tpointer ty _ => complete_type ce ty
  | .Tlong _ _, .Tpointer ty _ => complete_type ce ty
  | _, _ => binarithOk t1 t2

def subOk (ce : composite_env) (t1 t2 : type) : Bool :=
  match typeconv t1, typeconv t2 with
  | .Tpointer ty _, .Tint _ _ _ => complete_type ce ty
  | .Tpointer ty _, .Tpointer _ _ => complete_type ce ty
  | .Tpointer ty _, .Tlong _ _ => complete_type ce ty
  | _, _ => binarithOk t1 t2

def shiftOk (t1 t2 : type) : Bool :=
  match typeconv t1, typeconv t2 with
  | .Tint _ _ _, .Tint _ _ _ | .Tlong _ _, .Tint _ _ _
  | .Tint _ _ _, .Tlong _ _ | .Tlong _ _, .Tlong _ _ => true
  | _, _ => false

def cmpOk (t1 t2 : type) : Bool :=
  match typeconv t1, typeconv t2 with
  | .Tpointer _ _, .Tpointer _ _ | .Tpointer _ _, .Tint _ _ _
  | .Tint _ _ _, .Tpointer _ _ | .Tpointer _ _, .Tlong _ _
  | .Tlong _ _, .Tpointer _ _ => true
  | _, _ => binarithOk t1 t2

def binopOk (ce : composite_env) : binary_operation → type → type → Bool
  | .Oadd => addOk ce
  | .Osub => subOk ce
  | .Omul | .Odiv => binarithOk
  | .Omod | .Oand | .Oor | .Oxor => binarithIntOk
  | .Oshl | .Oshr => shiftOk
  | .Oeq | .One | .Olt | .Ogt | .Ole | .Oge => cmpOk

/-- The bitfield range check shared by bitfield loads and stores. -/
def bitsOk (sz : intsize) (pos width : Z) : Bool :=
  resOk (make_extract_bitfield sz .Signed pos width (.Evar Foundation.Numbers.Rocq.Coq.xH))

def loadOk (ty : type) : bitfield → Bool
  | .Full =>
      match access_mode ty with
      | .By_nothing => false
      | _ => true
  | .Bits sz _ pos width => bitsOk sz pos width

def storeOk (ce : composite_env) (ty : type) : bitfield → Bool
  | .Full =>
      match access_mode ty with
      | .By_value _ => true
      | .By_copy => complete_type ce ty
      | _ => false
  | .Bits sz _ pos width => bitsOk sz pos width

/-- The bitfield of field `f` of an object of type `ty`, if it exists. -/
def fieldBf (ce : composite_env) (ty : type) (f : ident) : Option bitfield :=
  match ty with
  | .Tstruct id _ =>
      match Lib.Maps.PTree.get id ce with
      | none => none
      | some co =>
          match field_offset ce f co.co_members with
          | .OK (_, bf) => some bf
          | .Error _ => none
  | .Tunion id _ =>
      match Lib.Maps.PTree.get id ce with
      | none => none
      | some co =>
          match union_field_offset ce f co.co_members with
          | .OK (_, bf) => some bf
          | .Error _ => none
  | _ => none

/-- The bitfield an lvalue designates; `none` if it is not an lvalue. -/
def lvBf (ce : composite_env) : expr → Option bitfield
  | .Evar _ _ | .Ederef _ _ => some .Full
  | .Efield b f _ => fieldBf ce (typeof b) f
  | _ => none

/-! ## Expressions and statements -/

def exprOk (ce : composite_env) : expr → Bool
  | .Econst_int _ _ | .Econst_float _ _ | .Econst_single _ _ | .Econst_long _ _
  | .Etempvar _ _ => true
  | .Evar _ ty => loadOk ty .Full
  | .Ederef b ty => exprOk ce b && loadOk ty .Full
  | .Eaddrof b _ =>
      lvBf ce b == some .Full &&
        match b with
        | .Evar _ _ => true
        | .Ederef c _ => exprOk ce c
        | .Efield c _ _ => exprOk ce c
        | _ => false
  | .Eunop op b _ => exprOk ce b && unopOk op (typeof b)
  | .Ebinop op b c _ => exprOk ce b && exprOk ce c && binopOk ce op (typeof b) (typeof c)
  | .Ecast b ty => exprOk ce b && castOk (typeof b) ty
  | .Efield b f ty =>
      exprOk ce b &&
        match fieldBf ce (typeof b) f with
        | some bf => loadOk ty bf
        | none => false
  | .Esizeof ty' _ | .Ealignof ty' _ => complete_type ce ty'

/-- `b` is an lvalue whose address computation succeeds. -/
def lvOk (ce : composite_env) (b : expr) : Bool :=
  (lvBf ce b).isSome &&
    match b with
    | .Evar _ _ => true
    | .Ederef c _ => exprOk ce c
    | .Efield c _ _ => exprOk ce c
    | _ => false

def argsOk (ce : composite_env) : List expr → List type → Bool
  | [], [] => true
  | [], _ :: _ => false
  | a :: as, t :: ts => exprOk ce a && castOk (typeof a) t && argsOk ce as ts
  | a :: as, [] =>
      exprOk ce a && castOk (typeof a) (default_argument_conversion (typeof a)) &&
        argsOk ce as []

def calleeOk : type → Bool
  | .Tfunction _ _ _ | .Tpointer (.Tfunction _ _ _) _ => true
  | _ => false

def calleeArgs : type → List type
  | .Tfunction args _ _ | .Tpointer (.Tfunction args _ _) _ => args
  | _ => []

def switchOk : type → Bool
  | .Tint _ _ _ | .Tlong _ _ => true
  | _ => false

mutual
  def stmtOk (ce : composite_env) (tyret : type) : statement → Bool
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
    | .Sassign b c =>
        lvOk ce b && exprOk ce c && castOk (typeof c) (typeof b) &&
          match lvBf ce b with
          | some bf => storeOk ce (typeof b) bf
          | none => false
    | .Sset _ b => exprOk ce b
    | .Scall _ b cl =>
        calleeOk (typeof b) && exprOk ce b && argsOk ce cl (calleeArgs (typeof b))
    | .Sbuiltin _ _ tys bl => argsOk ce bl tys
    | .Ssequence s1 s2 | .Sloop s1 s2 => stmtOk ce tyret s1 && stmtOk ce tyret s2
    | .Sifthenelse e s1 s2 => exprOk ce e && stmtOk ce tyret s1 && stmtOk ce tyret s2
    | .Sreturn (some e) => exprOk ce e && castOk (typeof e) tyret
    | .Sswitch a sl => exprOk ce a && switchOk (typeof a) && lblOk ce tyret sl
    | .Slabel _ s => stmtOk ce tyret s

  def lblOk (ce : composite_env) (tyret : type) : labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s sl => stmtOk ce tyret s && lblOk ce tyret sl
end

/-- A parameter can be stored into its stack slot, as SimplLocals does for
parameters whose address is taken. -/
def paramOk (ce : composite_env) (p : ident × type) : Bool :=
  storeOk ce p.2 .Full && castOk p.2 p.2

def functionOk (ce : composite_env) (f : function) : Bool :=
  stmtOk ce f.fn_return f.fn_body && f.fn_vars.all (fun v => complete_type ce v.2) &&
    f.fn_params.all (paramOk ce)

def fundefOk (ce : composite_env) : fundef → Bool
  | .Internal f => functionOk ce f
  | .External ef args res cc =>
      match Common.AST.signature_eq (Common.AST.ef_sig ef) (signature_of_type args res cc) with
      | .left _ => true
      | .right _ => false

def programOk (p : program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun f => fundefOk p.prog_comp_env f
    | .Gvar _ => true

/-! ## Soundness for Cshmgen -/

section Sound

variable {ce : composite_env}

theorem make_cast_ok {t1 t2 : type} (h : castOk t1 t2 = true) (e) :
    ∃ e', make_cast t1 t2 e = .OK e' := by
  unfold castOk at h; unfold make_cast
  split <;> simp_all

theorem transl_unop_ok {op t} (h : unopOk op t = true) (e) :
    ∃ e', transl_unop op e t = .OK e' := by
  cases op <;>
    simp only [unopOk, boolOk, transl_unop, make_notbool, make_notint, make_neg,
      make_absfloat] at h ⊢ <;>
    split <;> simp_all

theorem make_binarith_ok {t1 t2} (h : binarithOk t1 t2 = true) (a b c d e f e1 e2) :
    ∃ e', make_binarith a b c d e f e1 t1 e2 t2 = .OK e' := by
  simp only [binarithOk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, h1⟩, h2⟩ := h
  obtain ⟨x1, hx1⟩ := make_cast_ok h1 e1
  obtain ⟨x2, hx2⟩ := make_cast_ok h2 e2
  simp only [make_binarith, hx1, hx2]
  split <;> simp_all

theorem make_binarith_int_ok {t1 t2} (h : binarithIntOk t1 t2 = true) (a b c d e1 e2) :
    ∃ e', make_binarith_int a b c d e1 t1 e2 t2 = .OK e' := by
  simp only [binarithIntOk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, h1⟩, h2⟩ := h
  obtain ⟨x1, hx1⟩ := make_cast_ok h1 e1
  obtain ⟨x2, hx2⟩ := make_cast_ok h2 e2
  simp only [make_binarith_int, hx1, hx2]
  split <;> simp_all

theorem sizeof_ok {t} (h : complete_type ce t = true) : ∃ z, Cshmgen.sizeof ce t = .OK z := by
  simp [Cshmgen.sizeof, h]

theorem alignof_ok {t} (h : complete_type ce t = true) : ∃ z, Cshmgen.alignof ce t = .OK z := by
  simp [Cshmgen.alignof, h]

theorem transl_binop_ok {op t1 t2} (h : binopOk ce op t1 t2 = true) (e1 e2) :
    ∃ e', transl_binop ce op e1 t1 e2 t2 = .OK e' := by
  cases op <;> simp only [binopOk, transl_binop, make_mul, make_div, make_mod, make_and,
    make_or, make_xor] at h ⊢
  case Oadd =>
    unfold addOk at h; unfold make_add
    cases h1 : typeconv t1 <;> cases h2 : typeconv t2 <;> simp only [h1, h2] at h ⊢
    all_goals first
      | (simp only [make_add_ptr_int, make_add_ptr_long]
         obtain ⟨z, hz⟩ := sizeof_ok (ce := ce) h
         simp only [hz]; split <;> simp)
      | exact make_binarith_ok h _ _ _ _ _ _ _ _
  case Osub =>
    unfold subOk at h; unfold make_sub
    cases h1 : typeconv t1 <;> cases h2 : typeconv t2 <;> simp only [h1, h2] at h ⊢
    all_goals first
      | (obtain ⟨z, hz⟩ := sizeof_ok (ce := ce) h
         simp only [hz]; split <;> simp)
      | exact make_binarith_ok h _ _ _ _ _ _ _ _
  case Oshl =>
    unfold shiftOk at h; unfold make_shl
    cases h1 : typeconv t1 <;> cases h2 : typeconv t2 <;> simp only [h1, h2] at h ⊢ <;>
      simp_all
  case Oshr =>
    unfold shiftOk at h; unfold make_shr
    generalize typeconv t1 = u1 at h ⊢
    generalize typeconv t2 = u2 at h ⊢
    rcases u1 with _ | ⟨sz1, sg1, _⟩ | ⟨sg1, _⟩ | _ | _ | _ | _ | _ | _ <;>
    rcases u2 with _ | ⟨sz2, sg2, _⟩ | ⟨sg2, _⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only at h ⊢ <;> (try cases sz1) <;> (try cases sg1) <;> simp_all
  all_goals first
    | exact make_binarith_ok h _ _ _ _ _ _ _ _
    | exact make_binarith_int_ok h _ _ _ _ _ _
    | (unfold cmpOk at h; unfold make_cmp
       cases h1 : typeconv t1 <;> cases h2 : typeconv t2 <;> simp only [h1, h2] at h ⊢
       all_goals first
         | exact ⟨_, rfl⟩
         | exact make_binarith_ok h _ _ _ _ _ _ _ _)

theorem make_load_ok {ty bf} (h : loadOk ty bf = true) (a) :
    ∃ e', make_load a ty bf = .OK e' := by
  cases bf with
  | Full =>
      simp only [loadOk] at h; simp only [make_load]
      split <;> simp_all
  | Bits sz sg pos width =>
      simp only [loadOk, bitsOk, resOk_iff] at h
      simp only [make_load]
      unfold make_extract_bitfield at h ⊢
      split <;> simp_all

theorem make_store_ok {ty bf} (h : storeOk ce ty bf = true) (a r) :
    ∃ s, make_store ce a ty bf r = .OK s := by
  cases bf with
  | Full =>
      simp only [storeOk] at h; simp only [make_store]
      cases hm : access_mode ty <;> simp only [hm] at h ⊢ <;> try simp at h
      · simp
      · obtain ⟨z, hz⟩ := sizeof_ok (ce := ce) h
        simp [make_memcpy, hz]
  | Bits sz sg pos width =>
      simp only [storeOk, bitsOk, resOk_iff] at h
      simp only [make_store]
      unfold make_extract_bitfield at h; unfold make_store_bitfield
      split at h <;> split <;> simp_all
      all_goals (obtain ⟨_, h⟩ := h; cases h)

theorem make_field_access_ok {ty f bf} (h : fieldBf ce ty f = some bf) (a) :
    ∃ a', make_field_access ce ty f a = .OK (a', bf) := by
  unfold fieldBf at h; unfold make_field_access
  split at h
  · split at h
    · cases h
    · rename_i co hco
      simp only [hco]
      split at h
      · rename_i ofs bf' hfo
        cases h; simp [hfo]
      · cases h
  · split at h
    · cases h
    · rename_i co hco
      simp only [hco]
      split at h
      · rename_i ofs bf' hfo
        cases h; simp [hfo]
      · cases h
  · cases h

theorem transl_expr_ok :
    ∀ e, exprOk ce e = true → ∃ e', transl_expr ce e = .OK e'
  | .Econst_int _ _, _ | .Econst_float _ _, _ | .Econst_single _ _, _
  | .Econst_long _ _, _ | .Etempvar _ _, _ => by simp [transl_expr]
  | .Evar _ ty, h => by
      simp only [exprOk] at h; simp only [transl_expr]
      exact make_load_ok h _
  | .Ederef b ty, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h.1
      simp only [transl_expr, hx]
      exact make_load_ok h.2 _
  | .Eaddrof b _, h => by
      simp only [transl_expr]
      cases b with
      | Evar => simp [transl_lvalue]
      | Ederef c _ =>
          simp only [exprOk, Bool.and_eq_true] at h
          obtain ⟨x, hx⟩ := transl_expr_ok c h.2
          simp only [transl_lvalue, hx]; exact ⟨_, rfl⟩
      | Efield c f _ =>
          simp only [exprOk, Bool.and_eq_true, beq_iff_eq, lvBf] at h
          obtain ⟨x, hx⟩ := transl_expr_ok c h.2
          obtain ⟨a', ha'⟩ := make_field_access_ok (ce := ce) h.1 x
          simp only [transl_lvalue, hx, ha']; exact ⟨_, rfl⟩
      | _ => simp [exprOk, lvBf] at h
  | .Eunop op b _, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h.1
      simp only [transl_expr, hx]
      exact transl_unop_ok h.2 _
  | .Ebinop op b c _, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h.1.1
      obtain ⟨y, hy⟩ := transl_expr_ok c h.1.2
      simp only [transl_expr, hx, hy]
      exact transl_binop_ok h.2 _ _
  | .Ecast b ty, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h.1
      simp only [transl_expr, hx]
      exact make_cast_ok h.2 _
  | .Efield b f ty, h => by
      simp only [exprOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h.1
      have h2 := h.2
      split at h2
      · rename_i bf hbf
        obtain ⟨a', ha'⟩ := make_field_access_ok (ce := ce) hbf x
        simp only [transl_expr, hx, ha']
        exact make_load_ok h2 _
      · cases h2
  | .Esizeof ty' _, h => by
      simp only [exprOk] at h
      obtain ⟨z, hz⟩ := sizeof_ok (ce := ce) h
      simp [transl_expr, hz]
  | .Ealignof ty' _, h => by
      simp only [exprOk] at h
      obtain ⟨z, hz⟩ := alignof_ok (ce := ce) h
      simp [transl_expr, hz]

theorem transl_lvalue_ok {b bf} (h : lvOk ce b = true) (hbf : lvBf ce b = some bf) :
    ∃ a, transl_lvalue ce b = .OK (a, bf) := by
  simp only [lvOk, Bool.and_eq_true] at h
  cases b with
  | Evar => simp only [lvBf, Option.some.injEq] at hbf; subst hbf; simp [transl_lvalue]
  | Ederef c _ =>
      simp only [lvBf, Option.some.injEq] at hbf; subst hbf
      obtain ⟨x, hx⟩ := transl_expr_ok c h.2
      simp [transl_lvalue, hx]
  | Efield c f _ =>
      obtain ⟨x, hx⟩ := transl_expr_ok c h.2
      obtain ⟨a', ha'⟩ := make_field_access_ok (ce := ce) hbf x
      simp [transl_lvalue, hx, ha']
  | _ => simp at h

theorem transl_arglist_ok :
    ∀ al tl, argsOk ce al tl = true → ∃ l, transl_arglist ce al tl = .OK l
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => by simp [argsOk] at h
  | a :: as, t :: ts, h => by
      simp only [argsOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok a h.1.1
      obtain ⟨y, hy⟩ := make_cast_ok h.1.2 x
      obtain ⟨l, hl⟩ := transl_arglist_ok as ts h.2
      simp [transl_arglist, hx, hy, hl]
  | a :: as, [], h => by
      simp only [argsOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok a h.1.1
      obtain ⟨y, hy⟩ := make_cast_ok h.1.2 x
      obtain ⟨l, hl⟩ := transl_arglist_ok as [] h.2
      simp [transl_arglist, hx, hy, hl]

mutual
theorem transl_statement_ok {tyret} :
    ∀ s nbrk ncnt, stmtOk ce tyret s = true →
      ∃ s', transl_statement ce tyret nbrk ncnt s = .OK s'
  | .Sskip, _, _, _ | .Sbreak, _, _, _ | .Scontinue, _, _, _ | .Sgoto _, _, _, _
  | .Sreturn none, _, _, _ => by simp [transl_statement]
  | .Sassign b c, _, _, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hb, hc⟩, hcast⟩, hst⟩ := h
      split at hst
      · rename_i bf hbf
        obtain ⟨a, ha⟩ := transl_lvalue_ok hb hbf
        obtain ⟨x, hx⟩ := transl_expr_ok c hc
        obtain ⟨y, hy⟩ := make_cast_ok hcast x
        simp only [transl_statement, ha, hx, hy]
        exact make_store_ok hst _ _
      · cases hst
  | .Sset _ b, _, _, h => by
      simp only [stmtOk] at h
      obtain ⟨x, hx⟩ := transl_expr_ok b h
      simp [transl_statement, hx]
  | .Scall x b cl, _, _, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨hcal, hb⟩, hargs⟩ := h
      obtain ⟨y, hy⟩ := transl_expr_ok b hb
      simp only [transl_statement]
      unfold calleeOk at hcal; unfold calleeArgs at hargs
      split at hcal
      · rename_i heq
        simp only [heq] at hargs
        obtain ⟨l, hl⟩ := transl_arglist_ok _ _ hargs
        simp [heq, hy, hl]
      · rename_i heq
        simp only [heq] at hargs
        obtain ⟨l, hl⟩ := transl_arglist_ok _ _ hargs
        simp [heq, hy, hl]
      · cases hcal
  | .Sbuiltin _ _ tys bl, _, _, h => by
      simp only [stmtOk] at h
      obtain ⟨l, hl⟩ := transl_arglist_ok _ _ h
      simp [transl_statement, hl]
  | .Ssequence s1 s2, nbrk, ncnt, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_statement_ok s1 nbrk ncnt h.1
      obtain ⟨y, hy⟩ := transl_statement_ok s2 nbrk ncnt h.2
      simp [transl_statement, hx, hy]
  | .Sloop s1 s2, nbrk, ncnt, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_statement_ok s1 1 0 h.1
      obtain ⟨y, hy⟩ := transl_statement_ok s2 0 (Nat.succ ncnt) h.2
      simp [transl_statement, hx, hy]
  | .Sifthenelse e s1 s2, nbrk, ncnt, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨z, hz⟩ := transl_expr_ok e h.1.1
      obtain ⟨x, hx⟩ := transl_statement_ok s1 nbrk ncnt h.1.2
      obtain ⟨y, hy⟩ := transl_statement_ok s2 nbrk ncnt h.2
      simp [transl_statement, hx, hy, hz]
  | .Sreturn (some e), _, _, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_expr_ok e h.1
      obtain ⟨y, hy⟩ := make_cast_ok h.2 x
      simp [transl_statement, hx, hy]
  | .Sswitch a sl, nbrk, ncnt, h => by
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hsw⟩, hsl⟩ := h
      obtain ⟨x, hx⟩ := transl_expr_ok a ha
      obtain ⟨y, hy⟩ := transl_lbl_stmt_ok sl 0 (Nat.succ ncnt) hsl
      simp only [transl_statement, hx, hy]
      unfold switchOk at hsw
      split at hsw <;> rename_i heq <;> simp [heq] at hsw ⊢
  | .Slabel _ s, nbrk, ncnt, h => by
      simp only [stmtOk] at h
      obtain ⟨x, hx⟩ := transl_statement_ok s nbrk ncnt h
      simp [transl_statement, hx]

theorem transl_lbl_stmt_ok {tyret} :
    ∀ sl nbrk ncnt, lblOk ce tyret sl = true →
      ∃ sl', transl_lbl_stmt ce tyret nbrk ncnt sl = .OK sl'
  | .LSnil, _, _, _ => by simp [transl_lbl_stmt]
  | .LScons _ s sl, nbrk, ncnt, h => by
      simp only [lblOk, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := transl_statement_ok s nbrk ncnt h.1
      obtain ⟨y, hy⟩ := transl_lbl_stmt_ok sl nbrk ncnt h.2
      simp [transl_lbl_stmt, hx, hy]
end

theorem mmap_transl_var_ok :
    ∀ vars : List (ident × type), vars.all (fun v => complete_type ce v.2) = true →
      ∃ l, Common.Errors.mmap (transl_var ce) vars = .OK l
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨z, hz⟩ := sizeof_ok (ce := ce) h.1
      obtain ⟨l, hl⟩ := mmap_transl_var_ok vs h.2
      simp [Common.Errors.mmap, transl_var, hz, hl]

theorem transl_function_ok {f : function} (h : functionOk ce f = true) :
    ∃ f', transl_function ce f = .OK f' := by
  simp only [functionOk, Bool.and_eq_true] at h
  obtain ⟨b, hb⟩ := transl_statement_ok f.fn_body 1 0 h.1.1
  obtain ⟨l, hl⟩ := mmap_transl_var_ok f.fn_vars h.1.2
  simp [transl_function, hb, hl]

theorem transl_fundef_ok {f : fundef} (h : fundefOk ce f = true) (id) :
    ∃ f', transl_fundef ce id f = .OK f' := by
  cases f with
  | Internal g =>
      obtain ⟨g', hg⟩ := transl_function_ok h
      simp only [transl_fundef, hg]; exact ⟨_, rfl⟩
  | External ef args res cc =>
      simp only [fundefOk] at h
      simp only [transl_fundef]
      split at h
      · rename_i heq; simp only [heq]; exact ⟨_, rfl⟩
      · cases h

end Sound

theorem transf_globdefs_ok {A B V W : Type} (tf : ident → A → res B) (tv : ident → V → res W)
    (hv : ∀ i v, ∃ w, tv i v = .OK w) :
    ∀ defs : List (ident × Common.AST.globdef A V),
      (∀ i f, (i, .Gfun f) ∈ defs → ∃ g, tf i f = .OK g) →
      ∃ defs', Common.AST.transf_globdefs tf tv defs = .OK defs'
  | [], _ => ⟨[], rfl⟩
  | (i, .Gfun f) :: rest, h => by
      obtain ⟨g, hg⟩ := h i f List.mem_cons_self
      obtain ⟨t, ht⟩ := transf_globdefs_ok tf tv hv rest
        (fun i f hm => h i f (List.mem_cons_of_mem _ hm))
      simp [Common.AST.transf_globdefs, hg, ht]
  | (i, .Gvar v) :: rest, h => by
      obtain ⟨w, hw⟩ := hv i v.gvar_info
      obtain ⟨t, ht⟩ := transf_globdefs_ok tf tv hv rest
        (fun i f hm => h i f (List.mem_cons_of_mem _ hm))
      simp [Common.AST.transf_globdefs, Common.AST.transf_globvar, hw, ht]

/-- Cshmgen succeeds on every Clight program the checker accepts. -/
theorem transl_program_ok {p : program} (h : programOk p = true) :
    ∃ q, Cshmgen.transl_program p = .OK q := by
  unfold Cshmgen.transl_program Common.AST.transform_partial_program2
  obtain ⟨defs, hdefs⟩ := transf_globdefs_ok (transl_fundef p.prog_comp_env) transl_globvar
    (fun _ _ => ⟨(), rfl⟩) (program_of_program p).prog_defs (by
      intro i f hm
      simp only [programOk, List.all_eq_true] at h
      have := h _ hm
      exact transl_fundef_ok this i)
  simp only [hdefs]; exact ⟨_, rfl⟩

end CompCert4Lean.Cfrontend.ClightOk
