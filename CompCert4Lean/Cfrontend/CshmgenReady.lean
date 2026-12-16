import CompCert4Lean.Cfrontend.Cshmgen
import CompCert4Lean.Cfrontend.CminorgenReady
import CompCert4Lean.Cfrontend.SimplLocalsTy

/-!
# Cshmgen produces `CsFunReady` Csharpminor

`ClFunReady` is the Clight counterpart of `CminorgenReady.CsFunReady`:
temporaries (`Etempvar`, `Sset` and call results) are parameters or declared
temporaries, `break` only occurs inside a loop or switch and `continue` only
inside a loop, `return e` only occurs in functions with a result, and labels
are distinct and defined.

Cshmgen turns temporaries into Csharpminor variables and builds every other
expression from its operands, constants and operators (the builder lemmas
follow `CshmgenSupportedOps`). It translates `break` and `continue` into
exits to the blocks it wraps around loops and switches.
`transl_program_ready` proves that every Csharpminor function is
`CsFunReady` when every Clight function is `ClFunReady`.
-/

namespace CompCert4Lean.Cfrontend.CshmgenReady

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Cshmgen
open CompCert4Lean.Cfrontend.CminorgenReady (CsReady LReady csLabels lsLabels csGotos lsGotos
  CsFunReady)

abbrev CExpr := CompCert4Lean.Cfrontend.Csharpminor.expr
abbrev CStmt := CompCert4Lean.Cfrontend.Csharpminor.stmt

/-- Every variable of a Csharpminor expression passes `V`. -/
def csV (V : ident → Bool) : CExpr → Bool
  | .Evar id => V id
  | .Eload _ a | .Eunop _ a => csV V a
  | .Ebinop _ a b => csV V a && csV V b
  | _ => true

theorem csV_sound {V : ident → Bool} : ∀ {e : CExpr}, csV V e = true → CminorgenReady.CsV V e
  | .Evar _, h => h
  | .Eaddrof _, _ | .Econst _, _ => trivial
  | .Eload _ a, h | .Eunop _ a, h => csV_sound (e := a) h
  | .Ebinop _ a b, h => by
      simp only [csV, Bool.and_eq_true] at h
      exact ⟨csV_sound h.1, csV_sound h.2⟩

section Builders

variable (V : ident → Bool)

local notation "CV" => csV V

attribute [local simp] csV

/-- Every expression a translation result can be passes `CV`. -/
def ROK (r : res CExpr) : Prop := ∀ e, r = .OK e → CV e = true

variable {V}


/-! ## Pure builders -/

@[local simp] theorem ok_intconst (n) : CV (make_intconst n) = true := rfl
@[local simp] theorem ok_longconst (n) : CV (make_longconst n) = true := rfl
@[local simp] theorem ok_floatconst (n) : CV (make_floatconst n) = true := rfl
@[local simp] theorem ok_singleconst (n) : CV (make_singleconst n) = true := rfl
@[local simp] theorem ok_ptrofsconst (n) : CV (make_ptrofsconst n) = true := by
  unfold make_ptrofsconst; split <;> rfl
@[local simp] theorem ok_singleoffloat (e) : CV (make_singleoffloat e) = CV e := rfl
@[local simp] theorem ok_floatofsingle (e) : CV (make_floatofsingle e) = CV e := rfl
@[local simp] theorem ok_floatofint (e sg) : CV (make_floatofint e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_singleofint (e sg) : CV (make_singleofint e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_intoffloat (e sg) : CV (make_intoffloat e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_intofsingle (e sg) : CV (make_intofsingle e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_longofint (e sg) : CV (make_longofint e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_floatoflong (e sg) : CV (make_floatoflong e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_singleoflong (e sg) : CV (make_singleoflong e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_longoffloat (e sg) : CV (make_longoffloat e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_longofsingle (e sg) : CV (make_longofsingle e sg) = CV e := by
  cases sg <;> rfl
@[local simp] theorem ok_cmpu_ne_zero (e) : CV (make_cmpu_ne_zero e) = CV e := by
  unfold make_cmpu_ne_zero; split <;> simp
@[local simp] theorem ok_cast_int (e sz si) : CV (make_cast_int e sz si) = CV e := by
  unfold make_cast_int; split <;> simp
@[local simp] theorem ok_boolean (e ty) : CV (make_boolean e ty) = CV e := by
  unfold make_boolean; split <;> simp
@[local simp] theorem ok_cmp_ptr (c e1 e2) :
    CV (make_cmp_ptr c e1 e2) = (CV e1 && CV e2) := rfl
@[local simp] theorem ok_normalization (t a) : CV (make_normalization t a) = CV a := by
  unfold make_normalization; split <;> simp

set_option hygiene false in
/-- Close a builder goal: split every match of the hypothesis `h`, then
compute `CV` of the result. -/
macro "rok" : tactic => `(tactic| (
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp_all)
    | skip))

theorem cast_ok (t1 t2 e) (he : CV e = true) : ROK V (make_cast t1 t2 e) := by
  intro r h; unfold make_cast at h; rok

theorem notbool_ok (e ty) (he : CV e = true) : ROK V (make_notbool e ty) := by
  intro r h; unfold make_notbool at h; rok

theorem neg_ok (e ty) (he : CV e = true) : ROK V (make_neg e ty) := by
  intro r h; unfold make_neg at h; rok

theorem absfloat_ok (e ty) (he : CV e = true) : ROK V (make_absfloat e ty) := by
  intro r h; unfold make_absfloat at h; rok

theorem notint_ok (e ty) (he : CV e = true) : ROK V (make_notint e ty) := by
  intro r h; unfold make_notint at h; rok

theorem binarith_ok (a b c d f g e1 ty1 e2 ty2) (h1 : CV e1 = true)
    (h2 : CV e2 = true) : ROK V (make_binarith a b c d f g e1 ty1 e2 ty2) := by
  intro r h; unfold make_binarith at h; dsimp only at h
  have c1 := cast_ok ty1 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e1 h1
  have c2 := cast_ok ty2 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e2 h2
  split at h
  · cases h
  rename_i e1' he1
  split at h
  · cases h
  rename_i e2' he2
  have k1 := c1 e1' he1
  have k2 := c2 e2' he2
  rok

theorem binarith_int_ok (a b c d e1 ty1 e2 ty2) (h1 : CV e1 = true)
    (h2 : CV e2 = true) : ROK V (make_binarith_int a b c d e1 ty1 e2 ty2) := by
  intro r h; unfold make_binarith_int at h; dsimp only at h
  have c1 := cast_ok ty1 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e1 h1
  have c2 := cast_ok ty2 (CompCert4Lean.Cfrontend.Cop.binarith_type
    (CompCert4Lean.Cfrontend.Cop.classify_binarith ty1 ty2)) e2 h2
  split at h
  · cases h
  rename_i e1' he1
  split at h
  · cases h
  rename_i e2' he2
  have k1 := c1 e1' he1
  have k2 := c2 e2' he2
  rok

theorem add_ptr_int_ok (ce ty si e1 e2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_add_ptr_int ce ty si e1 e2) := by
  intro r h; unfold make_add_ptr_int at h; rok

theorem add_ptr_long_ok (ce ty e1 e2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_add_ptr_long ce ty e1 e2) := by
  intro r h; unfold make_add_ptr_long at h; rok

theorem add_ok (ce e1 ty1 e2 ty2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_add ce e1 ty1 e2 ty2) := by
  intro r h; unfold make_add at h
  split at h
  · exact add_ptr_int_ok _ _ _ _ _ h1 h2 r h
  · exact add_ptr_long_ok _ _ _ _ h1 h2 r h
  · exact add_ptr_int_ok _ _ _ _ _ h2 h1 r h
  · exact add_ptr_long_ok _ _ _ _ h2 h1 r h
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h

theorem sub_ok (ce e1 ty1 e2 ty2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_sub ce e1 ty1 e2 ty2) := by
  intro r h; unfold make_sub at h
  split at h
  rotate_left 3
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
  all_goals rok

theorem shl_ok (e1 ty1 e2 ty2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_shl e1 ty1 e2 ty2) := by
  intro r h; unfold make_shl at h; rok

theorem shr_ok (e1 ty1 e2 ty2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_shr e1 ty1 e2 ty2) := by
  intro r h; unfold make_shr at h; rok

theorem cmp_ok (c e1 ty1 e2 ty2) (h1 : CV e1 = true) (h2 : CV e2 = true) :
    ROK V (make_cmp c e1 ty1 e2 ty2) := by
  intro r h; unfold make_cmp at h
  split at h
  rotate_left 5
  · exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
  all_goals rok

theorem unop_ok (op a ta) (h1 : CV a = true) : ROK V (transl_unop op a ta) := by
  intro r h; unfold transl_unop at h
  split at h
  · exact notbool_ok _ _ h1 r h
  · exact notint_ok _ _ h1 r h
  · exact neg_ok _ _ h1 r h
  · exact absfloat_ok _ _ h1 r h

theorem binop_ok (ce op a ta b tb) (h1 : CV a = true) (h2 : CV b = true) :
    ROK V (transl_binop ce op a ta b tb) := by
  intro r h; unfold transl_binop at h
  split at h
  · exact add_ok _ _ _ _ _ h1 h2 r h
  · exact sub_ok _ _ _ _ _ h1 h2 r h
  all_goals first
    | exact binarith_ok _ _ _ _ _ _ _ _ _ _ h1 h2 r h
    | exact binarith_int_ok _ _ _ _ _ _ _ _ h1 h2 r h
    | exact shl_ok _ _ _ _ h1 h2 r h
    | exact shr_ok _ _ _ _ h1 h2 r h
    | exact cmp_ok _ _ _ _ _ h1 h2 r h

theorem extract_bitfield_ok (sz sg pos width addr) (h1 : CV addr = true) :
    ROK V (make_extract_bitfield sz sg pos width addr) := by
  intro r h; unfold make_extract_bitfield at h
  split at h
  · cases h
    simp [h1]
  · cases h

theorem load_ok (addr ty bf) (h1 : CV addr = true) : ROK V (make_load addr ty bf) := by
  intro r h; unfold make_load at h
  split at h
  · split at h
    · rename_i chunk hc; cases h; simp [h1]
    · cases h; exact h1
    · cases h; exact h1
    · cases h
  · exact extract_bitfield_ok _ _ _ _ _ h1 r h

theorem field_access_ok (ce ty f a) (h1 : CV a = true) :
    ∀ p, make_field_access ce ty f a = .OK p → CV p.1 = true := by
  intro p h; unfold make_field_access at h; dsimp only at h
  split at h
  · cases h
  · cases h
    split <;> simp [h1]

/-- A statement with variables passing `V` and no exits, returns or labels. -/
def Flat (V : ident → Bool) (s : CStmt) : Prop :=
  ∀ R d, CsReady V R d s ∧ csLabels s = [] ∧ csGotos s = []

def SOK (V : ident → Bool) (r : res CStmt) : Prop := ∀ s, r = .OK s → Flat V s

theorem store_bitfield_ok (sz sg pos width addr v) (h1 : CV addr = true)
    (h2 : CV v = true) : SOK V (make_store_bitfield sz sg pos width addr v) := by
  intro r h; unfold make_store_bitfield at h
  split at h
  · cases h
    exact fun _ _ => ⟨⟨csV_sound h1, csV_sound (by simp [h1, h2])⟩, rfl, rfl⟩
  · cases h

theorem memcpy_ok (ce d s ty) (h1 : CV d = true) (h2 : CV s = true) :
    SOK V (make_memcpy ce d s ty) := by
  intro r h; unfold make_memcpy at h
  split at h
  · cases h
  · cases h
    refine fun _ _ => ⟨?_, rfl, rfl⟩
    simp only [CsReady]
    refine ⟨fun _ hn => (nomatch hn), fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact csV_sound h1
    · exact csV_sound h2

theorem store_ok (ce addr ty bf rhs) (h1 : CV addr = true) (h2 : CV rhs = true) :
    SOK V (make_store ce addr ty bf rhs) := by
  intro r h; unfold make_store at h
  split at h
  · split at h
    · cases h; exact fun _ _ => ⟨⟨csV_sound h1, csV_sound h2⟩, rfl, rfl⟩
    · exact memcpy_ok _ _ _ _ h1 h2 r h
    · cases h
  · exact store_bitfield_ok _ _ _ _ _ _ h1 h2 r h

theorem funcall_ok (x tres sg fn args) (hx : ∀ id, x = some id → V id = true)
    (h1 : CV fn = true) (h2 : args.all CV = true) : Flat V (make_funcall x tres sg fn args) := by
  have hargs : ∀ a ∈ args, CminorgenReady.CsV V a := fun a ha =>
    csV_sound (List.all_eq_true.mp h2 a ha)
  unfold make_funcall
  split
  · rename_i id _
    refine fun _ _ => ⟨⟨⟨hx, csV_sound h1, hargs⟩, hx id rfl, ?_⟩, rfl, rfl⟩
    apply csV_sound
    unfold make_normalization; split <;> simp [hx id rfl]
  · exact fun _ _ => ⟨⟨hx, csV_sound h1, hargs⟩, rfl, rfl⟩

/-! ## Expressions -/

abbrev LExpr := CompCert4Lean.Cfrontend.Clight.expr

/-- Every temporary of a Clight expression passes `V`. -/
abbrev TV (V : ident → Bool) (a : LExpr) : Prop := SimplLocalsTy.exprVars (fun _ _ => true) V a = true

mutual
theorem transl_expr_ok (ce) : ∀ (a : LExpr) e, transl_expr ce a = .OK e → TV V a → CV e = true
  | .Econst_int .., e, h, _ | .Econst_float .., e, h, _ | .Econst_single .., e, h, _
  | .Econst_long .., e, h, _ => by
      simp only [transl_expr] at h; cases h; rfl
  | .Etempvar x _, e, h, hv => by
      simp only [transl_expr] at h; cases h; simpa [TV, SimplLocalsTy.exprVars] using hv
  | .Evar id ty, e, h, _ => by
      simp only [transl_expr] at h; exact load_ok _ _ _ rfl e h
  | .Ederef b ty, e, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact load_ok _ _ _ (transl_expr_ok ce b tb htb hv) e h
  | .Eaddrof b ty, e, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb; cases h
        exact transl_lvalue_ok ce b _ htb hv
      · cases h
  | .Eunop op b ty, e, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact unop_ok _ _ _ (transl_expr_ok ce b tb htb hv) e h
  | .Ebinop op b c ty, e, h, hv => by
      simp only [TV, SimplLocalsTy.exprVars, Bool.and_eq_true] at hv
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        split at h
        · cases h
        · rename_i tc htc
          exact binop_ok _ _ _ _ _ _ (transl_expr_ok ce b tb htb hv.1)
            (transl_expr_ok ce c tc htc hv.2) e h
  | .Ecast b ty, e, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        exact cast_ok _ _ _ (transl_expr_ok ce b tb htb hv) e h
  | .Efield b i ty, e, h, hv => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        split at h
        · cases h
        · rename_i addr bf hf
          exact load_ok _ _ _ (field_access_ok _ _ _ _ (transl_expr_ok ce b tb htb hv) _ hf) e h
  | .Esizeof .., e, h, _ | .Ealignof .., e, h, _ => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · cases h; simp

theorem transl_lvalue_ok (ce) : ∀ (a : LExpr) p, transl_lvalue ce a = .OK p → TV V a →
    CV p.1 = true
  | .Evar id ty, p, h, _ => by simp only [transl_lvalue] at h; cases h; rfl
  | .Ederef b ty, p, h, hv => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · rename_i tb htb; cases h
        exact transl_expr_ok ce b tb htb hv
  | .Efield b i ty, p, h, hv => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · rename_i tb htb
        exact field_access_ok _ _ _ _ (transl_expr_ok ce b tb htb hv) p h
  | .Econst_int .., p, h, _ | .Econst_float .., p, h, _ | .Econst_single .., p, h, _
  | .Econst_long .., p, h, _ | .Etempvar .., p, h, _ | .Eaddrof .., p, h, _ | .Eunop .., p, h, _
  | .Ebinop .., p, h, _ | .Ecast .., p, h, _ | .Esizeof .., p, h, _ | .Ealignof .., p, h, _ => by
      simp only [transl_lvalue] at h; cases h
end

theorem transl_arglist_ok (ce) : ∀ (al : List LExpr) tys tl, transl_arglist ce al tys = .OK tl →
    (∀ a ∈ al, TV V a) → tl.all CV = true
  | [], [], tl, h, _ => by simp only [transl_arglist] at h; cases h; rfl
  | [], _ :: _, tl, h, _ => by simp only [transl_arglist] at h; cases h
  | a :: al, ty :: tys, tl, h, hv => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      rename_i ta hta
      split at h
      · cases h
      rename_i ta' hta'
      split at h
      · cases h
      rename_i tl' htl'
      cases h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨cast_ok _ _ _ (transl_expr_ok ce a ta hta (hv a (by simp))) ta' hta',
        transl_arglist_ok ce al tys tl' htl' (fun b hb => hv b (by simp [hb]))⟩
  | a :: al, [], tl, h, hv => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      rename_i ta hta
      split at h
      · cases h
      rename_i ta' hta'
      split at h
      · cases h
      rename_i tl' htl'
      cases h
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨cast_ok _ _ _ (transl_expr_ok ce a ta hta (hv a (by simp))) ta' hta',
        transl_arglist_ok ce al [] tl' htl' (fun b hb => hv b (by simp [hb]))⟩


/-! ## The Clight predicate -/

abbrev LStmt := CompCert4Lean.Cfrontend.Clight.statement
abbrev LLbl := CompCert4Lean.Cfrontend.Clight.labeled_statements

mutual
  /-- Temporaries pass `V`, `break` only occurs when `b` and `continue` only
  when `c`, and `return e` only occurs when `R`. -/
  def ClReady (V : ident → Bool) (R : Prop) : Bool → Bool → LStmt → Prop
    | _, _, .Sskip | _, _, .Sreturn none | _, _, .Sgoto _ => True
    | _, _, .Sassign a e => TV V a ∧ TV V e
    | _, _, .Sset x a => V x = true ∧ TV V a
    | _, _, .Scall x a al => (∀ id, x = some id → V id = true) ∧ TV V a ∧ ∀ e ∈ al, TV V e
    | _, _, .Sbuiltin x _ _ al => (∀ id, x = some id → V id = true) ∧ ∀ e ∈ al, TV V e
    | b, c, .Ssequence s1 s2 => ClReady V R b c s1 ∧ ClReady V R b c s2
    | b, c, .Sifthenelse e s1 s2 => TV V e ∧ ClReady V R b c s1 ∧ ClReady V R b c s2
    | _, c, .Sloop s1 s2 => ClReady V R true true s1 ∧ ClReady V R true c s2
    | b, _, .Sbreak => b = true
    | _, c, .Scontinue => c = true
    | _, _, .Sreturn (some e) => R ∧ TV V e
    | _, c, .Sswitch a sl => TV V a ∧ ClLReady V R c sl
    | b, c, .Slabel _ s => ClReady V R b c s

  def ClLReady (V : ident → Bool) (R : Prop) : Bool → LLbl → Prop
    | _, .LSnil => True
    | c, .LScons _ s sl => ClReady V R true c s ∧ ClLReady V R c sl
end

mutual
  def clLabels : LStmt → List ident
    | .Ssequence s1 s2 | .Sifthenelse _ s1 s2 | .Sloop s1 s2 => clLabels s1 ++ clLabels s2
    | .Slabel l s => l :: clLabels s
    | .Sswitch _ sl => clLLabels sl
    | _ => []

  def clLLabels : LLbl → List ident
    | .LSnil => []
    | .LScons _ s sl => clLabels s ++ clLLabels sl
end

mutual
  def clGotos : LStmt → List ident
    | .Ssequence s1 s2 | .Sifthenelse _ s1 s2 | .Sloop s1 s2 => clGotos s1 ++ clGotos s2
    | .Slabel _ s => clGotos s
    | .Sgoto l => [l]
    | .Sswitch _ sl => clLGotos sl
    | _ => []

  def clLGotos : LLbl → List ident
    | .LSnil => []
    | .LScons _ s sl => clGotos s ++ clLGotos sl
end

/-- What Cminorgen and RTLgen need of a Clight function, before Cshmgen. -/
def ClFunReady (f : CompCert4Lean.Cfrontend.Clight.function) : Prop :=
  ClReady (fun x => decide (x ∈ f.fn_params.map Prod.fst ++ f.fn_temps.map Prod.fst))
      (CompCert4Lean.Cfrontend.Ctypes.rettype_of_type f.fn_return ≠ Xvoid) false false
      f.fn_body ∧
    (clLabels f.fn_body).Nodup ∧ ∀ g ∈ clGotos f.fn_body, g ∈ clLabels f.fn_body

/-! ## Statements -/

set_option hygiene false in
/-- Peel one `match … with | .Error => … | .OK x => …` off `h`. -/
local macro "peel " x:ident hx:ident : tactic => `(tactic| (
  split at h
  · cases h
  rename_i $x:ident $hx:ident))

variable {R : Prop}

theorem args_ready {ce al tys tl} (h : transl_arglist ce al tys = .OK tl) (hv : ∀ a ∈ al, TV V a) :
    ∀ a ∈ tl, CminorgenReady.CsV V a := fun a ha =>
  csV_sound (List.all_eq_true.mp (transl_arglist_ok ce al tys tl h hv) a ha)

mutual
theorem transl_statement_ready (ce tyret) : ∀ {nbrk ncnt : Nat} {b c : Bool} {d : Nat}
    {s : LStmt} {ts}, transl_statement ce tyret nbrk ncnt s = .OK ts → ClReady V R b c s →
    (b = true → nbrk < d) → (c = true → ncnt < d) →
    CsReady V R d ts ∧ csLabels ts = clLabels s ∧ csGotos ts = clGotos s
  | _, _, _, _, _, .Sskip, ts, h, _, _, _ | _, _, _, _, _, .Sgoto _, ts, h, _, _, _
  | _, _, _, _, _, .Sreturn none, ts, h, _, _, _ => by
      simp only [transl_statement] at h; cases h; exact ⟨trivial, rfl, rfl⟩
  | _, _, _, _, _, .Sbreak, ts, h, hr, hb, _ => by
      simp only [transl_statement] at h; cases h; exact ⟨hb hr, rfl, rfl⟩
  | _, _, _, _, _, .Scontinue, ts, h, hr, _, hc => by
      simp only [transl_statement] at h; cases h; exact ⟨hc hr, rfl, rfl⟩
  | _, _, _, _, d, .Sassign a e, ts, h, hr, _, _ => by
      simp only [transl_statement] at h
      peel tb htb
      peel tc htc
      peel tc' htc'
      exact store_ok _ _ _ _ _ (transl_lvalue_ok ce a _ htb hr.1)
        (cast_ok _ _ _ (transl_expr_ok ce e tc htc hr.2) tc' htc') ts h R d
  | _, _, _, _, _, .Sset x a, ts, h, hr, _, _ => by
      simp only [transl_statement] at h
      peel tb htb
      cases h; exact ⟨⟨hr.1, csV_sound (transl_expr_ok ce a tb htb hr.2)⟩, rfl, rfl⟩
  | _, _, _, _, d, .Scall x a al, ts, h, hr, _, _ => by
      simp only [transl_statement] at h
      split at h
      all_goals first
        | (cases h; done)
        | skip
      all_goals
        peel tb htb
        peel tcl htcl
        cases h
        exact funcall_ok _ _ _ _ _ hr.1 (transl_expr_ok ce a tb htb hr.2.1)
          (transl_arglist_ok ce _ _ tcl htcl hr.2.2) R d
  | _, _, _, _, _, .Sbuiltin x ef tyargs al, ts, h, hr, _, _ => by
      simp only [transl_statement] at h
      peel tbl htbl
      cases h; exact ⟨⟨hr.1, args_ready htbl hr.2⟩, rfl, rfl⟩
  | _, _, _, _, _, .Ssequence s1 s2, ts, h, hr, hb, hc => by
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := transl_statement_ready ce tyret h1 hr.1 hb hc
      obtain ⟨a2, b2, c2⟩ := transl_statement_ready ce tyret h2 hr.2 hb hc
      exact ⟨⟨a1, a2⟩, by simp [csLabels, clLabels, b1, b2], by simp [csGotos, clGotos, c1, c2]⟩
  | _, _, _, _, _, .Sifthenelse e s1 s2, ts, h, hr, hb, hc => by
      simp only [transl_statement] at h
      peel te hte
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := transl_statement_ready ce tyret h1 hr.2.1 hb hc
      obtain ⟨a2, b2, c2⟩ := transl_statement_ready ce tyret h2 hr.2.2 hb hc
      exact ⟨⟨csV_sound (by simp [transl_expr_ok ce e te hte hr.1]), a1, a2⟩,
        by simp [csLabels, clLabels, b1, b2], by simp [csGotos, clGotos, c1, c2]⟩
  | _, ncnt, _, _, d, .Sloop s1 s2, ts, h, hr, _, hc => by
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      obtain ⟨a1, b1, c1⟩ := transl_statement_ready (d := d + 2) ce tyret h1 hr.1
        (fun _ => by omega) (fun _ => by omega)
      obtain ⟨a2, b2, c2⟩ := transl_statement_ready (d := d + 1) ce tyret h2 hr.2
        (fun _ => by omega) (fun h => by have := hc h; omega)
      exact ⟨⟨a1, a2⟩, by simp [csLabels, clLabels, b1, b2], by simp [csGotos, clGotos, c1, c2]⟩
  | _, _, _, _, _, .Sreturn (some e), ts, h, hr, _, _ => by
      simp only [transl_statement] at h
      peel te hte
      peel te' hte'
      cases h
      exact ⟨⟨hr.1, csV_sound (cast_ok _ _ _ (transl_expr_ok ce e te hte hr.2) te' hte')⟩, rfl, rfl⟩
  | _, ncnt, _, _, d, .Sswitch a sl, ts, h, hr, _, hc => by
      simp only [transl_statement] at h
      peel ta hta
      peel tsl htsl
      have k1 := csV_sound (transl_expr_ok ce a ta hta hr.1)
      obtain ⟨k2, l2, g2⟩ := transl_lbl_stmt_ready (d := d + 1) ce tyret htsl hr.2
        (by omega) (fun h => by have := hc h; omega)
      split at h
      · cases h; exact ⟨⟨k1, k2⟩, by simp [csLabels, clLabels, l2], by simp [csGotos, clGotos, g2]⟩
      · cases h; exact ⟨⟨k1, k2⟩, by simp [csLabels, clLabels, l2], by simp [csGotos, clGotos, g2]⟩
      · cases h
  | _, _, _, _, _, .Slabel l s, ts, h, hr, hb, hc => by
      simp only [transl_statement] at h
      peel t ht
      cases h
      obtain ⟨a1, b1, c1⟩ := transl_statement_ready ce tyret ht hr hb hc
      exact ⟨a1, by simp [csLabels, clLabels, b1], by simp [csGotos, clGotos, c1]⟩

theorem transl_lbl_stmt_ready (ce tyret) : ∀ {nbrk ncnt : Nat} {c : Bool} {d : Nat}
    {sl : LLbl} {tsl}, transl_lbl_stmt ce tyret nbrk ncnt sl = .OK tsl → ClLReady V R c sl →
    nbrk < d → (c = true → ncnt < d) →
    LReady V R d tsl ∧ lsLabels tsl = clLLabels sl ∧ lsGotos tsl = clLGotos sl
  | _, _, _, _, .LSnil, tsl, h, _, _, _ => by
      simp only [transl_lbl_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
  | _, _, _, _, .LScons n s sl, tsl, h, hr, hb, hc => by
      simp only [transl_lbl_stmt] at h
      peel t ht
      peel t2 ht2
      cases h
      obtain ⟨a1, b1, c1⟩ := transl_statement_ready ce tyret ht hr.1 (fun _ => hb) hc
      obtain ⟨a2, b2, c2⟩ := transl_lbl_stmt_ready ce tyret ht2 hr.2 hb hc
      exact ⟨⟨a1, a2⟩, by simp [lsLabels, clLLabels, b1, b2], by simp [lsGotos, clLGotos, c1, c2]⟩
end

end Builders

/-! ## Functions and programs -/

theorem transl_function_ready {ce f tf} (hr : ClFunReady f) (h : transl_function ce f = .OK tf) :
    CsFunReady tf := by
  unfold transl_function at h
  split at h
  · cases h
  rename_i tb htb
  split at h
  · cases h
  cases h
  obtain ⟨hs, hnd, hgo⟩ := hr
  obtain ⟨a, l, g⟩ := transl_statement_ready (d := 0) ce _ htb hs (by simp) (by simp)
  exact ⟨a, by simpa [l] using hnd, by simpa [l, g] using hgo⟩

/-- Every internal Csharpminor function is `CsFunReady` when every internal
Clight function is `ClFunReady`. -/
theorem transl_program_ready {p tp} (h : transl_program p = .OK tp)
    (hr : ∀ i f, (i, Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.Internal f)) ∈ p.prog_defs →
      ClFunReady f) :
    ∀ i f, (i, Gfun (Internal f)) ∈ tp.prog_defs → CsFunReady f := by
  intro i f hm
  unfold transl_program transform_partial_program2 at h
  split at h
  · cases h
  rename_i defs hd
  cases h
  obtain ⟨fd, hin, hfd⟩ :=
    CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  unfold transl_fundef at hfd
  split at hfd
  · split at hfd
    · cases hfd
    · cases hfd; exact transl_function_ready (hr i _ hin) ‹_›
  · split at hfd
    · cases hfd
    · cases hfd

end CompCert4Lean.Cfrontend.CshmgenReady
