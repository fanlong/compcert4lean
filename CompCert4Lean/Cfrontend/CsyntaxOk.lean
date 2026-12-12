import CompCert4Lean.Cfrontend.ClightOk
import CompCert4Lean.Cfrontend.SimplExpr
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# A CompCert C checker carried by SimplExpr to the Clight checker

`CsyntaxOk.programOk` is an executable well-typedness check on CompCert C
programs. It follows the shape of upstream `Ctyping.v`: lvalues
(`Evar`, `Ederef`, `Efield`) appear only under `Evalof`, `Eaddrof`,
assignments and increments, the base of `Efield` and `Ederef` is an rvalue,
and `Evalof l` has the type of `l`. Each construct asks for the type classifications that the Clight code
SimplExpr emits for it needs: the casts into the temporaries of `&&`, `||`
and `?:`, the operators of compound assignment and `++`/`--`, the stores of
assignments, the argument conversions of calls and builtins, and so on.

`transl_program_ok` proves that when SimplExpr succeeds on a program that
passes the checker, its output passes `ClightOk.programOk`. With
`SimplLocalsOk.transf_program_ok` and `ClightOk.transl_program_ok`, Cshmgen
then succeeds.
-/

namespace CompCert4Lean.Cfrontend.CsyntaxOk

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST (ident)
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.ClightOk
open CompCert4Lean.Cfrontend.SimplExpr

abbrev cexpr := Csyntax.expr
abbrev cexprlist := Csyntax.exprlist
abbrev ctypeof := Csyntax.typeof

def tyEq (t1 t2 : type) : Bool :=
  match type_eq t1 t2 with
  | .left _ => true
  | .right _ => false

theorem tyEq_eq {t1 t2} (h : tyEq t1 t2 = true) : t1 = t2 := by
  unfold tyEq at h; split at h
  · assumption
  · cases h

/-- The bitfield designated by a CompCert C lvalue. -/
def csBf (ce : composite_env) : cexpr → bitfield
  | .Efield l f _ => (fieldBf ce (ctypeof l) f).getD .Full
  | _ => .Full

def isFull : bitfield → Bool
  | .Full => true
  | _ => false

/-- The value of an assignment, as SimplExpr rebuilds it from the temporary. -/
def assignValueOk (ce : composite_env) (ty : type) (bf : bitfield) : Bool :=
  exprOk ce (make_assign_value bf (.Etempvar xH ty))

def argTypesOk : List type → List type → Bool
  | [], [] => true
  | [], _ :: _ => false
  | a :: as, t :: ts => castOk a t && argTypesOk as ts
  | a :: as, [] => castOk a (default_argument_conversion a) && argTypesOk as []

def typesOf : cexprlist → List type
  | .Enil => []
  | .Econs r rl => ctypeof r :: typesOf rl

def incrOp : incr_or_decr → binary_operation
  | .Incr => .Oadd
  | .Decr => .Osub

mutual
  /-- `e` is a well-typed rvalue. -/
  def rOk (ce : composite_env) : cexpr → Bool
    | .Eval v _ =>
        match v with
        | .Vint _ | .Vlong _ | .Vfloat _ | .Vsingle _ => true
        | _ => false
    | .Esizeof t _ | .Ealignof t _ => complete_type ce t
    | .Evalof l ty => lOk ce l && tyEq ty (ctypeof l) && loadOk (ctypeof l) (csBf ce l)
    | .Eaddrof l _ => lOk ce l && isFull (csBf ce l)
    | .Eunop op r _ => rOk ce r && unopOk op (ctypeof r)
    | .Ebinop op r1 r2 _ =>
        rOk ce r1 && rOk ce r2 && binopOk ce op (ctypeof r1) (ctypeof r2)
    | .Ecast r ty => rOk ce r && castOk (ctypeof r) ty
    | .Eseqand r1 r2 _ | .Eseqor r1 r2 _ =>
        rOk ce r1 && rOk ce r2 && castOk (ctypeof r2) type_bool
    | .Econdition r1 r2 r3 ty =>
        rOk ce r1 && rOk ce r2 && rOk ce r3 && castOk (ctypeof r2) ty &&
          castOk (ctypeof r3) ty
    | .Eassign l r ty =>
        lOk ce l && rOk ce r && tyEq ty (ctypeof l) && castOk (ctypeof r) (ctypeof l) &&
          storeOk ce (ctypeof l) (csBf ce l) && castOk (ctypeof l) (ctypeof l) &&
          assignValueOk ce (ctypeof l) (csBf ce l)
    | .Eassignop op l r tyres ty =>
        lOk ce l && rOk ce r && tyEq ty (ctypeof l) && loadOk (ctypeof l) (csBf ce l) &&
          binopOk ce op (ctypeof l) (ctypeof r) && castOk tyres (ctypeof l) &&
          storeOk ce (ctypeof l) (csBf ce l) && castOk (ctypeof l) (ctypeof l) &&
          assignValueOk ce (ctypeof l) (csBf ce l)
    | .Epostincr id l ty =>
        lOk ce l && tyEq ty (ctypeof l) && loadOk (ctypeof l) (csBf ce l) &&
          binopOk ce (incrOp id) (ctypeof l) type_int32s &&
          castOk (incrdecr_type (ctypeof l)) (ctypeof l) &&
          storeOk ce (ctypeof l) (csBf ce l)
    | .Ecomma r1 r2 ty => rOk ce r1 && rOk ce r2 && tyEq ty (ctypeof r2)
    | .Ecall r1 rl _ =>
        rOk ce r1 && rlOk ce rl && calleeOk (ctypeof r1) &&
          argTypesOk (typesOf rl) (calleeArgs (ctypeof r1))
    | .Ebuiltin _ tyargs rl _ => rlOk ce rl && argTypesOk (typesOf rl) tyargs
    | .Evar _ _ | .Efield _ _ _ | .Ederef _ _ | .Eloc _ _ _ _ | .Eparen _ _ _ => false

  /-- `l` is a well-typed lvalue. -/
  def lOk (ce : composite_env) : cexpr → Bool
    | .Evar _ _ => true
    | .Ederef r _ => rOk ce r
    | .Efield r f _ => rOk ce r && (fieldBf ce (ctypeof r) f).isSome
    | _ => false

  def rlOk (ce : composite_env) : cexprlist → Bool
    | .Enil => true
    | .Econs r rl => rOk ce r && rlOk ce rl
end

mutual
  def sOk (ce : composite_env) (tyret : type) : Csyntax.statement → Bool
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
    | .Sdo e => rOk ce e
    | .Ssequence s1 s2 => sOk ce tyret s1 && sOk ce tyret s2
    | .Sifthenelse e s1 s2 => rOk ce e && sOk ce tyret s1 && sOk ce tyret s2
    | .Swhile e s | .Sdowhile e s => rOk ce e && sOk ce tyret s
    | .Sfor s1 e s3 s4 =>
        sOk ce tyret s1 && rOk ce e && sOk ce tyret s3 && sOk ce tyret s4
    | .Sreturn (some e) => rOk ce e && castOk (ctypeof e) tyret
    | .Sswitch e ls => rOk ce e && switchOk (ctypeof e) && lsOk ce tyret ls
    | .Slabel _ s => sOk ce tyret s

  def lsOk (ce : composite_env) (tyret : type) : Csyntax.labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s ls => sOk ce tyret s && lsOk ce tyret ls
end

def functionOk (ce : composite_env) (f : Csyntax.function) : Bool :=
  sOk ce f.fn_return f.fn_body && f.fn_vars.all (fun v => complete_type ce v.2) &&
    f.fn_params.all (paramOk ce)

def fundefOk (ce : composite_env) : Csyntax.fundef → Bool
  | .Internal f => functionOk ce f
  | .External ef args res cc =>
      match Common.AST.signature_eq (Common.AST.ef_sig ef) (signature_of_type args res cc) with
      | .left _ => true
      | .right _ => false

/-- The CompCert C well-typedness checker. -/
def programOk (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun f => fundefOk p.prog_comp_env f
    | .Gvar _ => true

/-! ## Soundness -/

theorem clight_programOk_iff {p : Clight.program} :
    ClightOk.programOk p = true ↔ ∀ i f, (i, Common.AST.globdef.Gfun f) ∈ p.prog_defs →
      ClightOk.fundefOk p.prog_comp_env f = true := by
  simp only [ClightOk.programOk, List.all_eq_true]
  constructor
  · intro h i f hm; simpa using h _ hm
  · intro h d hm
    rcases d with ⟨i, g⟩
    cases g with
    | Gfun f => exact h i f hm
    | Gvar => rfl

section Sound

set_option linter.unusedSectionVars false

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
variable {ce : composite_env}

abbrev stmtsOk (ce : composite_env) (sl : List Clight.statement) : Prop :=
  ∀ s ∈ sl, ∀ tyret, stmtOk ce tyret s = true

theorem stmtsOk_append {sl1 sl2} (h1 : stmtsOk ce sl1) (h2 : stmtsOk ce sl2) :
    stmtsOk ce (sl1 ++ sl2) := by
  intro s hs; rcases List.mem_append.mp hs with h | h
  · exact h1 s h
  · exact h2 s h

theorem stmtsOk_nil : stmtsOk ce [] := by intro s hs; cases hs

theorem stmtsOk_cons {s sl} (h : ∀ tyret, stmtOk ce tyret s = true) (hl : stmtsOk ce sl) :
    stmtsOk ce (s :: sl) := by
  intro s' hs; rcases List.mem_cons.mp hs with rfl | h'
  · exact h
  · exact hl s' h'

theorem stmtsOk_single {s} (h : ∀ tyret, stmtOk ce tyret s = true) : stmtsOk ce [s] :=
  stmtsOk_cons h stmtsOk_nil

theorem makeseq_rec_ok {tyret} :
    ∀ (s : Clight.statement) sl, stmtOk ce tyret s = true → stmtsOk ce sl →
      stmtOk ce tyret (makeseq_rec s sl) = true
  | s, [], h, _ => h
  | s, s' :: rest, h, hl => by
      simp only [makeseq_rec]
      apply makeseq_rec_ok
      · simp only [stmtOk, Bool.and_eq_true]
        exact ⟨h, hl s' List.mem_cons_self tyret⟩
      · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem makeseq_ok {tyret sl} (h : stmtsOk ce sl) : stmtOk ce tyret (makeseq sl) = true :=
  makeseq_rec_ok _ _ rfl h

theorem makeif_ok {tyret a s1 s2} (ha : exprOk ce a = true) (h1 : stmtOk ce tyret s1 = true)
    (h2 : stmtOk ce tyret s2 = true) : stmtOk ce tyret (makeif a s1 s2) = true := by
  unfold makeif
  split
  · split
    · split
      · exact h1
      · exact h2
    · simp [stmtOk, ha, h1, h2]
  · simp [stmtOk, ha, h1, h2]

/-- Typing of a set destination: every cast in its chain is valid. -/
def SdOk : set_destination → type → Prop
  | .SDbase tycast _ _, t => castOk t tycast = true
  | .SDcons tycast ty _ sd, t => castOk t tycast = true ∧ SdOk sd ty

def DstOk : destination → type → Prop
  | .For_set sd, t => SdOk sd t
  | _, _ => True

theorem do_set_ok {sd a} (ha : exprOk ce a = true) (hs : SdOk sd (Clight.typeof a)) :
    stmtsOk ce (do_set sd a) := by
  induction sd generalizing a with
  | SDbase tycast ty tmp =>
      simp only [do_set]
      exact stmtsOk_single fun _ => by simpa [stmtOk, exprOk, ha, SdOk] using hs
  | SDcons tycast ty tmp sd ih =>
      simp only [do_set]
      simp only [SdOk] at hs
      exact stmtsOk_cons (fun _ => by simpa [stmtOk, exprOk, ha] using hs.1)
        (ih (a := .Etempvar tmp ty) rfl hs.2)

theorem finish_ok {dst sl a t} (hsl : stmtsOk ce sl) (ha : exprOk ce a = true)
    (ht : Clight.typeof a = t) (hd : DstOk dst t) : stmtsOk ce (finish dst sl a).1 := by
  cases dst with
  | For_val | For_effects => exact hsl
  | For_set sd =>
      subst ht
      exact stmtsOk_append hsl (do_set_ok ha hd)

/-- What the translation of an lvalue satisfies. -/
def LvInv (ce : composite_env) (a : Clight.expr) (l : cexpr) : Prop :=
  lvOk ce a = true ∧ lvBf ce a = some (csBf ce l) ∧ Clight.typeof a = ctypeof l

theorem exprOk_of_lv {a bf} (h : lvOk ce a = true) (hb : lvBf ce a = some bf)
    (hl : loadOk (Clight.typeof a) bf = true) : exprOk ce a = true := by
  simp only [lvOk, Bool.and_eq_true] at h
  cases a with
  | Evar => simp only [lvBf, Option.some.injEq] at hb; subst hb; exact hl
  | Ederef c t =>
      simp only [lvBf, Option.some.injEq] at hb; subst hb
      simp only [exprOk, Bool.and_eq_true]; exact ⟨h.2, hl⟩
  | Efield c f t =>
      simp only [lvBf] at hb
      simp only [exprOk, Bool.and_eq_true, hb]; exact ⟨h.2, hl⟩
  | _ => simp at h

theorem castOk_ptr (t : type) : castOk (Tpointer t noattr) (Tpointer t noattr) = true := rfl

theorem make_set_ok {bf id a} (h : lvOk ce a = true) (hb : lvBf ce a = some bf)
    (hl : loadOk (Clight.typeof a) bf = true) :
    ∀ tyret, stmtOk ce tyret (make_set bf id a) = true := by
  intro tyret
  unfold make_set
  split
  · simp [stmtOk, exprOk_of_lv h hb hl]
  · rename_i chunk hc
    unfold chunk_for_volatile_type at hc
    have hfull : bf = .Full := by
      split at hc
      · split at hc
        · split at hc
          · rfl
          · cases hc
        · cases hc
      · cases hc
    subst hfull
    simp only [lvOk, Bool.and_eq_true] at h
    simp [stmtOk, argsOk, castOk_ptr, Clight.typeof]
    cases a <;> simp_all [lvBf, exprOk]

theorem make_assign_ok {bf a r} (h : lvOk ce a = true) (hb : lvBf ce a = some bf)
    (hs : storeOk ce (Clight.typeof a) bf = true) (hr : exprOk ce r = true)
    (hc : castOk (Clight.typeof r) (Clight.typeof a) = true) :
    ∀ tyret, stmtOk ce tyret (make_assign bf a r) = true := by
  intro tyret
  unfold make_assign
  split
  · simp [stmtOk, h, hb, hs, hr, hc]
  · rename_i chunk hch
    unfold chunk_for_volatile_type at hch
    have hfull : bf = .Full := by
      split at hch
      · split at hch
        · split at hch
          · rfl
          · cases hch
        · cases hch
      · cases hch
    subst hfull
    simp only [lvOk, Bool.and_eq_true] at h
    have hadd : exprOk ce (.Eaddrof a (Tpointer (Clight.typeof a) noattr)) = true := by
      cases a <;> simp_all [lvBf, exprOk]
    simp only [stmtOk, argsOk, hadd, hr, hc, Bool.and_true, Bool.true_and]
    exact castOk_ptr _

theorem assignValueOk_any {ty bf} (h : assignValueOk ce ty bf = true) (t) :
    exprOk ce (make_assign_value bf (.Etempvar t ty)) = true := by
  unfold assignValueOk at h
  cases bf with
  | Full => rfl
  | Bits sz sg pos w =>
      simp only [make_assign_value, make_normalize] at h ⊢
      cases sz <;> cases sg <;> simp_all [exprOk, Clight.typeof]

theorem typeof_assign_value (bf t ty) :
    Clight.typeof (make_assign_value bf (.Etempvar t ty)) = ty := by
  cases bf with
  | Full => rfl
  | Bits sz sg _ _ =>
      simp only [make_assign_value, make_normalize]; cases sz <;> cases sg <;> rfl

/-! ### Monadic inversion -/

theorem bind_inv {α β : Type} {x : mon α} {f : α → mon β} {g g' : generator} {v : β} {hb}
    (h : SimplExpr.bind x f g = .Res v g' hb) :
    ∃ (a : α) (gm : generator) (h1 : _) (h2 : _), x g = .Res a gm h1 ∧ f a gm = .Res v g' h2 := by
  unfold SimplExpr.bind at h
  split at h
  · cases h
  · rename_i a gm h1 hx
    split at h
    · cases h
    · rename_i b g'' h2 hf
      cases h
      exact ⟨a, gm, h1, h2, hx, hf⟩

theorem is_bitfield_access_eq {a bf bf' g g' hb} (h : is_bitfield_access ce a g = .Res bf g' hb)
    (hl : lvBf ce a = some bf') : bf = bf' := by
  unfold is_bitfield_access at h
  cases a with
  | Efield r f t =>
      simp only [lvBf, fieldBf] at hl
      simp only at h
      cases ht : Clight.typeof r <;> (try simp only [ht] at h) <;> (try simp only [ht] at hl) <;>
        try (simp at hl; done)
      all_goals
        unfold is_bitfield_access_aux at h
        split at hl
        · cases hl
        · rename_i co hco
          simp only [hco] at h
          split at hl
          · rename_i ofs b hfo
            simp only [Option.some.injEq] at hl
            simp only [hfo] at h
            cases h; exact hl
          · cases hl
  | Evar => simp only [lvBf, Option.some.injEq] at hl; cases h; exact hl
  | Ederef => simp only [lvBf, Option.some.injEq] at hl; cases h; exact hl
  | _ => simp [lvBf] at hl

theorem transl_valof_ok {ty a sl a' g g' hb} (h : transl_valof ce ty a g = .Res (sl, a') g' hb)
    (hl : lvOk ce a = true) (hbf : lvBf ce a = some bf) (hty : Clight.typeof a = ty)
    (hload : loadOk ty bf = true) :
    stmtsOk ce sl ∧ exprOk ce a' = true ∧ Clight.typeof a' = ty := by
  unfold transl_valof at h
  split at h
  · obtain ⟨t, g1, _, _, _, h⟩ := bind_inv h
    obtain ⟨bf', g2, _, _, hbfa, h⟩ := bind_inv h
    cases h
    have := is_bitfield_access_eq hbfa hbf
    subst this
    subst hty
    exact ⟨stmtsOk_single (make_set_ok hl hbf hload), rfl, rfl⟩
  · cases h
    subst hty
    exact ⟨stmtsOk_nil, exprOk_of_lv hl hbf hload, rfl⟩

/-- `ty` converts to itself whenever it can be stored. -/
theorem lv_full_of_addrof {a ty} (h : exprOk ce (.Eaddrof a ty) = true) :
    lvOk ce a = true ∧ lvBf ce a = some .Full := by
  cases a with
  | Evar => exact ⟨rfl, rfl⟩
  | Ederef c t =>
      simp only [exprOk, Bool.and_eq_true] at h
      exact ⟨by simp [lvOk, lvBf, h.2], rfl⟩
  | Efield c f t =>
      simp only [exprOk, Bool.and_eq_true, beq_iff_eq, lvBf] at h
      exact ⟨by simp [lvOk, lvBf, h.1, h.2], h.1⟩
  | _ => simp [exprOk, lvBf] at h

theorem Ederef'_ok {a ty l} (ha : exprOk ce a = true) :
    LvInv ce (Ederef' a ty) (.Ederef l ty) := by
  unfold Ederef'
  split
  · rename_i a' t
    split
    · rename_i heq
      have heq' : Lib.Coqlib.proj_sumbool (type_eq ty (Clight.typeof a')) = true := heq
      have hty : ty = Clight.typeof a' := by
        revert heq'
        cases type_eq ty (Clight.typeof a') <;> simp [Lib.Coqlib.proj_sumbool] <;> assumption
      obtain ⟨h1, h2⟩ := lv_full_of_addrof ha
      exact ⟨h1, by simpa [csBf] using h2, hty.symm⟩
    · exact ⟨by simp [lvOk, lvBf, ha], rfl, rfl⟩
  · exact ⟨by simp [lvOk, lvBf, ha], rfl, rfl⟩

theorem pure_inv {α : Type} {x y : α} {g g' : generator} {hb}
    (h : (Pure.pure x : mon α) g = .Res y g' hb) : x = y ∧ g = g' := by
  cases h; exact ⟨rfl, rfl⟩

theorem ret_inv {α : Type} {x y : α} {g g' : generator} {hb}
    (h : ret x g = .Res y g' hb) : x = y ∧ g = g' := by
  cases h; exact ⟨rfl, rfl⟩

theorem finish_inv {dst sl0 a0 sl a} (h : finish dst sl0 a0 = (sl, a)) :
    sl = (finish dst sl0 a0).1 ∧ a = a0 := by
  cases dst <;> simp only [finish, Prod.mk.injEq] at h ⊢ <;> exact ⟨h.1.symm, h.2.symm⟩

theorem Eaddrof'_ok {a ty} (h : lvOk ce a = true) (hb : lvBf ce a = some .Full) :
    exprOk ce (Eaddrof' a ty) = true ∧ Clight.typeof (Eaddrof' a ty) = ty := by
  have hdirect : exprOk ce (.Eaddrof a ty) = true := by
    simp only [lvOk, Bool.and_eq_true] at h
    cases a <;> simp_all [exprOk, lvBf]
  unfold Eaddrof'
  split
  · rename_i a' t
    split
    · rename_i heq
      have heq' : Lib.Coqlib.proj_sumbool (type_eq ty (Clight.typeof a')) = true := heq
      have hty : ty = Clight.typeof a' := by
        revert heq'
        cases type_eq ty (Clight.typeof a') <;> simp [Lib.Coqlib.proj_sumbool] <;> assumption
      simp only [lvOk, Bool.and_eq_true] at h
      exact ⟨h.2, hty.symm⟩
    · exact ⟨hdirect, rfl⟩
  · exact ⟨hdirect, rfl⟩

theorem incrdecr_ok {id x ty} (hx : exprOk ce x = true) (ht : Clight.typeof x = ty)
    (hb : binopOk ce (incrOp id) ty type_int32s = true) :
    exprOk ce (transl_incrdecr id x ty) = true ∧
      Clight.typeof (transl_incrdecr id x ty) = incrdecr_type ty := by
  subst ht
  cases id <;> simp_all [transl_incrdecr, exprOk, incrOp, Clight.typeof]

theorem argsOk_of {tl} : ∀ (al : List Clight.expr) ts, (∀ x ∈ al, exprOk ce x = true) →
    al.map Clight.typeof = ts → argTypesOk ts tl = true → argsOk ce al tl = true
  | [], [], _, _, h => by cases tl <;> simp_all [argTypesOk, argsOk]
  | a :: as, t :: ts, hx, hm, h => by
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      cases tl with
      | nil =>
          simp only [argTypesOk, Bool.and_eq_true] at h
          simp only [argsOk, Bool.and_eq_true]
          exact ⟨⟨hx a List.mem_cons_self, h.1⟩,
            argsOk_of as ts (fun x hm' => hx x (List.mem_cons_of_mem _ hm')) hm h.2⟩
      | cons t' tl =>
          simp only [argTypesOk, Bool.and_eq_true] at h
          simp only [argsOk, Bool.and_eq_true]
          exact ⟨⟨hx a List.mem_cons_self, h.1⟩,
            argsOk_of as ts (fun x hm' => hx x (List.mem_cons_of_mem _ hm')) hm h.2⟩
  | [], _ :: _, _, hm, _ => by simp at hm
  | _ :: _, [], _, hm, _ => by simp at hm

/-- What translating `e` towards `dst` produces. -/
def Post (ce : composite_env) (e : cexpr) (dst : destination) (sl : List Clight.statement)
    (a : Clight.expr) : Prop :=
  stmtsOk ce sl ∧ (dst = .For_val →
    (rOk ce e = true → exprOk ce a = true ∧ Clight.typeof a = ctypeof e) ∧
    (lOk ce e = true → LvInv ce a e))

theorem csBf_of_lv {l a} (h : LvInv ce a l) : lvBf ce a = some (csBf ce l) := h.2.1

set_option hygiene false in
local macro "rv" : tactic => `(tactic|
  (rcases ‹(_ ∧ _) ∨ (_ ∧ _)› with ⟨hr, hd⟩ | ⟨hl, _⟩
   rotate_left
   · simp [lOk] at hl))

set_option hygiene false in
local macro "lv" : tactic => `(tactic|
  (rcases ‹(_ ∧ _) ∨ (_ ∧ _)› with ⟨hr, _⟩ | ⟨hl, rfl⟩
   · simp [rOk] at hr))

set_option hygiene false in
local macro "notl" : tactic => `(tactic| (intro hl'; simp [lOk] at hl'))
set_option hygiene false in
local macro "notr" : tactic => `(tactic| (intro hr'; simp [rOk] at hr'))

set_option maxHeartbeats 4000000 in
mutual
theorem expr_ok (e : cexpr) (dst : destination) {g g' : generator} {sl a hb}
    (h : transl_expr ce dst e g = .Res (sl, a) g' hb)
    (H : (rOk ce e = true ∧ DstOk dst (ctypeof e)) ∨ (lOk ce e = true ∧ dst = .For_val)) :
    Post ce e dst sl a := by
  cases e with
  | Eloc => rv; simp [rOk] at hr
  | Eparen => rv; simp [rOk] at hr
  | Evar x ty =>
      lv
      simp only [transl_expr, ret, finish] at h
      cases h
      exact ⟨stmtsOk_nil, fun _ => ⟨by notr, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
  | Ederef r ty =>
      lv
      simp only [lOk] at hl
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      simp only [finish, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have ih := expr_ok r .For_val h1 (.inl ⟨hl, trivial⟩)
      exact ⟨ih.1, fun _ => ⟨by notr, fun _ => Ederef'_ok ((ih.2 rfl).1 hl).1⟩⟩
  | Efield r f ty =>
      lv
      simp only [lOk, Bool.and_eq_true] at hl
      obtain ⟨hr, hsome⟩ := hl
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      simp only [finish, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have ih := expr_ok r .For_val h1 (.inl ⟨hr, trivial⟩)
      obtain ⟨ha1, hty⟩ := (ih.2 rfl).1 hr
      refine ⟨ih.1, fun _ => ⟨by notr, fun _ => ⟨?_, ?_, rfl⟩⟩⟩
      · simp only [lvOk, lvBf, hty, hsome, ha1, Bool.true_and]
      · simp only [lvBf, csBf, hty]
        cases hf : fieldBf ce (ctypeof r) f with
        | none => simp [hf] at hsome
        | some b => rfl
  | Eval v ty =>
      rv
      cases v <;> simp only [transl_expr] at h <;> try cases h
      all_goals
        obtain ⟨hv, -⟩ := ret_inv h
        obtain ⟨rfl, rfl⟩ := finish_inv hv
        exact ⟨finish_ok stmtsOk_nil rfl rfl hd, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
  | Esizeof t ty =>
      rv
      simp only [rOk] at hr
      simp only [transl_expr] at h
      obtain ⟨hv, -⟩ := ret_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      exact ⟨finish_ok stmtsOk_nil hr rfl hd, fun _ => ⟨fun _ => ⟨hr, rfl⟩, by notl⟩⟩
  | Ealignof t ty =>
      rv
      simp only [rOk] at hr
      simp only [transl_expr] at h
      obtain ⟨hv, -⟩ := ret_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      exact ⟨finish_ok stmtsOk_nil hr rfl hd, fun _ => ⟨fun _ => ⟨hr, rfl⟩, by notl⟩⟩
  | Evalof l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hl, hty⟩, hload⟩ := hr
      have hty := tyEq_eq hty
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)
      obtain ⟨hlv, hbf, htya⟩ := (ih.2 rfl).2 hl
      obtain ⟨hs2, ha2, hty2⟩ := transl_valof_ok h2 hlv hbf htya hload
      have hty2' : Clight.typeof a = ty := hty2.trans hty.symm
      exact ⟨finish_ok (stmtsOk_append ih.1 hs2) ha2 hty2' hd,
        fun _ => ⟨fun _ => ⟨ha2, hty2'⟩, by notl⟩⟩
  | Eaddrof l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨hl, hfull⟩ := hr
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)
      obtain ⟨hlv, hbf, _⟩ := (ih.2 rfl).2 hl
      have hbf' : lvBf ce a1 = some .Full := by
        rw [hbf]; revert hfull; cases csBf ce l <;> simp [isFull]
      obtain ⟨ha, hta⟩ := Eaddrof'_ok (ty := ty) hlv hbf'
      exact ⟨finish_ok ih.1 ha hta hd, fun _ => ⟨fun _ => ⟨ha, hta⟩, by notl⟩⟩
  | Eunop op r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ok r .For_val h1 (.inl ⟨hr.1, trivial⟩)
      obtain ⟨ha1, ht1⟩ := (ih.2 rfl).1 hr.1
      have ha : exprOk ce (.Eunop op a1 ty) = true := by
        simp only [exprOk, Bool.and_eq_true, ht1]; exact ⟨ha1, hr.2⟩
      exact ⟨finish_ok ih.1 ha rfl hd, fun _ => ⟨fun _ => ⟨ha, rfl⟩, by notl⟩⟩
  | Ebinop op r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hop⟩ := hr
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih1 := expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)
      have ih2 := expr_ok r2 .For_val h2 (.inl ⟨hr2, trivial⟩)
      obtain ⟨ha1, ht1⟩ := (ih1.2 rfl).1 hr1
      obtain ⟨ha2, ht2⟩ := (ih2.2 rfl).1 hr2
      have ha : exprOk ce (.Ebinop op a1 a2 ty) = true := by
        simp only [exprOk, Bool.and_eq_true, ht1, ht2]; exact ⟨⟨ha1, ha2⟩, hop⟩
      exact ⟨finish_ok (stmtsOk_append ih1.1 ih2.1) ha rfl hd,
        fun _ => ⟨fun _ => ⟨ha, rfl⟩, by notl⟩⟩
  | Ecast r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      cases dst with
      | For_effects =>
          have ih := expr_ok r .For_effects h (.inl ⟨hr.1, trivial⟩)
          exact ⟨ih.1, fun h => by cases h⟩
      | For_val | For_set sd =>
          simp only [transl_expr] at h
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          have ih := expr_ok r .For_val h1 (.inl ⟨hr.1, trivial⟩)
          obtain ⟨ha1, ht1⟩ := (ih.2 rfl).1 hr.1
          have ha : exprOk ce (.Ecast a1 ty) = true := by
            simp only [exprOk, Bool.and_eq_true, ht1]; exact ⟨ha1, hr.2⟩
          exact ⟨finish_ok ih.1 ha rfl hd, fun _ => ⟨fun _ => ⟨ha, rfl⟩, by notl⟩⟩
  | Eseqand r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hcast⟩ := hr
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)
      obtain ⟨ha1, -⟩ := (ih1.2 rfl).1 hr1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hcast⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) (by simp [stmtOk, exprOk])),
            fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, trivial⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) rfl), fun h => by cases h⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hcast, hd⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) (makeseq_ok (do_set_ok rfl hd))),
            fun h => by cases h⟩
  | Eseqor r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hcast⟩ := hr
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)
      obtain ⟨ha1, -⟩ := (ih1.2 rfl).1 hr1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hcast⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (by simp [stmtOk, exprOk]) (makeseq_ok ih2.1)),
            fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, trivial⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 rfl (makeseq_ok ih2.1)), fun h => by cases h⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hcast, hd⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok (do_set_ok rfl hd)) (makeseq_ok ih2.1)),
            fun h => by cases h⟩
  | Econdition r1 r2 r3 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hc2⟩, hc3⟩ := hr
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)
      obtain ⟨ha1, -⟩ := (ih1.2 rfl).1 hr1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hc2⟩)
          have ih3 := expr_ok r3 _ h3 (.inl ⟨hr3, hc3⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) (makeseq_ok ih3.1)),
            fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, trivial⟩)
          have ih3 := expr_ok r3 _ h3 (.inl ⟨hr3, trivial⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) (makeseq_ok ih3.1)), fun h => by cases h⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, -, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          have ih2 := expr_ok r2 _ h2 (.inl ⟨hr2, hc2, hd⟩)
          have ih3 := expr_ok r3 _ h3 (.inl ⟨hr3, hc3, hd⟩)
          exact ⟨stmtsOk_append ih1.1 (stmtsOk_single fun _ =>
              makeif_ok ha1 (makeseq_ok ih2.1) (makeseq_ok ih3.1)), fun h => by cases h⟩
  | Eassign l r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨hl, hrr⟩, hty⟩, hcast⟩, hst⟩, hrefl⟩, hav⟩ := hr
      have hty := tyEq_eq hty
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨bf, g3, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)
      have ih2 := expr_ok r .For_val h2 (.inl ⟨hrr, trivial⟩)
      obtain ⟨hlv, hbf, hty1⟩ := (ih1.2 rfl).2 hl
      obtain ⟨ha2, hty2⟩ := (ih2.2 rfl).1 hrr
      have := is_bitfield_access_eq hbfa hbf
      subst this
      cases dst with
      | For_effects =>
          obtain ⟨hv, -⟩ := ret_inv h
          cases hv
          refine ⟨stmtsOk_append (stmtsOk_append ih1.1 ih2.1) (stmtsOk_single ?_),
            fun h => by cases h⟩
          exact make_assign_ok hlv hbf (by rwa [hty1]) ha2 (by rwa [hty1, hty2])
      | For_val | For_set sd =>
          obtain ⟨t, g4, _, _, -, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          have hval := assignValueOk_any hav t
          have htv : Clight.typeof (make_assign_value (csBf ce l) (.Etempvar t (ctypeof l))) =
              ty := (typeof_assign_value _ _ _).trans hty.symm
          refine ⟨finish_ok (stmtsOk_append (stmtsOk_append ih1.1 ih2.1)
            (stmtsOk_cons (fun _ => ?_) (stmtsOk_single ?_))) hval htv hd,
            fun _ => ⟨fun _ => ⟨hval, htv⟩, by notl⟩⟩
          · simp [stmtOk, exprOk, ha2, hty2, hcast]
          · exact make_assign_ok hlv hbf (by rwa [hty1]) rfl (by rwa [hty1])
  | Eassignop op l r tyres ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hrr⟩, hty⟩, hload⟩, hop⟩, hcast⟩, hst⟩, hrefl⟩, hav⟩ := hr
      have hty := tyEq_eq hty
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨bf, g4, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)
      have ih2 := expr_ok r .For_val h2 (.inl ⟨hrr, trivial⟩)
      obtain ⟨hlv, hbf, hty1⟩ := (ih1.2 rfl).2 hl
      obtain ⟨ha2, hty2⟩ := (ih2.2 rfl).1 hrr
      obtain ⟨hs3, ha3, hty3⟩ := transl_valof_ok h3 hlv hbf hty1 hload
      have := is_bitfield_access_eq hbfa hbf
      subst this
      have hop' : exprOk ce (.Ebinop op a3 a2 tyres) = true := by
        simp only [exprOk, Bool.and_eq_true, hty3, hty2]; exact ⟨⟨ha3, ha2⟩, hop⟩
      cases dst with
      | For_effects =>
          obtain ⟨hv, -⟩ := ret_inv h
          cases hv
          refine ⟨stmtsOk_append (stmtsOk_append (stmtsOk_append ih1.1 ih2.1) hs3)
            (stmtsOk_single ?_), fun h => by cases h⟩
          exact make_assign_ok hlv hbf (by rwa [hty1]) hop' (by rwa [hty1])
      | For_val | For_set sd =>
          obtain ⟨t, g5, _, _, -, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          have hval := assignValueOk_any hav t
          have htv : Clight.typeof (make_assign_value (csBf ce l) (.Etempvar t (ctypeof l))) =
              ty := (typeof_assign_value _ _ _).trans hty.symm
          refine ⟨finish_ok (stmtsOk_append (stmtsOk_append (stmtsOk_append ih1.1 ih2.1) hs3)
            (stmtsOk_cons (fun _ => ?_) (stmtsOk_single ?_))) hval htv hd,
            fun _ => ⟨fun _ => ⟨hval, htv⟩, by notl⟩⟩
          · simp only [stmtOk, exprOk, Bool.and_eq_true] at hop' ⊢
            exact ⟨hop', hcast⟩
          · exact make_assign_ok hlv hbf (by rwa [hty1]) rfl (by rwa [hty1])
  | Epostincr id l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨hl, hty⟩, hload⟩, hop⟩, hcast⟩, hst⟩ := hr
      have hty := tyEq_eq hty
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨bf, g2, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)
      obtain ⟨hlv, hbf, hty1⟩ := (ih1.2 rfl).2 hl
      have := is_bitfield_access_eq hbfa hbf
      subst this
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          obtain ⟨hs2, ha2, hty2⟩ := transl_valof_ok h2 hlv hbf hty1 hload
          obtain ⟨hi, hti⟩ := incrdecr_ok (id := id) ha2 hty2 hop
          refine ⟨stmtsOk_append (stmtsOk_append ih1.1 hs2) (stmtsOk_single ?_),
            fun h => by cases h⟩
          exact make_assign_ok hlv hbf (by rwa [hty1]) hi (by rwa [hti, hty1])
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, -, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨hi, hti⟩ := incrdecr_ok (id := id) (x := .Etempvar t (ctypeof l)) (ty := ctypeof l) rfl rfl hop
          refine ⟨finish_ok (stmtsOk_append ih1.1
            (stmtsOk_cons (make_set_ok hlv hbf (by rwa [hty1])) (stmtsOk_single ?_)))
            rfl hty.symm hd, fun _ => ⟨fun _ => ⟨rfl, hty.symm⟩, by notl⟩⟩
          exact make_assign_ok hlv hbf (by rwa [hty1]) hi (by rwa [hti, hty1])
  | Ecomma r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hty⟩ := hr
      have hty := tyEq_eq hty
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      have ih1 := expr_ok r1 .For_effects h1 (.inl ⟨hr1, trivial⟩)
      have ih2 := expr_ok r2 dst h2 (.inl ⟨hr2, by
        change DstOk dst ty at hd; rwa [hty] at hd⟩)
      refine ⟨stmtsOk_append ih1.1 ih2.1, fun hdst => ⟨fun _ => ?_, by notl⟩⟩
      obtain ⟨ha, hta⟩ := (ih2.2 hdst).1 hr2
      exact ⟨ha, hta.trans hty.symm⟩
  | Ecall r1 rl ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨hr1, hrl⟩, hcal⟩, hargs⟩ := hr
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      have ih1 := expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)
      obtain ⟨ha1, hty1⟩ := (ih1.2 rfl).1 hr1
      obtain ⟨hs2, hal, htl⟩ := exprlist_ok rl h2 hrl
      have hcall : ∀ x tyret, stmtOk ce tyret (.Scall x a1 al2) = true := by
        intro x tyret
        simp only [stmtOk, Bool.and_eq_true, hty1]
        exact ⟨⟨hcal, ha1⟩, argsOk_of _ _ hal htl hargs⟩
      cases dst with
      | For_effects =>
          obtain ⟨hv, -⟩ := ret_inv h
          cases hv
          exact ⟨stmtsOk_append (stmtsOk_append ih1.1 hs2) (stmtsOk_single (hcall _)),
            fun h => by cases h⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, -, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          exact ⟨finish_ok (stmtsOk_append (stmtsOk_append ih1.1 hs2)
            (stmtsOk_single (hcall _))) rfl rfl hd, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
  | Ebuiltin ef tyargs rl ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨hrl, hargs⟩ := hr
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, al1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hs1, hal, htl⟩ := exprlist_ok rl h1 hrl
      have hb : ∀ x tyret, stmtOk ce tyret (.Sbuiltin x ef tyargs al1) = true := by
        intro x tyret
        simp only [stmtOk]
        exact argsOk_of _ _ hal htl hargs
      cases dst with
      | For_effects =>
          obtain ⟨hv, -⟩ := ret_inv h
          cases hv
          exact ⟨stmtsOk_append hs1 (stmtsOk_single (hb _)), fun h => by cases h⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, -, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          exact ⟨finish_ok (stmtsOk_append hs1 (stmtsOk_single (hb _))) rfl rfl hd,
            fun _ => ⟨fun _ => ⟨rfl, rfl⟩, by notl⟩⟩
termination_by sizeOf e

theorem exprlist_ok (el : cexprlist) {g g' : generator} {sl al hb}
    (h : transl_exprlist ce el g = .Res (sl, al) g' hb) (H : rlOk ce el = true) :
    stmtsOk ce sl ∧ (∀ x ∈ al, exprOk ce x = true) ∧ al.map Clight.typeof = typesOf el := by
  cases el with
  | Enil =>
      obtain ⟨hv, -⟩ := ret_inv h
      cases hv
      exact ⟨stmtsOk_nil, (fun _ h => by cases h), rfl⟩
  | Econs r rl =>
      simp only [rlOk, Bool.and_eq_true] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      have ih1 := expr_ok r .For_val h1 (.inl ⟨H.1, trivial⟩)
      obtain ⟨ha1, hty1⟩ := (ih1.2 rfl).1 H.1
      obtain ⟨hs2, hal, htl⟩ := exprlist_ok rl h2 H.2
      refine ⟨stmtsOk_append ih1.1 hs2, ?_, by simp [typesOf, hty1, htl]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha1
      · exact hal x hx
termination_by sizeOf el
end

theorem expression_ok {e : cexpr} {g g' s a hb}
    (h : transl_expression ce e g = .Res (s, a) g' hb) (hr : rOk ce e = true) :
    (∀ tyret, stmtOk ce tyret s = true) ∧ exprOk ce a = true ∧ Clight.typeof a = ctypeof e := by
  unfold transl_expression at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, -⟩ := pure_inv h
  cases hv
  have ih := expr_ok e .For_val h1 (.inl ⟨hr, trivial⟩)
  exact ⟨fun _ => makeseq_ok ih.1, (ih.2 rfl).1 hr⟩

theorem expr_stmt_ok {e : cexpr} {g g' s hb}
    (h : transl_expr_stmt ce e g = .Res s g' hb) (hr : rOk ce e = true) :
    ∀ tyret, stmtOk ce tyret s = true := by
  unfold transl_expr_stmt at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, -⟩ := pure_inv h
  cases hv
  exact fun _ => makeseq_ok (expr_ok e .For_effects h1 (.inl ⟨hr, trivial⟩)).1

theorem if_ok {e : cexpr} {s1 s2 g g' s hb}
    (h : transl_if ce e s1 s2 g = .Res s g' hb) (hr : rOk ce e = true)
    (h1 : ∀ tyret, stmtOk ce tyret s1 = true) (h2 : ∀ tyret, stmtOk ce tyret s2 = true) :
    ∀ tyret, stmtOk ce tyret s = true := by
  unfold transl_if at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, he, h⟩ := bind_inv h
  obtain ⟨hv, -⟩ := pure_inv h
  cases hv
  have ih := expr_ok e .For_val he (.inl ⟨hr, trivial⟩)
  intro tyret
  exact makeseq_ok (stmtsOk_append ih.1
    (stmtsOk_single fun t => makeif_ok ((ih.2 rfl).1 hr).1 (h1 t) (h2 t)))

mutual
theorem stmt_ok {tyret} (s : Csyntax.statement) {g g' ts hb}
    (h : transl_stmt ce s g = .Res ts g' hb) (H : sOk ce tyret s = true) :
    stmtOk ce tyret ts = true := by
  cases s with
  | Sskip => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
  | Sbreak => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
  | Scontinue => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
  | Sgoto => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
  | Sdo e =>
      simp only [sOk] at H
      simp only [transl_stmt] at h
      exact expr_stmt_ok h H tyret
  | Ssequence s1 s2 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      simp only [stmtOk, Bool.and_eq_true]
      exact ⟨stmt_ok s1 h1 H.1, stmt_ok s2 h2 H.2⟩
  | Sifthenelse e s1 s2 =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨he, hs1⟩, hs2⟩ := H
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨s', a⟩, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨hse, hae, -⟩ := expression_ok h3 he
      split at h
      · obtain ⟨hv, -⟩ := pure_inv h
        cases hv
        simp [stmtOk, hse tyret]
      · obtain ⟨hv, -⟩ := pure_inv h
        cases hv
        simp [stmtOk, hse tyret, hae, stmt_ok s1 h1 hs1, stmt_ok s2 h2 hs2]
  | Swhile e s1 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [transl_stmt] at h
      obtain ⟨t0, g1, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t1, g2, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      simp [stmtOk, if_ok h0 H.1 (fun _ => rfl) (fun _ => rfl) tyret, stmt_ok s1 h1 H.2]
  | Sdowhile e s1 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [transl_stmt] at h
      obtain ⟨t0, g1, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t1, g2, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      simp [stmtOk, if_ok h0 H.1 (fun _ => rfl) (fun _ => rfl) tyret, stmt_ok s1 h1 H.2]
  | Sfor s1 e s3 s4 =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨⟨hs1, he⟩, hs3⟩, hs4⟩ := H
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t0, g2, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t3, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨t4, g4, _, _, h4, h⟩ := bind_inv h
      have hi := if_ok h0 he (fun _ => rfl) (fun _ => rfl) tyret
      split at h
      · obtain ⟨hv, -⟩ := pure_inv h
        cases hv
        simp [stmtOk, hi, stmt_ok s3 h3 hs3, stmt_ok s4 h4 hs4]
      · obtain ⟨hv, -⟩ := pure_inv h
        cases hv
        simp [stmtOk, hi, stmt_ok s1 h1 hs1, stmt_ok s3 h3 hs3, stmt_ok s4 h4 hs4]
  | Sreturn r =>
      cases r with
      | none => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
      | some e =>
          simp only [sOk, Bool.and_eq_true] at H
          simp only [transl_stmt] at h
          obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, -⟩ := pure_inv h
          cases hv
          obtain ⟨hse, hae, hta⟩ := expression_ok h1 H.1
          simp [stmtOk, hse tyret, hae, hta, H.2]
  | Sswitch e ls =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨he, hsw⟩, hls⟩ := H
      simp only [transl_stmt] at h
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨tls, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      obtain ⟨hse, hae, hta⟩ := expression_ok h1 he
      simp [stmtOk, hse tyret, hae, hta, hsw, lblstmt_ok ls h2 hls]
  | Slabel lbl s1 =>
      simp only [sOk] at H
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      simp only [stmtOk]
      exact stmt_ok s1 h1 H
termination_by sizeOf s

theorem lblstmt_ok {tyret} (ls : Csyntax.labeled_statements) {g g' tls hb}
    (h : transl_lblstmt ce ls g = .Res tls g' hb) (H : lsOk ce tyret ls = true) :
    lblOk ce tyret tls = true := by
  cases ls with
  | LSnil => obtain ⟨hv, -⟩ := ret_inv h; cases hv; rfl
  | LScons c s ls =>
      simp only [lsOk, Bool.and_eq_true] at H
      simp only [transl_lblstmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, -⟩ := pure_inv h
      cases hv
      simp only [lblOk, Bool.and_eq_true]
      exact ⟨stmt_ok s h1 H.1, lblstmt_ok ls h2 H.2⟩
termination_by sizeOf ls
end

theorem transl_function_ok {ctx f f'} (h : functionOk ce f = true)
    (e : SimplExpr.transl_function ctx ce f = .OK f') : ClightOk.functionOk ce f' = true := by
  simp only [functionOk, Bool.and_eq_true] at h
  unfold SimplExpr.transl_function at e
  split at e
  · cases e
  · rename_i tbody g _ hb
    cases e
    simp only [ClightOk.functionOk, Bool.and_eq_true]
    exact ⟨⟨stmt_ok _ hb h.1.1, h.1.2⟩, h.2⟩

theorem programOk_iff {p : Csyntax.program} :
    programOk p = true ↔ ∀ i f, (i, Common.AST.globdef.Gfun f) ∈ p.prog_defs →
      fundefOk p.prog_comp_env f = true := by
  simp only [programOk, List.all_eq_true]
  constructor
  · intro h i f hm; simpa using h _ hm
  · intro h d hm
    rcases d with ⟨i, g⟩
    cases g with
    | Gfun f => exact h i f hm
    | Gvar => rfl

/-- SimplExpr carries the CompCert C checker to the Clight checker. -/
theorem transl_program_ok {ctx} {p : Csyntax.program} {p' : Clight.program}
    (h : programOk p = true) (e : SimplExpr.transl_program ctx p = .OK p') :
    ClightOk.programOk p' = true := by
  unfold SimplExpr.transl_program Common.AST.transform_partial_program
    Common.AST.transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      rw [programOk_iff] at h
      refine clight_programOk_iff.mpr ?_
      intro i f hm
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i f hm
      have hok := h i fd hin
      cases fd with
      | Internal g =>
          simp only [SimplExpr.transl_fundef] at hfd
          split at hfd
          · rename_i g' hg
            cases hfd
            exact transl_function_ok hok hg
          · cases hfd
      | External =>
          simp only [SimplExpr.transl_fundef] at hfd
          cases hfd
          exact hok

end Sound

end CompCert4Lean.Cfrontend.CsyntaxOk
