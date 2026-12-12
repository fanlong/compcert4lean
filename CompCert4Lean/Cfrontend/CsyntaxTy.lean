import CompCert4Lean.Cfrontend.CsyntaxOk
import CompCert4Lean.Cfrontend.SimplLocalsTy
import CompCert4Lean.Cfrontend.FrontendFresh

/-!
# A CompCert C typing check carried by SimplExpr to the SimplLocals input check

`CsyntaxTy.programTy` is an executable typing check on CompCert C programs.
For each construct it asks the conditions of `ClightTy` on the Clight code
SimplExpr emits for it, stated on the CompCert C types: operator and cast
operand and result types, call and builtin signatures, the types of the
temporaries of `&&`, `||`, `?:`, assignments and increments, and variables
used at the Cminor type of their declaration. Casts and the results of
conditionals and calls are only checked where their value is used.

`transl_program_ty` proves that SimplExpr output passes
`SimplLocalsTy.ProgramPre` when the input passes `CsyntaxOk.programOk` and
`programTy`, and the temporaries SimplExpr generates are fresh (distinct and
disjoint from the parameters and variables); `transl_program_tempsFresh`
establishes that under `FrontendFresh.FreshIdents`. `cminor_type_function`
composes the chain to Cminor `type_function` from those source checks.
The check also asks that switch case labels lie in `[0, 2^32)` (or `[0, 2^64)`
for a `long` scrutinee); the passes copy labels, so `cminor_switch_keys`
concludes the same of every Cminor switch table.
-/

namespace CompCert4Lean.Cfrontend.CsyntaxTy

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Cop
open CompCert4Lean.Cfrontend.ClightOk
open CompCert4Lean.Cfrontend.ClightTy
open CompCert4Lean.Cfrontend.SimplLocalsTy
open CompCert4Lean.Cfrontend.CsyntaxOk
open CompCert4Lean.Cfrontend.SimplExpr

/-! ## The check -/

def calleeRes : type → type
  | .Tfunction _ r _ | .Tpointer (.Tfunction _ r _) _ => r
  | _ => .Tvoid

/-- The argument conversions of a call are well typed. -/
def castsTy : List type → List type → Bool
  | [], _ => true
  | a :: as, t :: ts => castTy a t && castsTy as ts
  | a :: as, [] => castTy a (default_argument_conversion a) && castsTy as []

/-- The Cminor types of the converted arguments. -/
def argTysT : List type → List type → List typ
  | [], _ => []
  | _ :: as, t :: ts => T t :: argTysT as ts
  | a :: as, [] => T (default_argument_conversion a) :: argTysT as []

def valTy : Common.Values.val → type → Bool
  | .Vint _, ty => tEq (T ty) .Tint
  | .Vfloat _, ty => tEq (T ty) .Tfloat
  | .Vsingle _, ty => tEq (T ty) .Tsingle
  | .Vlong _, ty => tEq (T ty) .Tlong
  | _, _ => true

/-- The value of an assignment, as SimplExpr rebuilds it from the temporary. -/
def assignValueTy (ce : composite_env) (ty : type) (bf : bitfield) : Bool :=
  exprTy ce (fun _ => T ty) (make_assign_value bf (.Etempvar xH ty))

section Check

variable (ce : composite_env) (vty : ident → type → Bool)

mutual
  /-- `e` is well typed; `v` when its value is used. -/
  def rTy (v : Bool) : cexpr → Bool
    | .Eval w ty => valTy w ty
    | .Esizeof _ ty | .Ealignof _ ty => tEq (T ty) .Tlong
    | .Evalof l _ => lTy l
    | .Eaddrof l ty => lTy l && tEq (T ty) Tptr
    | .Eunop op r ty => rTy true r && unopTy op (ctypeof r) == some (T ty)
    | .Ebinop op r1 r2 ty =>
        rTy true r1 && rTy true r2 && binopTy op (ctypeof r1) (ctypeof r2) == some (T ty)
    | .Ecast r ty => rTy v r && (!v || castTy (ctypeof r) ty)
    | .Eseqand r1 r2 ty | .Eseqor r1 r2 ty =>
        rTy true r1 && rTy v r2 && boolTy (ctypeof r1) &&
          (!v || tEq (T ty) .Tint && castTy (ctypeof r2) type_bool)
    | .Econdition r1 r2 r3 ty =>
        rTy true r1 && rTy v r2 && rTy v r3 && boolTy (ctypeof r1) &&
          (!v || castTy (ctypeof r2) ty && castTy (ctypeof r3) ty)
    | .Eassign l r _ =>
        lTy l && rTy true r && castTy (ctypeof r) (ctypeof l) &&
          castTy (ctypeof l) (ctypeof l) && assignValueTy ce (ctypeof l) (csBf ce l)
    | .Eassignop op l r tyres _ =>
        lTy l && rTy true r && binopTy op (ctypeof l) (ctypeof r) == some (T tyres) &&
          castTy tyres (ctypeof l) && castTy (ctypeof l) (ctypeof l) &&
          assignValueTy ce (ctypeof l) (csBf ce l)
    | .Epostincr id l _ =>
        lTy l &&
          binopTy (incrOp id) (ctypeof l) type_int32s == some (T (incrdecr_type (ctypeof l))) &&
          castTy (incrdecr_type (ctypeof l)) (ctypeof l)
    | .Ecomma r1 r2 _ => rTy false r1 && rTy v r2
    | .Ecall r1 rl ty =>
        rTy true r1 && rlTy rl && castsTy (typesOf rl) (calleeArgs (ctypeof r1)) &&
          (!v || tEq (T ty) (proj_xtype (rettype_of_type (calleeRes (ctypeof r1)))))
    | .Ebuiltin ef tyargs rl ty =>
        rlTy rl && castsTy (typesOf rl) tyargs &&
          (ef_sig ef).sig_args.map proj_xtype == argTysT (typesOf rl) tyargs &&
          (!v || tEq (T ty) (proj_xtype (ef_sig ef).sig_res))
    | .Evar _ _ | .Efield _ _ _ | .Ederef _ _ | .Eloc _ _ _ _ | .Eparen _ _ _ => true

  /-- `l` is a well-typed lvalue. -/
  def lTy : cexpr → Bool
    | .Evar x ty => vty x ty
    | .Ederef r _ => rTy true r && tEq (T (ctypeof r)) Tptr
    | .Efield r f ty => rTy true r && tEq (T (ctypeof r)) Tptr && bfTy ce (ctypeof r) f ty
    | _ => true

  def rlTy : cexprlist → Bool
    | .Enil => true
    | .Econs r rl => rTy true r && rlTy rl
end

/-- Every case label of a CompCert C switch body lies in `[0, m)`
(`ClightTy.lblKeys`). -/
def lsKeys (m : Z) : Csyntax.labeled_statements → Bool
  | .LSnil => true
  | .LScons c _ ls => keyOk m c && lsKeys m ls

mutual
  def sTy (tyret : type) : Csyntax.statement → Bool
    | .Sdo e => rTy ce vty false e
    | .Ssequence s1 s2 => sTy tyret s1 && sTy tyret s2
    | .Sifthenelse e s1 s2 =>
        rTy ce vty true e && boolTy (ctypeof e) && sTy tyret s1 && sTy tyret s2
    | .Swhile e s | .Sdowhile e s => rTy ce vty true e && boolTy (ctypeof e) && sTy tyret s
    | .Sfor s1 e s3 s4 =>
        sTy tyret s1 && rTy ce vty true e && boolTy (ctypeof e) && sTy tyret s3 &&
          sTy tyret s4
    | .Sreturn (some e) =>
        rTy ce vty true e && castTy (ctypeof e) tyret &&
          tEq (T tyret) (proj_xtype (rettype_of_type tyret))
    | .Sswitch e ls =>
        rTy ce vty true e && lsTy tyret ls && lsKeys (modOf (swLong (ctypeof e))) ls
    | .Slabel _ s => sTy tyret s
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true

  def lsTy (tyret : type) : Csyntax.labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s ls => sTy tyret s && lsTy tyret ls
end

end Check

/-- A declared variable is used at the Cminor type of its first declaration. -/
def localTyC (f : Csyntax.function) (x : ident) (ty : type) : Bool :=
  !(decide (x ∈ names (f.fn_params ++ f.fn_vars))) ||
    tEq (lookupTy (f.fn_params ++ f.fn_vars) x) (T ty)

def functionTy (ce : composite_env) (f : Csyntax.function) : Bool :=
  sTy ce (localTyC f) f.fn_return f.fn_body &&
    f.fn_params.all (fun p => tEq (lookupTy f.fn_params p.1) (T p.2) && castTy p.2 p.2)

/-- The CompCert C typing check. -/
def programTy (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => functionTy p.prog_comp_env f
    | _ => true

/-! ## Soundness -/

@[simp] theorem ty_Ecast (a : Clight.expr) (t) : Clight.typeof (.Ecast a t) = t := rfl
@[simp] theorem ty_Etempvar (x : ident) (t) : Clight.typeof (.Etempvar x t) = t := rfl
@[simp] theorem ty_Ebinop (op) (a b : Clight.expr) (t) : Clight.typeof (.Ebinop op a b t) = t := rfl
@[simp] theorem ty_Eunop (op) (a : Clight.expr) (t) : Clight.typeof (.Eunop op a t) = t := rfl
@[simp] theorem ty_Econst_int (n) (t) : Clight.typeof (.Econst_int n t) = t := rfl
@[simp] theorem ty_Eaddrof (a : Clight.expr) (t) : Clight.typeof (.Eaddrof a t) = t := rfl

@[simp] theorem T_ptr (t : type) (a) : T (Tpointer t a) = Tptr := rfl
@[simp] theorem proj_Xptr : proj_xtype Xptr = Tptr := rfl
@[simp] theorem T_int32s : T type_int32s = .Tint := rfl
@[simp] theorem T_bool : T type_bool = .Tint := rfl


section Sound

set_option linter.unusedSectionVars false

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

section Defs

variable (ce : composite_env) (te : ident → typ) (vty : ident → type → Bool)
  (tty : ident → Bool)

/-- The temporaries generated so far have the types `te` gives them. -/
def Agree (g : generator) : Prop := ∀ p ∈ g.gen_trail, te p.1 = T p.2 ∧ tty p.1 = true

def Good (s : Clight.statement) : Prop :=
  ∀ tyret, stmtTy ce te tyret s = true ∧ stmtVars vty tty s = true

def StTy (sl : List Clight.statement) : Prop := ∀ s ∈ sl, Good ce te vty tty s

def RTy (a : Clight.expr) : Prop := exprTy ce te a = true ∧ exprVars vty tty a = true

def LTy (a : Clight.expr) : Prop :=
  lvTy ce te a = true ∧ bfOkTy ce a = true ∧ exprVars vty tty a = true

def SdTy : set_destination → type → Prop
  | .SDbase tycast ty tmp, t =>
      castTy t tycast = true ∧ te tmp = T tycast ∧ te tmp = T ty ∧ tty tmp = true
  | .SDcons tycast ty tmp sd, t =>
      (castTy t tycast = true ∧ te tmp = T tycast ∧ te tmp = T ty ∧ tty tmp = true) ∧
        SdTy sd ty

def DstTy : destination → type → Prop
  | .For_set sd, t => SdTy te tty sd t
  | _, _ => True

end Defs

/-- The trail has distinct names, all below the counter. -/
def InvT (g : generator) : Prop :=
  (names g.gen_trail).Nodup ∧
    ∀ p ∈ g.gen_trail, Foundation.Numbers.Rocq.Coq.posToNat p.1 <
      Foundation.Numbers.Rocq.Coq.posToNat g.gen_next

/-- `g'` keeps the trail of `g`, and keeps its names distinct. -/
def Sub (g g' : generator) : Prop :=
  (∀ p ∈ g.gen_trail, p ∈ g'.gen_trail) ∧ (InvT g → InvT g')

def isVal : destination → Bool
  | .For_effects => false
  | _ => true

variable {ce : composite_env} {te : ident → typ} {vty : ident → type → Bool}
  {tty : ident → Bool}

theorem Sub.refl (g : generator) : Sub g g := ⟨fun _ h => h, id⟩

theorem Sub.trans {g1 g2 g3 : generator} (h1 : Sub g1 g2) (h2 : Sub g2 g3) : Sub g1 g3 :=
  ⟨fun p hp => h2.1 p (h1.1 p hp), fun h => h2.2 (h1.2 h)⟩

theorem Agree.mono {g g' : generator} (h : Agree te tty g') (hs : Sub g g') : Agree te tty g :=
  fun p hp => h p (hs.1 p hp)

theorem gensym_inv {ty g g' t hb} (h : gensym ty g = .Res t g' hb) :
    Sub g g' ∧ (t, ty) ∈ g'.gen_trail := by
  obtain ⟨-, hlt, -⟩ := FrontendFresh.gensym_res h
  simp only [gensym] at h
  cases h
  refine ⟨⟨fun p hp => List.mem_cons_of_mem _ hp, fun ⟨hn, hb⟩ => ⟨?_, ?_⟩⟩, List.mem_cons_self⟩
  · simp only [names, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hn⟩
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    have := hb q hq
    rw [he] at this
    exact Nat.lt_irrefl _ this
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hlt
    · exact Nat.lt_trans (hb q hq) hlt

theorem agree_mem {g : generator} {t ty} (h : Agree te tty g) (hm : (t, ty) ∈ g.gen_trail) :
    te t = T ty ∧ tty t = true := h _ hm

theorem sd_head {sd t} (h : SdTy te tty sd t) :
    te (sd_temp sd) = T (sd_head_type sd) ∧ tty (sd_temp sd) = true := by
  cases sd with
  | SDbase => exact ⟨h.2.2.1, h.2.2.2⟩
  | SDcons => exact ⟨h.1.2.2.1, h.1.2.2.2⟩

theorem temp_for_sd_cases (ty : type) (sd : set_destination) :
    (temp_for_sd ty sd = ret (sd_temp sd) ∧ ty = sd_head_type sd) ∨
      temp_for_sd ty sd = gensym ty := by
  unfold temp_for_sd
  split
  · rename_i heq
    have heq' : Lib.Coqlib.proj_sumbool (type_eq ty (sd_head_type sd)) = true := heq
    refine .inl ⟨rfl, ?_⟩
    revert heq'
    cases type_eq ty (sd_head_type sd) <;> simp [Lib.Coqlib.proj_sumbool] <;> assumption
  · exact .inr rfl

theorem temp_ty {ty sd g g' t hb} (h : temp_for_sd ty sd g = .Res t g' hb) :
    Sub g g' ∧ ∀ g'', Sub g' g'' → Agree te tty g'' → SdTy te tty sd ty →
      te t = T ty ∧ tty t = true := by
  rcases temp_for_sd_cases ty sd with ⟨hc, hty⟩ | hc <;> rw [hc] at h
  · obtain ⟨rfl, rfl⟩ := ret_inv h
    refine ⟨Sub.refl _, fun _ _ _ hs => ?_⟩
    rw [hty]; exact sd_head hs
  · obtain ⟨h1, h2⟩ := gensym_inv h
    exact ⟨h1, fun _ hs hag _ => agree_mem hag (hs.1 _ h2)⟩

theorem bfa_cases (a : Clight.expr) :
    (∃ bf, is_bitfield_access ce a = ret bf) ∨ ∃ m, is_bitfield_access ce a = error m := by
  unfold is_bitfield_access
  split
  · split
    all_goals first
      | exact .inr ⟨_, rfl⟩
      | (unfold is_bitfield_access_aux
         split
         · exact .inr ⟨_, rfl⟩
         · split
           · exact .inl ⟨_, rfl⟩
           · exact .inr ⟨_, rfl⟩)
  · exact .inl ⟨_, rfl⟩

theorem bfa_sub {a bf g g' hb} (h : is_bitfield_access ce a g = .Res bf g' hb) : Sub g g' := by
  rcases bfa_cases (ce := ce) a with ⟨bf', he⟩ | ⟨m, he⟩ <;> rw [he] at h
  · obtain ⟨-, rfl⟩ := ret_inv h; exact Sub.refl _
  · cases h

theorem StTy_append {sl1 sl2} (h1 : StTy ce te vty tty sl1) (h2 : StTy ce te vty tty sl2) :
    StTy ce te vty tty (sl1 ++ sl2) := by
  intro s hs; rcases List.mem_append.mp hs with h | h
  · exact h1 s h
  · exact h2 s h

theorem StTy_nil : StTy ce te vty tty [] := by intro s hs; cases hs

theorem StTy_cons {s sl} (h : Good ce te vty tty s) (hl : StTy ce te vty tty sl) :
    StTy ce te vty tty (s :: sl) := by
  intro s' hs; rcases List.mem_cons.mp hs with rfl | h'
  · exact h
  · exact hl s' h'

theorem StTy_single {s} (h : Good ce te vty tty s) : StTy ce te vty tty [s] :=
  StTy_cons h StTy_nil

theorem makeseq_rec_ty : ∀ (s : Clight.statement) sl, Good ce te vty tty s →
    StTy ce te vty tty sl → Good ce te vty tty (makeseq_rec s sl)
  | s, [], h, _ => h
  | s, s' :: rest, h, hl => by
      simp only [makeseq_rec]
      apply makeseq_rec_ty
      · intro tyret
        have h1 := h tyret
        have h2 := hl s' List.mem_cons_self tyret
        simp only [stmtTy, stmtVars, Bool.and_eq_true]
        exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩
      · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)

theorem makeseq_ty {sl} (h : StTy ce te vty tty sl) : Good ce te vty tty (makeseq sl) :=
  makeseq_rec_ty _ _ (fun _ => ⟨rfl, rfl⟩) h

theorem makeif_ty {a s1 s2} (ha : RTy ce te vty tty a) (hb : boolTy (Clight.typeof a) = true)
    (h1 : Good ce te vty tty s1) (h2 : Good ce te vty tty s2) :
    Good ce te vty tty (makeif a s1 s2) := by
  have hif : Good ce te vty tty (.Sifthenelse a s1 s2) := by
    intro tyret
    simp [stmtTy, stmtVars, ha.1, ha.2, hb, (h1 tyret).1, (h1 tyret).2, (h2 tyret).1,
      (h2 tyret).2]
  unfold makeif
  split
  · split
    · split
      · exact h1
      · exact h2
    · exact hif
  · exact hif

theorem do_set_ty {sd a} (ha : RTy ce te vty tty a) (hs : SdTy te tty sd (Clight.typeof a)) :
    StTy ce te vty tty (do_set sd a) := by
  induction sd generalizing a with
  | SDbase tycast ty tmp =>
      obtain ⟨hc, h1, -, -⟩ := hs
      exact StTy_single fun _ => by
        simp [stmtTy, stmtVars, exprTy, exprVars, ha.1, ha.2, hc, h1]
  | SDcons tycast ty tmp sd ih =>
      obtain ⟨⟨hc, h1, h2, ht⟩, hs⟩ := hs
      exact StTy_cons (fun _ => by
          simp [stmtTy, stmtVars, exprTy, exprVars, ha.1, ha.2, hc, h1])
        (ih (a := .Etempvar tmp ty) ⟨by simp [exprTy, h2], by simp [exprVars, ht]⟩ hs)

theorem finish_ty {dst sl a t} (hsl : StTy ce te vty tty sl) (ha : RTy ce te vty tty a)
    (ht : Clight.typeof a = t) (hd : DstTy te tty dst t) :
    StTy ce te vty tty (finish dst sl a).1 := by
  cases dst with
  | For_val | For_effects => exact hsl
  | For_set sd =>
      subst ht
      exact StTy_append hsl (do_set_ty ha hd)

theorem exprTy_lv {a} (h : lvOk ce a = true) :
    exprTy ce te a = (lvTy ce te a && bfOkTy ce a) := by
  cases a <;> simp_all [lvOk, lvBf, exprTy, lvTy, bfOkTy]

theorem RTy_of_lv {a} (h : lvOk ce a = true) (hL : LTy ce te vty tty a) :
    RTy ce te vty tty a := by
  refine ⟨?_, hL.2.2⟩
  rw [exprTy_lv h, hL.1, hL.2.1]; rfl

theorem Ederef'_ty {a ty} (ha : RTy ce te vty tty a) (hp : T (Clight.typeof a) = Tptr) :
    LTy ce te vty tty (Ederef' a ty) := by
  have hd : LTy ce te vty tty (.Ederef a ty) :=
    ⟨by simp [lvTy, ha.1, hp], rfl, by simpa [exprVars] using ha.2⟩
  unfold Ederef'
  split
  · split
    · obtain ⟨h1, h2⟩ := ha
      rw [exprTy_addrof] at h1
      simp only [Bool.and_eq_true] at h1
      exact ⟨h1.1.2, h1.2, by simpa [exprVars] using h2⟩
    · exact hd
  · exact hd

theorem Eaddrof'_ty {a ty} (hL : LTy ce te vty tty a) (hp : T ty = Tptr) :
    RTy ce te vty tty (Eaddrof' a ty) := by
  have hd : RTy ce te vty tty (.Eaddrof a ty) := by
    refine ⟨?_, by simpa [exprVars] using hL.2.2⟩
    rw [exprTy_addrof]; simp [hp, hL.1, hL.2.1]
  unfold Eaddrof'
  split
  · split
    · obtain ⟨h1, -, h3⟩ := hL
      simp only [lvTy, Bool.and_eq_true] at h1
      exact ⟨h1.1, by simpa [exprVars] using h3⟩
    · exact hd
  · exact hd

theorem volatile_chunk {ty bf chunk} (h : chunk_for_volatile_type ty bf = some chunk) :
    access_mode ty = .By_value chunk := by
  unfold chunk_for_volatile_type at h
  split at h
  · split at h
    · rename_i c hc
      split at h
      · cases h; exact hc
      · cases h
    · cases h
  · cases h

theorem castTy_ptr (t : type) : castTy (Tpointer t noattr) (Tpointer t noattr) = true := rfl

theorem proj_chunk (c : memory_chunk) : proj_xtype (xtype_of_chunk c) = type_of_chunk c := by
  cases c <;> rfl

theorem make_set_ty {bf t a} (hl : lvOk ce a = true) (hL : LTy ce te vty tty a)
    (hte : te t = T (Clight.typeof a)) : Good ce te vty tty (make_set bf t a) := by
  intro tyret
  have hr := RTy_of_lv hl hL
  unfold make_set
  split
  · simp [stmtTy, stmtVars, hr.1, hr.2, hte]
  · rename_i chunk hc
    have hm := access_mode_value (volatile_chunk hc)
    obtain ⟨h1, h2, h3⟩ := hL
    simp [stmtTy, stmtVars, argsTy, argTys, exprTy_addrof, exprVars, h1, h2, h3, castTy_ptr,
      ef_sig, optTyB, hte, ← hm, proj_chunk]

theorem make_assign_ty {bf a r} (hL : LTy ce te vty tty a) (hr : RTy ce te vty tty r)
    (hc : castTy (Clight.typeof r) (Clight.typeof a) = true) :
    Good ce te vty tty (make_assign bf a r) := by
  intro tyret
  obtain ⟨h1, h2, h3⟩ := hL
  unfold make_assign
  split
  · simp [stmtTy, stmtVars, h1, h2, h3, hr.1, hr.2, hc]
  · rename_i chunk hch
    have hm := access_mode_value (volatile_chunk hch)
    simp [stmtTy, stmtVars, argsTy, argTys, exprTy_addrof, exprVars, h1, h2, h3, hr.1, hr.2,
      hc, castTy_ptr, ef_sig, optTyB, ← hm, proj_chunk]

theorem assignValue_ty {ty bf t} (h : assignValueTy ce ty bf = true) (hte : te t = T ty)
    (htt : tty t = true) : RTy ce te vty tty (make_assign_value bf (.Etempvar t ty)) := by
  unfold assignValueTy at h
  cases bf with
  | Full => exact ⟨by simp [make_assign_value, exprTy, hte], by simp [make_assign_value, exprVars, htt]⟩
  | Bits sz sg pos w =>
      simp only [make_assign_value, make_normalize] at h ⊢
      cases sz <;> cases sg <;> simp_all [RTy, exprTy, exprVars, Clight.typeof]

theorem incr_ty {id x ty} (hx : RTy ce te vty tty x) (ht : Clight.typeof x = ty)
    (hb : (binopTy (incrOp id) ty type_int32s == some (T (incrdecr_type ty))) = true) :
    RTy ce te vty tty (transl_incrdecr id x ty) ∧
      Clight.typeof (transl_incrdecr id x ty) = incrdecr_type ty := by
  subst ht
  obtain ⟨h1, h2⟩ := hx
  cases id <;> simp_all [RTy, transl_incrdecr, exprTy, exprVars, incrOp]

theorem argsTy_of : ∀ (al : List Clight.expr) ts tl, (∀ x ∈ al, RTy ce te vty tty x) →
    al.map Clight.typeof = ts → castsTy ts tl = true →
    argsTy ce te al tl = true ∧ al.all (exprVars vty tty) = true
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | a :: as, t :: ts, tl, hx, hm, hc => by
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      have ha := hx a List.mem_cons_self
      have hx' : ∀ x ∈ as, RTy ce te vty tty x := fun x h => hx x (List.mem_cons_of_mem _ h)
      cases tl with
      | nil =>
          simp only [castsTy, Bool.and_eq_true] at hc
          have ih := argsTy_of as ts [] hx' hm hc.2
          simp [argsTy, ha.1, ha.2, hc.1, ih.1, ih.2]
      | cons t' tl =>
          simp only [castsTy, Bool.and_eq_true] at hc
          have ih := argsTy_of as ts tl hx' hm hc.2
          simp [argsTy, ha.1, ha.2, hc.1, ih.1, ih.2]
  | _ :: _, [], _, _, hm, _ => by simp at hm

theorem argTys_eq : ∀ (al : List Clight.expr) tl, argTys al tl = argTysT (al.map Clight.typeof) tl
  | [], _ => rfl
  | a :: al, t :: tl => by simp [argTys, argTysT, argTys_eq al tl]
  | a :: al, [] => by simp [argTys, argTysT, argTys_eq al []]

theorem transl_valof_ty {ty a sl a' g g' hb}
    (h : transl_valof ce ty a g = .Res (sl, a') g' hb)
    (hl : lvOk ce a = true) (hty : Clight.typeof a = ty) :
    Sub g g' ∧ (Agree te tty g' → LTy ce te vty tty a →
      StTy ce te vty tty sl ∧ RTy ce te vty tty a') := by
  unfold transl_valof at h
  split at h
  · obtain ⟨t, g1, _, _, ht, h⟩ := bind_inv h
    obtain ⟨bf', g2, _, _, hbfa, h⟩ := bind_inv h
    obtain ⟨hv, rfl⟩ := pure_inv h
    cases hv
    obtain ⟨s1, hm⟩ := gensym_inv ht
    have s2 := bfa_sub hbfa
    refine ⟨s1.trans s2, fun hag hL => ?_⟩
    obtain ⟨hte, htt⟩ := agree_mem hag (s2.1 _ hm)
    exact ⟨StTy_single (make_set_ty hl hL (by rw [hte, hty])),
      by simp [RTy, exprTy, exprVars, hte, htt]⟩
  · obtain ⟨hv, rfl⟩ := ret_inv h
    cases hv
    exact ⟨Sub.refl _, fun _ hL => ⟨StTy_nil, RTy_of_lv hl hL⟩⟩

theorem scall_ty {x a1 al ts} (ha : RTy ce te vty tty a1) (hal : ∀ y ∈ al, RTy ce te vty tty y)
    (htl : al.map Clight.typeof = ts) (hc : castsTy ts (calleeArgs (Clight.typeof a1)) = true)
    (hx : ∀ t, x = some t →
      te t = proj_xtype (rettype_of_type (calleeRes (Clight.typeof a1)))) :
    Good ce te vty tty (.Scall x a1 al) := by
  intro tyret
  obtain ⟨h1, h2⟩ := argsTy_of al ts _ hal htl hc
  refine ⟨?_, by simp [stmtVars, ha.2, h2]⟩
  simp only [stmtTy, ha.1, Bool.true_and]
  split
  all_goals
    rename_i heq
    simp only [heq, calleeArgs, calleeRes] at h1 hx
    first
      | rfl
      | (cases x with
         | none => simp [h1, optTyB]
         | some t => simp [h1, optTyB, hx t rfl])

theorem sbuiltin_ty {x ef tyargs al ts} (hal : ∀ y ∈ al, RTy ce te vty tty y)
    (htl : al.map Clight.typeof = ts) (hc : castsTy ts tyargs = true)
    (hs : ((ef_sig ef).sig_args.map proj_xtype == argTysT ts tyargs) = true)
    (hx : ∀ t, x = some t → te t = proj_xtype (ef_sig ef).sig_res) :
    Good ce te vty tty (.Sbuiltin x ef tyargs al) := by
  intro tyret
  obtain ⟨h1, h2⟩ := argsTy_of al ts _ hal htl hc
  have h3 : ((ef_sig ef).sig_args.map proj_xtype == argTys al tyargs) = true := by
    rw [argTys_eq, htl]; exact hs
  cases x with
  | none => simp [stmtTy, stmtVars, h1, h2, h3, optTyB]
  | some t => simp [stmtTy, stmtVars, h1, h2, h3, optTyB, hx t rfl]

/-- What translating `e` towards `dst` produces, once the temporaries agree with `te`. -/
def PostTy (ce : composite_env) (te : ident → typ) (vty : ident → type → Bool)
    (tty : ident → Bool) (e : cexpr) (dst : destination) (sl : List Clight.statement)
    (a : Clight.expr) : Prop :=
  DstTy te tty dst (ctypeof e) → StTy ce te vty tty sl ∧ (dst = .For_val →
    (rOk ce e = true → RTy ce te vty tty a) ∧ (lOk ce e = true → LTy ce te vty tty a))

set_option hygiene false in
local macro "rv" : tactic => `(tactic|
  (rcases ‹(_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)› with ⟨hr, hd, hy⟩ | ⟨hl, _, _⟩
   rotate_left
   · simp [lOk] at hl))

set_option hygiene false in
local macro "lv" : tactic => `(tactic|
  (rcases ‹(_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)› with ⟨hr, _, _⟩ | ⟨hl, rfl, hy⟩
   · simp [rOk] at hr))

set_option hygiene false in
local macro "notl" : tactic => `(tactic| (intro hl'; simp [lOk] at hl'))
set_option hygiene false in
local macro "notr" : tactic => `(tactic| (intro hr'; simp [rOk] at hr'))

theorem tmp_RTy {t ty} (hte : te t = T ty) (htt : tty t = true) :
    RTy ce te vty tty (.Etempvar t ty) := ⟨by simp [exprTy, hte], by simp [exprVars, htt]⟩

set_option maxHeartbeats 8000000 in
mutual
theorem expr_ty (e : cexpr) (dst : destination) {g g' : generator} {sl a hb}
    (h : transl_expr ce dst e g = .Res (sl, a) g' hb)
    (H : (rOk ce e = true ∧ DstOk dst (ctypeof e) ∧ rTy ce vty (isVal dst) e = true) ∨
      (lOk ce e = true ∧ dst = .For_val ∧ lTy ce vty e = true)) :
    Sub g g' ∧ (Agree te tty g' → PostTy ce te vty tty e dst sl a) := by
  cases e with
  | Eloc => rv; simp [rOk] at hr
  | Eparen => rv; simp [rOk] at hr
  | Evar x ty =>
      lv
      simp only [transl_expr, ret, finish] at h
      cases h
      exact ⟨Sub.refl _, fun _ _ => ⟨StTy_nil, fun _ => ⟨by notr, fun _ =>
        ⟨rfl, rfl, by simpa [exprVars, lTy] using hy⟩⟩⟩⟩
  | Ederef r ty =>
      lv
      simp only [lOk] at hl
      simp only [lTy, Bool.and_eq_true, tEq_iff] at hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      simp only [finish, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨-, hty⟩ := ((expr_ok r .For_val h1 (.inl ⟨hl, trivial⟩)).2 rfl).1 hl
      have ih := expr_ty r .For_val h1 (.inl ⟨hl, trivial, hy.1⟩)
      refine ⟨ih.1, fun hag _ => ?_⟩
      have ih2 := ih.2 hag trivial
      exact ⟨ih2.1, fun _ => ⟨by notr, fun _ =>
        Ederef'_ty ((ih2.2 rfl).1 hl) (by rw [hty]; exact hy.2)⟩⟩
  | Efield r f ty =>
      lv
      simp only [lOk, Bool.and_eq_true] at hl
      simp only [lTy, Bool.and_eq_true, tEq_iff] at hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      simp only [finish, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨-, hty⟩ := ((expr_ok r .For_val h1 (.inl ⟨hl.1, trivial⟩)).2 rfl).1 hl.1
      have ih := expr_ty r .For_val h1 (.inl ⟨hl.1, trivial, hy.1.1⟩)
      refine ⟨ih.1, fun hag _ => ?_⟩
      have ih2 := ih.2 hag trivial
      have ra := (ih2.2 rfl).1 hl.1
      exact ⟨ih2.1, fun _ => ⟨by notr, fun _ =>
        ⟨by simp [lvTy, ra.1, hty, hy.1.2], by simp [bfOkTy, hty, hy.2],
          by simpa [exprVars] using ra.2⟩⟩⟩
  | Eval v ty =>
      rv
      cases v <;> simp only [transl_expr] at h <;> try cases h
      all_goals
        obtain ⟨hv, rfl⟩ := ret_inv h
        obtain ⟨rfl, rfl⟩ := finish_inv hv
        refine ⟨Sub.refl _, fun _ hdt =>
          ⟨finish_ty StTy_nil ⟨?_, rfl⟩ rfl hdt, fun _ => ⟨fun _ => ⟨?_, rfl⟩, by notl⟩⟩⟩ <;>
        simpa [exprTy, rTy, valTy] using hy
  | Esizeof t ty =>
      rv
      simp only [transl_expr] at h
      obtain ⟨hv, rfl⟩ := ret_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      refine ⟨Sub.refl _, fun _ hdt => ?_⟩
      have ra : RTy ce te vty tty (.Esizeof t ty) := ⟨by simpa [exprTy, rTy] using hy, rfl⟩
      exact ⟨finish_ty StTy_nil ra rfl hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Ealignof t ty =>
      rv
      simp only [transl_expr] at h
      obtain ⟨hv, rfl⟩ := ret_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      refine ⟨Sub.refl _, fun _ hdt => ?_⟩
      have ra : RTy ce te vty tty (.Ealignof t ty) := ⟨by simpa [exprTy, rTy] using hy, rfl⟩
      exact ⟨finish_ty StTy_nil ra rfl hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Evalof l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hl, hty⟩, hload⟩ := hr
      have hty := tyEq_eq hty
      simp only [rTy] at hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      obtain ⟨hlv, hbf, htya⟩ := ((expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)).2 rfl).2 hl
      obtain ⟨-, -, hty2⟩ := transl_valof_ok h2 hlv hbf htya hload
      have ih := expr_ty l .For_val h1 (.inr ⟨hl, rfl, hy⟩)
      have v2 := transl_valof_ty (te := te) (vty := vty) (tty := tty) h2 hlv htya
      refine ⟨ih.1.trans v2.1, fun hag hdt => ?_⟩
      have ih2 := ih.2 (hag.mono v2.1) trivial
      obtain ⟨hs2, ra⟩ := v2.2 hag ((ih2.2 rfl).2 hl)
      exact ⟨finish_ty (StTy_append ih2.1 hs2) ra (hty2.trans hty.symm) hdt,
        fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Eaddrof l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      simp only [rTy, Bool.and_eq_true, tEq_iff] at hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ty l .For_val h1 (.inr ⟨hr.1, rfl, hy.1⟩)
      obtain ⟨hlv, hbf, _⟩ := ((expr_ok l .For_val h1 (.inr ⟨hr.1, rfl⟩)).2 rfl).2 hr.1
      have hbf' : lvBf ce a1 = some .Full := by
        rw [hbf]; revert hr; cases csBf ce l <;> simp [isFull]
      have hta := (Eaddrof'_ok (ty := ty) hlv hbf').2
      refine ⟨ih.1, fun hag hdt => ?_⟩
      have ih2 := ih.2 hag trivial
      have ra := Eaddrof'_ty (ty := ty) ((ih2.2 rfl).2 hr.1) hy.2
      exact ⟨finish_ty ih2.1 ra hta hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Eunop op r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      simp only [rTy, Bool.and_eq_true, beq_iff_eq] at hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      obtain ⟨-, ht1⟩ := ((expr_ok r .For_val h1 (.inl ⟨hr.1, trivial⟩)).2 rfl).1 hr.1
      have ih := expr_ty r .For_val h1 (.inl ⟨hr.1, trivial, hy.1⟩)
      refine ⟨ih.1, fun hag hdt => ?_⟩
      have ih2 := ih.2 hag trivial
      have ra1 := (ih2.2 rfl).1 hr.1
      have ra : RTy ce te vty tty (.Eunop op a1 ty) :=
        ⟨by simp [exprTy, ra1.1, ht1, hy.2], by simpa [exprVars] using ra1.2⟩
      exact ⟨finish_ty ih2.1 ra rfl hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Ebinop op r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hop⟩ := hr
      simp only [rTy, Bool.and_eq_true, beq_iff_eq] at hy
      obtain ⟨⟨hy1, hy2⟩, hyo⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      obtain ⟨-, ht1⟩ := ((expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)).2 rfl).1 hr1
      obtain ⟨-, ht2⟩ := ((expr_ok r2 .For_val h2 (.inl ⟨hr2, trivial⟩)).2 rfl).1 hr2
      have ih1 := expr_ty r1 .For_val h1 (.inl ⟨hr1, trivial, hy1⟩)
      have ih2 := expr_ty r2 .For_val h2 (.inl ⟨hr2, trivial, hy2⟩)
      refine ⟨ih1.1.trans ih2.1, fun hag hdt => ?_⟩
      have p1 := ih1.2 (hag.mono ih2.1) trivial
      have p2 := ih2.2 hag trivial
      have ra1 := (p1.2 rfl).1 hr1
      have ra2 := (p2.2 rfl).1 hr2
      have ra : RTy ce te vty tty (.Ebinop op a1 a2 ty) :=
        ⟨by simp [exprTy, ra1.1, ra2.1, ht1, ht2, hyo],
          by simp [exprVars, ra1.2, ra2.2]⟩
      exact ⟨finish_ty (StTy_append p1.1 p2.1) ra rfl hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Ecast r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      cases dst with
      | For_effects =>
          simp only [rTy, isVal, Bool.not_false, Bool.true_or, Bool.and_true] at hy
          have ih := expr_ty r .For_effects h (.inl ⟨hr.1, trivial, hy⟩)
          exact ⟨ih.1, fun hag _ => ⟨(ih.2 hag trivial).1, fun h => by cases h⟩⟩
      | For_val | For_set sd =>
          simp only [rTy, isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hy
          simp only [transl_expr] at h
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨-, ht1⟩ := ((expr_ok r .For_val h1 (.inl ⟨hr.1, trivial⟩)).2 rfl).1 hr.1
          have ih := expr_ty r .For_val h1 (.inl ⟨hr.1, trivial, hy.1⟩)
          refine ⟨ih.1, fun hag hdt => ?_⟩
          have ih2 := ih.2 hag trivial
          have ra1 := (ih2.2 rfl).1 hr.1
          have ra : RTy ce te vty tty (.Ecast a1 ty) :=
            ⟨by simp [exprTy, ra1.1, ht1, hy.2], by simpa [exprVars] using ra1.2⟩
          exact ⟨finish_ty ih2.1 ra rfl hdt, fun _ => ⟨fun _ => ra, by notl⟩⟩
  | Eseqand r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hcast⟩ := hr
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨hy1, hy2⟩, hb1⟩, hyv⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨-, ht1⟩ := ((expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)).2 rfl).1 hr1
      have ih1 := expr_ty r1 .For_val h1 (.inl ⟨hr1, trivial, hy1⟩)
      have hb1' : boolTy (Clight.typeof a1) = true := by rw [ht1]; exact hb1
      cases dst with
      | For_val =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true, tEq_iff] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, hcast, hy2⟩)
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun hag _ => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag (ih2.1.1 _ hm)
          have p1 := ih1.2 (hag.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 hag ⟨hyv.2, by rw [hte, hyv.1]; rfl, hte, htt⟩
          refine ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) fun _ => ?_)), fun _ => ⟨fun _ => tmp_RTy hte htt, by notl⟩⟩
          exact ⟨by simp [stmtTy, exprTy, hte, hyv.1], rfl⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, trivial, hy2⟩)
          refine ⟨ih1.1.trans ih2.1, fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono ih2.1) trivial
          have p2 := ih2.2 hag trivial
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) fun _ => ⟨rfl, rfl⟩)), fun h => by cases h⟩
      | For_set sd =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true, tEq_iff] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, htm⟩ := temp_ty (te := te) (tty := tty) hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, ⟨hcast, hd⟩, hy2⟩)
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := htm _ ih2.1 hag hdt
          have p1 := ih1.2 (hag.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 hag ⟨⟨hyv.2, by rw [hte, hyv.1]; rfl, hte, htt⟩, hdt⟩
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) (makeseq_ty (do_set_ty
              ⟨by simp [exprTy, hyv.1], rfl⟩ hdt)))), fun h => by cases h⟩
  | Eseqor r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hcast⟩ := hr
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨hy1, hy2⟩, hb1⟩, hyv⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨-, ht1⟩ := ((expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)).2 rfl).1 hr1
      have ih1 := expr_ty r1 .For_val h1 (.inl ⟨hr1, trivial, hy1⟩)
      have hb1' : boolTy (Clight.typeof a1) = true := by rw [ht1]; exact hb1
      cases dst with
      | For_val =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true, tEq_iff] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, hcast, hy2⟩)
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun hag _ => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag (ih2.1.1 _ hm)
          have p1 := ih1.2 (hag.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 hag ⟨hyv.2, by rw [hte, hyv.1]; rfl, hte, htt⟩
          refine ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (fun _ => ?_) (makeseq_ty p2.1))), fun _ => ⟨fun _ => tmp_RTy hte htt, by notl⟩⟩
          exact ⟨by simp [stmtTy, exprTy, hte, hyv.1], rfl⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, trivial, hy2⟩)
          refine ⟨ih1.1.trans ih2.1, fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono ih2.1) trivial
          have p2 := ih2.2 hag trivial
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (fun _ => ⟨rfl, rfl⟩) (makeseq_ty p2.1))), fun h => by cases h⟩
      | For_set sd =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true, tEq_iff] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, htm⟩ := temp_ty (te := te) (tty := tty) hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, ⟨hcast, hd⟩, hy2⟩)
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := htm _ ih2.1 hag hdt
          have p1 := ih1.2 (hag.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 hag ⟨⟨hyv.2, by rw [hte, hyv.1]; rfl, hte, htt⟩, hdt⟩
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty (do_set_ty ⟨by simp [exprTy, hyv.1], rfl⟩ hdt))
            (makeseq_ty p2.1))), fun h => by cases h⟩
  | Econdition r1 r2 r3 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hc2⟩, hc3⟩ := hr
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨⟨hy1, hy2⟩, hy3⟩, hb1⟩, hyv⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨-, ht1⟩ := ((expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)).2 rfl).1 hr1
      have ih1 := expr_ty r1 .For_val h1 (.inl ⟨hr1, trivial, hy1⟩)
      have hb1' : boolTy (Clight.typeof a1) = true := by rw [ht1]; exact hb1
      cases dst with
      | For_val =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, hc2, hy2⟩)
          have ih3 := expr_ty r3 _ h3 (.inl ⟨hr3, hc3, hy3⟩)
          refine ⟨ih1.1.trans (sg.trans (ih2.1.trans ih3.1)), fun hag _ => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag ((ih2.1.trans ih3.1).1 _ hm)
          have p1 := ih1.2 (hag.mono (sg.trans (ih2.1.trans ih3.1))) trivial
          have p2 := ih2.2 (hag.mono ih3.1) ⟨hyv.1, hte, hte, htt⟩
          have p3 := ih3.2 hag ⟨hyv.2, hte, hte, htt⟩
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) (makeseq_ty p3.1))),
            fun _ => ⟨fun _ => tmp_RTy hte htt, by notl⟩⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, trivial, hy2⟩)
          have ih3 := expr_ty r3 _ h3 (.inl ⟨hr3, trivial, hy3⟩)
          refine ⟨ih1.1.trans (ih2.1.trans ih3.1), fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono (ih2.1.trans ih3.1)) trivial
          have p2 := ih2.2 (hag.mono ih3.1) trivial
          have p3 := ih3.2 hag trivial
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) (makeseq_ty p3.1))), fun h => by cases h⟩
      | For_set sd =>
          simp only [isVal, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hyv
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, htm⟩ := temp_ty (te := te) (tty := tty) hg
          have ih2 := expr_ty r2 _ h2 (.inl ⟨hr2, ⟨hc2, hd⟩, hy2⟩)
          have ih3 := expr_ty r3 _ h3 (.inl ⟨hr3, ⟨hc3, hd⟩, hy3⟩)
          refine ⟨ih1.1.trans (sg.trans (ih2.1.trans ih3.1)), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := htm _ (ih2.1.trans ih3.1) hag hdt
          have p1 := ih1.2 (hag.mono (sg.trans (ih2.1.trans ih3.1))) trivial
          have p2 := ih2.2 (hag.mono ih3.1) ⟨⟨hyv.1, hte, hte, htt⟩, hdt⟩
          have p3 := ih3.2 hag ⟨⟨hyv.2, hte, hte, htt⟩, hdt⟩
          exact ⟨StTy_append p1.1 (StTy_single (makeif_ty ((p1.2 rfl).1 hr1) hb1'
            (makeseq_ty p2.1) (makeseq_ty p3.1))), fun h => by cases h⟩
  | Eassign l r ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨hl, hrr⟩, hty⟩, hcast⟩, hst⟩, hrefl⟩, hav⟩ := hr
      have hty := tyEq_eq hty
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨⟨hyl, hyr⟩, hyc⟩, hyrefl⟩, hyav⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨bf, g3, _, _, hbfa, h⟩ := bind_inv h
      obtain ⟨hlv, hbf, hty1⟩ := ((expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)).2 rfl).2 hl
      obtain ⟨-, hty2⟩ := ((expr_ok r .For_val h2 (.inl ⟨hrr, trivial⟩)).2 rfl).1 hrr
      have ih1 := expr_ty l .For_val h1 (.inr ⟨hl, rfl, hyl⟩)
      have ih2 := expr_ty r .For_val h2 (.inl ⟨hrr, trivial, hyr⟩)
      have sb := bfa_sub hbfa
      have := is_bitfield_access_eq hbfa hbf
      subst this
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans (ih2.1.trans sb), fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono (ih2.1.trans sb)) trivial
          have p2 := ih2.2 (hag.mono sb) trivial
          exact ⟨StTy_append (StTy_append p1.1 p2.1) (StTy_single
            (make_assign_ty ((p1.2 rfl).2 hl) ((p2.2 rfl).1 hrr) (by rw [hty1, hty2]; exact hyc))),
            fun h => by cases h⟩
      | For_val | For_set sd =>
          obtain ⟨t, g4, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have htv : Clight.typeof (make_assign_value (csBf ce l) (.Etempvar t (ctypeof l))) =
              ty := (typeof_assign_value _ _ _).trans hty.symm
          refine ⟨ih1.1.trans (ih2.1.trans (sb.trans sg)), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag hm
          have p1 := ih1.2 (hag.mono (ih2.1.trans (sb.trans sg))) trivial
          have p2 := ih2.2 (hag.mono (sb.trans sg)) trivial
          have ra2 := (p2.2 rfl).1 hrr
          have ra := assignValue_ty (vty := vty) hyav hte htt
          refine ⟨finish_ty (StTy_append (StTy_append p1.1 p2.1)
            (StTy_cons (fun _ => ?_) (StTy_single ?_))) ra htv hdt,
            fun _ => ⟨fun _ => ra, by notl⟩⟩
          · simp [stmtTy, stmtVars, exprTy, exprVars, ra2.1, ra2.2, hty2, hyc, hte]
          · exact make_assign_ty ((p1.2 rfl).2 hl) (tmp_RTy hte htt) (by rw [hty1]; exact hyrefl)
  | Eassignop op l r tyres ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hrr⟩, hty⟩, hload⟩, hop⟩, hcast⟩, hst⟩, hrefl⟩, hav⟩ := hr
      have hty := tyEq_eq hty
      simp only [rTy, Bool.and_eq_true, beq_iff_eq] at hy
      obtain ⟨⟨⟨⟨⟨hyl, hyr⟩, hyo⟩, hyc⟩, hyrefl⟩, hyav⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨bf, g4, _, _, hbfa, h⟩ := bind_inv h
      obtain ⟨hlv, hbf, hty1⟩ := ((expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)).2 rfl).2 hl
      obtain ⟨-, hty2⟩ := ((expr_ok r .For_val h2 (.inl ⟨hrr, trivial⟩)).2 rfl).1 hrr
      obtain ⟨-, -, hty3⟩ := transl_valof_ok h3 hlv hbf hty1 hload
      have ih1 := expr_ty l .For_val h1 (.inr ⟨hl, rfl, hyl⟩)
      have ih2 := expr_ty r .For_val h2 (.inl ⟨hrr, trivial, hyr⟩)
      have v3 := transl_valof_ty (te := te) (vty := vty) (tty := tty) h3 hlv hty1
      have sb := bfa_sub hbfa
      have := is_bitfield_access_eq hbfa hbf
      subst this
      have hsub : Sub g1 g4 := ih2.1.trans (v3.1.trans sb)
      have hcore : ∀ g5, Sub g4 g5 → Agree te tty g5 →
          StTy ce te vty tty (sl1 ++ sl2 ++ sl3) ∧ LTy ce te vty tty a1 ∧
            RTy ce te vty tty (.Ebinop op a3 a2 tyres) := by
        intro g5 s5 hag
        have p1 := ih1.2 (hag.mono (hsub.trans s5)) trivial
        have p2 := ih2.2 (hag.mono ((v3.1.trans sb).trans s5)) trivial
        have hL := (p1.2 rfl).2 hl
        obtain ⟨hs3, ra3⟩ := v3.2 (hag.mono (sb.trans s5)) hL
        have ra2 := (p2.2 rfl).1 hrr
        exact ⟨StTy_append (StTy_append p1.1 p2.1) hs3, hL,
          by simp [exprTy, ra3.1, ra2.1, hty3, hty2, hyo], by simp [exprVars, ra3.2, ra2.2]⟩
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans hsub, fun hag _ => ?_⟩
          obtain ⟨hs, hL, rb⟩ := hcore _ (Sub.refl _) hag
          exact ⟨StTy_append hs (StTy_single (make_assign_ty hL rb
            (by rw [hty1]; exact hyc))), fun h => by cases h⟩
      | For_val | For_set sd =>
          obtain ⟨t, g5, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have htv : Clight.typeof (make_assign_value (csBf ce l) (.Etempvar t (ctypeof l))) =
              ty := (typeof_assign_value _ _ _).trans hty.symm
          refine ⟨ih1.1.trans (hsub.trans sg), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag hm
          obtain ⟨hs, hL, rb⟩ := hcore _ sg hag
          have ra := assignValue_ty (vty := vty) hyav hte htt
          refine ⟨finish_ty (StTy_append hs
            (StTy_cons (fun _ => ?_) (StTy_single ?_))) ra htv hdt,
            fun _ => ⟨fun _ => ra, by notl⟩⟩
          · simp only [RTy, exprTy, exprVars, Bool.and_eq_true, beq_iff_eq] at rb
            simp [stmtTy, stmtVars, exprTy, exprVars, rb, hyc, hte]
          · exact make_assign_ty hL (tmp_RTy hte htt) (by rw [hty1]; exact hyrefl)
  | Epostincr id l ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨hl, hty⟩, hload⟩, hop⟩, hcast⟩, hst⟩ := hr
      have hty := tyEq_eq hty
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨hyl, hyo⟩, hyc⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨bf, g2, _, _, hbfa, h⟩ := bind_inv h
      obtain ⟨hlv, hbf, hty1⟩ := ((expr_ok l .For_val h1 (.inr ⟨hl, rfl⟩)).2 rfl).2 hl
      have ih1 := expr_ty l .For_val h1 (.inr ⟨hl, rfl, hyl⟩)
      have sb := bfa_sub hbfa
      have := is_bitfield_access_eq hbfa hbf
      subst this
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨-, -, hty2⟩ := transl_valof_ok h2 hlv hbf hty1 hload
          have v2 := transl_valof_ty (te := te) (vty := vty) (tty := tty) h2 hlv hty1
          refine ⟨ih1.1.trans (sb.trans v2.1), fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono (sb.trans v2.1)) trivial
          have hL := (p1.2 rfl).2 hl
          obtain ⟨hs2, ra2⟩ := v2.2 hag hL
          obtain ⟨ri, hti⟩ := incr_ty (id := id) ra2 hty2 hyo
          exact ⟨StTy_append (StTy_append p1.1 hs2) (StTy_single
            (make_assign_ty hL ri (by rw [hti, hty1]; exact hyc))), fun h => by cases h⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (sb.trans sg), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag hm
          have p1 := ih1.2 (hag.mono (sb.trans sg)) trivial
          have hL := (p1.2 rfl).2 hl
          obtain ⟨ri, hti⟩ := incr_ty (id := id) (ty := ctypeof l) (tmp_RTy (vty := vty) hte htt) rfl hyo
          refine ⟨finish_ty (StTy_append p1.1
            (StTy_cons (make_set_ty hlv hL (by rw [hte, hty1])) (StTy_single
              (make_assign_ty hL ri (by rw [hti, hty1]; exact hyc)))))
            (tmp_RTy hte htt) hty.symm hdt, fun _ => ⟨fun _ => ?_, by notl⟩⟩
          exact tmp_RTy hte htt
  | Ecomma r1 r2 ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨hr1, hr2⟩, hty⟩ := hr
      have hty := tyEq_eq hty
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := expr_ty r1 .For_effects h1 (.inl ⟨hr1, trivial, hy.1⟩)
      have ih2 := expr_ty r2 dst h2 (.inl ⟨hr2, by
        change DstOk dst ty at hd; rwa [hty] at hd, hy.2⟩)
      refine ⟨ih1.1.trans ih2.1, fun hag hdt => ?_⟩
      have p1 := ih1.2 (hag.mono ih2.1) trivial
      have p2 := ih2.2 hag (by change DstTy te tty dst ty at hdt; rwa [hty] at hdt)
      exact ⟨StTy_append p1.1 p2.1, fun hdst => ⟨fun _ => (p2.2 hdst).1 hr2, by notl⟩⟩
  | Ecall r1 rl ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨hr1, hrl⟩, hcal⟩, hargs⟩ := hr
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨hy1, hyl⟩, hyc⟩, hyv⟩ := hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨-, hty1⟩ := ((expr_ok r1 .For_val h1 (.inl ⟨hr1, trivial⟩)).2 rfl).1 hr1
      obtain ⟨-, -, htl⟩ := exprlist_ok rl h2 hrl
      have ih1 := expr_ty r1 .For_val h1 (.inl ⟨hr1, trivial, hy1⟩)
      have ih2 := exprlist_ty rl h2 hrl hyl
      have hc : castsTy (typesOf rl) (calleeArgs (Clight.typeof a1)) = true := by
        rw [hty1]; exact hyc
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans ih2.1, fun hag _ => ?_⟩
          have p1 := ih1.2 (hag.mono ih2.1) trivial
          have p2 := ih2.2 hag
          exact ⟨StTy_append (StTy_append p1.1 p2.1) (StTy_single
            (scall_ty ((p1.2 rfl).1 hr1) p2.2 htl hc (fun _ h => by cases h))),
            fun h => by cases h⟩
      | For_val | For_set sd =>
          simp only [isVal, Bool.not_true, Bool.false_or, tEq_iff] at hyv
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (ih2.1.trans sg), fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag hm
          have p1 := ih1.2 (hag.mono (ih2.1.trans sg)) trivial
          have p2 := ih2.2 (hag.mono sg)
          exact ⟨finish_ty (StTy_append (StTy_append p1.1 p2.1) (StTy_single
            (scall_ty ((p1.2 rfl).1 hr1) p2.2 htl hc (fun _ h => by
              cases h; rw [hte, hyv, hty1]))))
            (tmp_RTy hte htt) rfl hdt, fun _ => ⟨fun _ => tmp_RTy hte htt, by notl⟩⟩
  | Ebuiltin ef tyargs rl ty =>
      rv
      simp only [rOk, Bool.and_eq_true] at hr
      obtain ⟨hrl, hargs⟩ := hr
      simp only [rTy, Bool.and_eq_true] at hy
      obtain ⟨⟨⟨hyl, hyc⟩, hys⟩, hyv⟩ := hy
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, al1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨-, -, htl⟩ := exprlist_ok rl h1 hrl
      have ih1 := exprlist_ty rl h1 hrl hyl
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1, fun hag _ => ?_⟩
          have p1 := ih1.2 hag
          exact ⟨StTy_append p1.1 (StTy_single
            (sbuiltin_ty p1.2 htl hyc hys (fun _ h => by cases h))), fun h => by cases h⟩
      | For_val | For_set sd =>
          simp only [isVal, Bool.not_true, Bool.false_or, tEq_iff] at hyv
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans sg, fun hag hdt => ?_⟩
          obtain ⟨hte, htt⟩ := agree_mem hag hm
          have p1 := ih1.2 (hag.mono sg)
          exact ⟨finish_ty (StTy_append p1.1 (StTy_single
            (sbuiltin_ty p1.2 htl hyc hys (fun _ h => by cases h; rw [hte, hyv]))))
            (tmp_RTy hte htt) rfl hdt, fun _ => ⟨fun _ => tmp_RTy hte htt, by notl⟩⟩
termination_by sizeOf e

theorem exprlist_ty (el : cexprlist) {g g' : generator} {sl al hb}
    (h : transl_exprlist ce el g = .Res (sl, al) g' hb) (H : rlOk ce el = true)
    (Hy : rlTy ce vty el = true) :
    Sub g g' ∧ (Agree te tty g' →
      StTy ce te vty tty sl ∧ ∀ x ∈ al, RTy ce te vty tty x) := by
  cases el with
  | Enil =>
      obtain ⟨hv, rfl⟩ := ret_inv h
      cases hv
      exact ⟨Sub.refl _, fun _ => ⟨StTy_nil, fun _ h => by cases h⟩⟩
  | Econs r rl =>
      simp only [rlOk, Bool.and_eq_true] at H
      simp only [rlTy, Bool.and_eq_true] at Hy
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := expr_ty r .For_val h1 (.inl ⟨H.1, trivial, Hy.1⟩)
      have ih2 := exprlist_ty rl h2 H.2 Hy.2
      refine ⟨ih1.1.trans ih2.1, fun hag => ?_⟩
      have p1 := ih1.2 (hag.mono ih2.1) trivial
      have p2 := ih2.2 hag
      refine ⟨StTy_append p1.1 p2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (p1.2 rfl).1 H.1
      · exact p2.2 x hx
termination_by sizeOf el
end

theorem expression_ty {e : cexpr} {g g' s a hb}
    (h : transl_expression ce e g = .Res (s, a) g' hb) (hr : rOk ce e = true)
    (hy : rTy ce vty true e = true) :
    Sub g g' ∧ (Agree te tty g' → Good ce te vty tty s ∧ RTy ce te vty tty a) := by
  unfold transl_expression at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  have ih := expr_ty (te := te) (tty := tty) e .For_val h1 (.inl ⟨hr, trivial, hy⟩)
  refine ⟨ih.1, fun hag => ?_⟩
  have p := ih.2 hag trivial
  exact ⟨makeseq_ty p.1, (p.2 rfl).1 hr⟩

theorem expr_stmt_ty {e : cexpr} {g g' s hb}
    (h : transl_expr_stmt ce e g = .Res s g' hb) (hr : rOk ce e = true)
    (hy : rTy ce vty false e = true) :
    Sub g g' ∧ (Agree te tty g' → Good ce te vty tty s) := by
  unfold transl_expr_stmt at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  have ih := expr_ty (te := te) (tty := tty) e .For_effects h1 (.inl ⟨hr, trivial, hy⟩)
  exact ⟨ih.1, fun hag => makeseq_ty (ih.2 hag trivial).1⟩

theorem if_ty {e : cexpr} {s1 s2 g g' s hb}
    (h : transl_if ce e s1 s2 g = .Res s g' hb) (hr : rOk ce e = true)
    (hy : rTy ce vty true e = true) (hb1 : boolTy (ctypeof e) = true)
    (h1 : Good ce te vty tty s1) (h2 : Good ce te vty tty s2) :
    Sub g g' ∧ (Agree te tty g' → Good ce te vty tty s) := by
  unfold transl_if at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, he, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  obtain ⟨-, ht⟩ := ((expr_ok e .For_val he (.inl ⟨hr, trivial⟩)).2 rfl).1 hr
  have ih := expr_ty (te := te) (tty := tty) e .For_val he (.inl ⟨hr, trivial, hy⟩)
  refine ⟨ih.1, fun hag => ?_⟩
  have p := ih.2 hag trivial
  exact makeseq_ty (StTy_append p.1 (StTy_single
    (makeif_ty ((p.2 rfl).1 hr) (by rw [ht]; exact hb1) h1 h2)))

theorem good_skip : Good ce te vty tty .Sskip := fun _ => ⟨rfl, rfl⟩
theorem good_break : Good ce te vty tty .Sbreak := fun _ => ⟨rfl, rfl⟩

/-- SimplExpr copies case labels. -/
theorem lblstmt_keys {m : Z} :
    ∀ (ls : Csyntax.labeled_statements) {g g' tls hb},
      transl_lblstmt ce ls g = .Res tls g' hb → lsKeys m ls = true → lblKeys m tls = true
  | .LSnil, _, _, _, _, h, _ => by obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; rfl
  | .LScons c s ls, _, _, _, _, h, hk => by
      simp only [lsKeys, Bool.and_eq_true] at hk
      simp only [transl_lblstmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      simp only [lblKeys, Bool.and_eq_true]
      exact ⟨hk.1, lblstmt_keys ls h2 hk.2⟩

/-- What translating a statement produces. -/
def SPost (ce : composite_env) (te : ident → typ) (vty : ident → type → Bool)
    (tty : ident → Bool) (tyret : type) (s : Clight.statement) : Prop :=
  stmtTy ce te tyret s = true ∧ stmtVars vty tty s = true

mutual
theorem stmt_ty {tyret} (s : Csyntax.statement) {g g' ts hb}
    (h : transl_stmt ce s g = .Res ts g' hb) (H : sOk ce tyret s = true)
    (Hy : sTy ce vty tyret s = true) :
    Sub g g' ∧ (Agree te tty g' → SPost ce te vty tty tyret ts) := by
  cases s with
  | Sskip => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | Sbreak => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | Scontinue =>
      obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | Sgoto => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | Sdo e =>
      simp only [sOk] at H
      simp only [sTy] at Hy
      simp only [transl_stmt] at h
      have ih := expr_stmt_ty (te := te) (tty := tty) h H Hy
      exact ⟨ih.1, fun hag => ih.2 hag tyret⟩
  | Ssequence s1 s2 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [sTy, Bool.and_eq_true] at Hy
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := stmt_ty s1 h1 H.1 Hy.1
      have ih2 := stmt_ty s2 h2 H.2 Hy.2
      refine ⟨ih1.1.trans ih2.1, fun hag => ?_⟩
      have p1 := ih1.2 (hag.mono ih2.1)
      have p2 := ih2.2 hag
      simp [SPost, stmtTy, stmtVars, p1.1, p1.2, p2.1, p2.2]
  | Sifthenelse e s1 s2 =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨he, hs1⟩, hs2⟩ := H
      simp only [sTy, Bool.and_eq_true] at Hy
      obtain ⟨⟨⟨hye, hbe⟩, hy1⟩, hy2⟩ := Hy
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨s', a⟩, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨-, -, hta⟩ := expression_ok h3 he
      have ih1 := stmt_ty s1 h1 hs1 hy1
      have ih2 := stmt_ty s2 h2 hs2 hy2
      have ie := expression_ty (te := te) (tty := tty) h3 he hye
      split at h
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨ih1.1.trans (ih2.1.trans ie.1), fun hag => ?_⟩
        have pe := (ie.2 hag).1 tyret
        simp [SPost, stmtTy, stmtVars, pe.1, pe.2]
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨ih1.1.trans (ih2.1.trans ie.1), fun hag => ?_⟩
        have p1 := ih1.2 (hag.mono (ih2.1.trans ie.1))
        have p2 := ih2.2 (hag.mono ie.1)
        obtain ⟨pe, ra⟩ := ie.2 hag
        simp [SPost, stmtTy, stmtVars, (pe tyret).1, (pe tyret).2, ra.1, ra.2, hta, hbe, p1.1,
          p1.2, p2.1, p2.2]
  | Swhile e s1 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [sTy, Bool.and_eq_true] at Hy
      obtain ⟨⟨hye, hbe⟩, hy1⟩ := Hy
      simp only [transl_stmt] at h
      obtain ⟨t0, g1, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t1, g2, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have i0 := if_ty (te := te) (tty := tty) h0 H.1 hye hbe good_skip good_break
      have ih1 := stmt_ty s1 h1 H.2 hy1
      refine ⟨i0.1.trans ih1.1, fun hag => ?_⟩
      have p0 := i0.2 (hag.mono ih1.1) tyret
      have p1 := ih1.2 hag
      simp [SPost, stmtTy, stmtVars, p0.1, p0.2, p1.1, p1.2]
  | Sdowhile e s1 =>
      simp only [sOk, Bool.and_eq_true] at H
      simp only [sTy, Bool.and_eq_true] at Hy
      obtain ⟨⟨hye, hbe⟩, hy1⟩ := Hy
      simp only [transl_stmt] at h
      obtain ⟨t0, g1, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t1, g2, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have i0 := if_ty (te := te) (tty := tty) h0 H.1 hye hbe good_skip good_break
      have ih1 := stmt_ty s1 h1 H.2 hy1
      refine ⟨i0.1.trans ih1.1, fun hag => ?_⟩
      have p0 := i0.2 (hag.mono ih1.1) tyret
      have p1 := ih1.2 hag
      simp [SPost, stmtTy, stmtVars, p0.1, p0.2, p1.1, p1.2]
  | Sfor s1 e s3 s4 =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨⟨hs1, he⟩, hs3⟩, hs4⟩ := H
      simp only [sTy, Bool.and_eq_true] at Hy
      obtain ⟨⟨⟨⟨hy1, hye⟩, hbe⟩, hy3⟩, hy4⟩ := Hy
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t0, g2, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t3, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨t4, g4, _, _, h4, h⟩ := bind_inv h
      have ih1 := stmt_ty s1 h1 hs1 hy1
      have i0 := if_ty (te := te) (tty := tty) h0 he hye hbe good_skip good_break
      have ih3 := stmt_ty s3 h3 hs3 hy3
      have ih4 := stmt_ty s4 h4 hs4 hy4
      have hsub : Sub g g4 := ih1.1.trans (i0.1.trans (ih3.1.trans ih4.1))
      split at h
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨hsub, fun hag => ?_⟩
        have p0 := i0.2 (hag.mono (ih3.1.trans ih4.1)) tyret
        have p3 := ih3.2 (hag.mono ih4.1)
        have p4 := ih4.2 hag
        simp [SPost, stmtTy, stmtVars, p0.1, p0.2, p3.1, p3.2, p4.1, p4.2]
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨hsub, fun hag => ?_⟩
        have p1 := ih1.2 (hag.mono (i0.1.trans (ih3.1.trans ih4.1)))
        have p0 := i0.2 (hag.mono (ih3.1.trans ih4.1)) tyret
        have p3 := ih3.2 (hag.mono ih4.1)
        have p4 := ih4.2 hag
        simp [SPost, stmtTy, stmtVars, p1.1, p1.2, p0.1, p0.2, p3.1, p3.2, p4.1, p4.2]
  | Sreturn r =>
      cases r with
      | none => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
      | some e =>
          simp only [sOk, Bool.and_eq_true] at H
          simp only [sTy, Bool.and_eq_true] at Hy
          obtain ⟨⟨hye, hc⟩, hret⟩ := Hy
          simp only [transl_stmt] at h
          obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨-, -, hta⟩ := expression_ok h1 H.1
          have ie := expression_ty (te := te) (tty := tty) h1 H.1 hye
          refine ⟨ie.1, fun hag => ?_⟩
          obtain ⟨pe, ra⟩ := ie.2 hag
          simp [SPost, stmtTy, stmtVars, (pe tyret).1, (pe tyret).2, ra.1, ra.2, hta, hc, hret]
  | Sswitch e ls =>
      simp only [sOk, Bool.and_eq_true] at H
      obtain ⟨⟨he, hsw⟩, hls⟩ := H
      simp only [sTy, Bool.and_eq_true] at Hy
      simp only [transl_stmt] at h
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨tls, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ie := expression_ty (te := te) (tty := tty) h1 he Hy.1.1
      have il := lblstmt_ty ls h2 hls Hy.1.2
      have ik := lblstmt_keys ls h2 Hy.2
      obtain ⟨-, -, hta⟩ := expression_ok h1 he
      refine ⟨ie.1.trans il.1, fun hag => ?_⟩
      obtain ⟨pe, ra⟩ := ie.2 (hag.mono il.1)
      have pl := il.2 hag
      simp [SPost, stmtTy, stmtVars, (pe tyret).1, (pe tyret).2, ra.1, ra.2, pl.1, pl.2, hta,
        ik]
  | Slabel lbl s1 =>
      simp only [sOk] at H
      simp only [sTy] at Hy
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih := stmt_ty s1 h1 H Hy
      refine ⟨ih.1, fun hag => ?_⟩
      have p := ih.2 hag
      exact ⟨p.1, p.2⟩
termination_by sizeOf s

theorem lblstmt_ty {tyret} (ls : Csyntax.labeled_statements) {g g' tls hb}
    (h : transl_lblstmt ce ls g = .Res tls g' hb) (H : lsOk ce tyret ls = true)
    (Hy : lsTy ce vty tyret ls = true) :
    Sub g g' ∧ (Agree te tty g' →
      lblTy ce te tyret tls = true ∧ lblVars vty tty tls = true) := by
  cases ls with
  | LSnil => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | LScons c s ls =>
      simp only [lsOk, Bool.and_eq_true] at H
      simp only [lsTy, Bool.and_eq_true] at Hy
      simp only [transl_lblstmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := stmt_ty s h1 H.1 Hy.1
      have ih2 := lblstmt_ty ls h2 H.2 Hy.2
      refine ⟨ih1.1.trans ih2.1, fun hag => ?_⟩
      have p1 := ih1.2 (hag.mono ih2.1)
      have p2 := ih2.2 hag
      simp [lblTy, lblVars, p1.1, p1.2, p2.1, p2.2]
termination_by sizeOf ls
end

/-! ### Functions and programs -/

/-- The temporaries SimplExpr generated for `f` are distinct and do not clash
with its parameters and variables. -/
def TempsFreshE (f : Clight.function) : Prop :=
  (names f.fn_temps).Nodup ∧ ∀ x ∈ names f.fn_temps, x ∉ names (f.fn_params ++ f.fn_vars)

theorem lookupTy_nodup {x : ident} {t : type} :
    ∀ (l : List (ident × type)), (names l).Nodup → (x, t) ∈ l → lookupTy l x = T t
  | [], _, h => by cases h
  | (y, u) :: l, hn, hm => by
      simp only [names, List.map_cons, List.nodup_cons] at hn
      simp only [lookupTy]
      rcases List.mem_cons.mp hm with he | hm
      · cases he; simp
      · have hx : x ∈ names l := List.mem_map.mpr ⟨_, hm, rfl⟩
        have hne : y ≠ x := fun e => hn.1 (e ▸ hx)
        simp only [hne, ite_false]
        exact lookupTy_nodup l hn.2 hm

theorem transl_function_ty {ctx} {f : Csyntax.function} {f' : Clight.function}
    (hok : CsyntaxOk.functionOk ce f = true)
    (hty : functionTy ce f = true) (e : SimplExpr.transl_function ctx ce f = .OK f')
    (hf : TempsFreshE f') : functionPre ce f' = true ∧ TempsFresh f' := by
  simp only [CsyntaxOk.functionOk, Bool.and_eq_true] at hok
  simp only [functionTy, Bool.and_eq_true] at hty
  unfold SimplExpr.transl_function at e
  split at e
  · cases e
  · rename_i tbody g _ hb
    have hfe : f'.fn_temps = g.gen_trail ∧ f'.fn_params = f.fn_params ∧
        f'.fn_vars = f.fn_vars ∧ f'.fn_body = tbody ∧ f'.fn_return = f.fn_return := by
      cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨htm, hpa, hva, hbo, hre⟩ := hfe
    obtain ⟨hnd, hfr⟩ := hf
    rw [htm] at hnd hfr
    have hag : Agree (tenv f') (tempOk f') g := by
      rintro ⟨x, t⟩ hm
      have hx : x ∈ names g.gen_trail := List.mem_map.mpr ⟨_, hm, rfl⟩
      have hxp : x ∉ names f'.fn_params := fun h' =>
        hfr x hx (by simp only [names, List.map_append, List.mem_append] at h' ⊢; exact .inl h')
      refine ⟨?_, ?_⟩
      · simp only [tenv, htm]
        rw [lookupTy_append_not_mem _ _ hxp]
        exact lookupTy_nodup _ hnd hm
      · simp only [tempOk, names, List.map_append, List.mem_append, decide_eq_true_eq, htm]
        exact .inr hx
    have hv : localTy f' = localTyC f := by
      funext x t; simp only [localTy, localTyC, hpa, hva]
    rw [← hv] at hty
    have hs := (stmt_ty (te := tenv f') (tty := tempOk f') _ hb hok.1.1 hty.1).2 hag
    refine ⟨?_, fun x hx hv => hfr x (htm ▸ hx) (by
      simp only [names, List.map_append, List.mem_append] at hv ⊢; exact .inr hv)⟩
    simp only [functionPre, Bool.and_eq_true, hbo, hre]
    refine ⟨⟨hs.1, hs.2⟩, ?_⟩
    rw [hpa]
    refine List.all_eq_true.mpr (fun p hp => ?_)
    have hp' := List.all_eq_true.mp hty.2 p hp
    simp only [Bool.and_eq_true, tEq_iff] at hp' ⊢
    refine ⟨?_, hp'.2⟩
    simp only [tenv, hpa]
    rw [lookupTy_append_mem _ _ (List.mem_map.mpr ⟨_, hp, rfl⟩)]
    exact hp'.1

theorem programTy_iff {p : Csyntax.program} :
    programTy p = true ↔ ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs →
      functionTy p.prog_comp_env f = true := by
  simp only [programTy, List.all_eq_true]
  constructor
  · intro h i f hm; simpa using h _ hm
  · intro h d hm
    rcases d with ⟨i, g⟩
    cases g with
    | Gfun f =>
        cases f with
        | Internal f => exact h i f hm
        | External => rfl
    | Gvar => rfl

/-- SimplExpr's temporaries are distinct, and fresh when the parameters and
variables lie below the first fresh identifier. -/
theorem transl_function_tempsFresh {ctx} {f : Csyntax.function} {f' : Clight.function}
    (hok : CsyntaxOk.functionOk ce f = true)
    (hty : functionTy ce f = true) (e : SimplExpr.transl_function ctx ce f = .OK f')
    (hfr : ∀ x ∈ names (f.fn_params ++ f.fn_vars),
      Foundation.Numbers.Rocq.Coq.posToNat x <
        Foundation.Numbers.Rocq.Coq.posToNat (first_unused_ident ctx ())) :
    TempsFreshE f' := by
  obtain ⟨-, hge, hpa, hva⟩ := FrontendFresh.transl_function_fresh e
  simp only [CsyntaxOk.functionOk, Bool.and_eq_true] at hok
  simp only [functionTy, Bool.and_eq_true] at hty
  refine ⟨?_, fun x hx hm => ?_⟩
  · unfold SimplExpr.transl_function at e
    split at e
    · cases e
    · rename_i tbody g _ hb
      cases e
      have hs := (stmt_ty (te := fun _ => .Tint) (tty := fun _ => true) _ hb hok.1.1 hty.1).1
      exact (hs.2 ⟨List.nodup_nil, fun _ h => by cases h⟩).1
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have h1 := hge q hq
    rw [hpa, hva] at hm
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfr _ hm) h1)

/-- Under `FreshIdents`, SimplExpr output satisfies the freshness hypothesis. -/
theorem transl_program_tempsFresh {ctx} {p : Csyntax.program} {p' : Clight.program}
    (hok : programOk p = true) (hty : programTy p = true)
    (hfi : FrontendFresh.FreshIdents ctx p)
    (e : SimplExpr.transl_program ctx p = .OK p') :
    ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p'.prog_defs → TempsFreshE f := by
  intro i tf hm
  obtain ⟨f, hin, htf⟩ := FrontendFresh.simplExpr_internal e i tf hm
  have h1 := (programOk_iff.mp hok) i _ hin
  simp only [CsyntaxOk.fundefOk] at h1
  exact transl_function_tempsFresh h1 (programTy_iff.mp hty i f hin) htf (hfi i f hin)

/-- SimplExpr carries the CompCert C typing check to the SimplLocals input check. -/
theorem transl_program_ty {ctx} {p : Csyntax.program} {p' : Clight.program}
    (hok : programOk p = true) (hty : programTy p = true)
    (e : SimplExpr.transl_program ctx p = .OK p')
    (hf : ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p'.prog_defs → TempsFreshE f) :
    ProgramPre p' := by
  have hf' := hf
  revert hf'
  unfold SimplExpr.transl_program Common.AST.transform_partial_program
    Common.AST.transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      intro hf' i f hm
      rw [programOk_iff] at hok
      rw [programTy_iff] at hty
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
      cases fd with
      | Internal g =>
          simp only [SimplExpr.transl_fundef] at hfd
          split at hfd
          · rename_i g' hg
            cases hfd
            have h1 := hok i _ hin
            simp only [CsyntaxOk.fundefOk] at h1
            exact transl_function_ty h1 (hty i g hin) hg (hf' i _ hm)
          · cases hfd
      | External =>
          simp only [SimplExpr.transl_fundef] at hfd
          cases hfd

/-- CompCert C programs passing both checkers, with parameters and variables
below SimplExpr's first fresh identifier, compile through SimplExpr,
SimplLocals, Cshmgen and Cminorgen to Cminor functions that typecheck. -/
theorem cminor_type_function {ctx cfg} {p : Csyntax.program} {p1 p2 : Clight.program}
    {q : Csharpminor.program} {r : Backend.Cminor.program}
    (hok : programOk p = true) (hty : programTy p = true)
    (hfi : FrontendFresh.FreshIdents ctx p)
    (e0 : SimplExpr.transl_program ctx p = .OK p1)
    (e1 : SimplLocals.transf_program cfg p1 = .OK p2)
    (e2 : Cshmgen.transl_program p2 = .OK q) (e3 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs →
      ∃ env, Backend.Cminortyping.type_function g = .OK env :=
  SimplLocalsTy.cminor_type_function
    (transl_program_ty hok hty e0 (transl_program_tempsFresh hok hty hfi e0)) e1 e2 e3

/-- Under the same source checks, every switch of the Cminor program has its case
keys in `[0, modulus)`: `programTy` checks the labels against the scrutinee's
type, and the four passes copy them. -/
theorem cminor_switch_keys {ctx cfg} {p : Csyntax.program} {p1 p2 : Clight.program}
    {q : Csharpminor.program} {r : Backend.Cminor.program}
    (hok : programOk p = true) (hty : programTy p = true)
    (hfi : FrontendFresh.FreshIdents ctx p)
    (e0 : SimplExpr.transl_program ctx p = .OK p1)
    (e1 : SimplLocals.transf_program cfg p1 = .OK p2)
    (e2 : Cshmgen.transl_program p2 = .OK q) (e3 : Cminorgen.transl_program q = .OK r) :
    ∀ i g, (i, Gfun (Common.AST.Internal g)) ∈ r.prog_defs → SwKeys g.fn_body :=
  SimplLocalsTy.cminor_keys
    (transl_program_ty hok hty e0 (transl_program_tempsFresh hok hty hfi e0)) e1 e2 e3

end Sound

end CompCert4Lean.Cfrontend.CsyntaxTy
