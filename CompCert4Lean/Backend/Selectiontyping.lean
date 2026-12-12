import CompCert4Lean.Backend.CminorSeltyping
import CompCert4Lean.Backend.Selection
import CompCert4Lean.Backend.Cminortyping

/-!
# Selection produces well-typed CminorSel

Selection maps a well-typed Cminor function to one that satisfies the
CminorSel judgement of `CminorSeltyping`. RTLgen then preserves typing
(`RTLgentyping`).

The smart constructors of SelectOp, SelectLong and SelectDiv match on the
shapes of their arguments. A type checker `ck` for CminorSel lets `simp`
discharge each shape case. `ck_sound` turns a successful check, together
with the agreement predicate `agr`, into the judgement.
-/

set_option linter.unusedSectionVars false

namespace CompCert4Lean.Backend.Selectiontyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.CminorSeltyping
open CompCert4Lean.X86.Op

/-! ## A type checker for CminorSel expressions

`ck ok ext env le e` infers the type of `e`. It fails if `e` takes the
address of a global outside `ok`, or calls `Eexternal id sg` with
`ext id sg = false`.
-/

section Check

variable (ok : ident → Bool) (ext : ident → signature → Bool) (env : ident → typ)

def isMove : operation → Bool
  | .Omove => true
  | _ => false

def guardT (b : Bool) (t : typ) : Option typ :=
  match b with
  | true => some t
  | false => none

@[simp] theorem guardT_eq {b : Bool} {t t' : typ} : guardT b t = some t' ↔ b = true ∧ t = t' := by
  cases b <;> simp [guardT]

@[simp] theorem guardT_true {t : typ} : guardT true t = some t := rfl

mutual
  def ck (le : List typ) : expr → Option typ
    | .Evar id => some (env id)
    | .Eop op al =>
        match isMove op with
        | true => ckMove le al
        | false => guardT ((globals_operation op).all ok && ckl le al (type_of_operation op).1)
            (type_of_operation op).2
    | .Eload chunk addr al =>
        guardT ((globals_addressing addr).all ok && ckl le al (type_of_addressing addr))
          (type_of_chunk chunk)
    | .Econdition c a b =>
        match ckc le c, ck le a, ck le b with
        | true, some t1, some t2 => guardT (decide (t1 = t2)) t1
        | _, _, _ => none
    | .Elet a b =>
        match ck le a with
        | some t => ck (t :: le) b
        | none => none
    | .Eletvar n => le[n]?
    | .Ebuiltin ef al => guardT (ckl le al (proj_sig_args (ef_sig ef))) (proj_sig_res (ef_sig ef))
    | .Eexternal id sg al => guardT (ext id sg && ckl le al (proj_sig_args sg)) (proj_sig_res sg)

  def ckMove (le : List typ) : exprlist → Option typ
    | .Econs a .Enil => ck le a
    | _ => none

  def ckl (le : List typ) : exprlist → List typ → Bool
    | .Enil, [] => true
    | .Econs a al, t :: tl => decide (ck le a = some t) && ckl le al tl
    | _, _ => false

  def ckc (le : List typ) : condexpr → Bool
    | .CEcond c al => ckl le al (type_of_condition c)
    | .CEcondition a b c => ckc le a && ckc le b && ckc le c
    | .CElet a c =>
        match ck le a with
        | some t => ckc (t :: le) c
        | none => false
end

end Check

/-! ## Soundness of the checker -/

section Sound

variable {ok : ident → Bool} {ext : ident → signature → Bool} {env : ident → typ}
  {H : ident → signature → Prop}
  (hok : ∀ id, ok id = true → ∀ sg, ¬ H id sg) (hext : ∀ id sg, ext id sg = true → SigAgrees H id sg)

omit hext in
include hok in
theorem noHelper_of_all {l : List ident} (h : l.all ok = true) : NoHelper H l := by
  intro id hid sg hH
  exact hok id (List.all_eq_true.mp h id hid) sg hH

include hok hext

mutual
  theorem ck_sound : ∀ (e : expr) {le : List typ} {t : typ},
      ck ok ext env le e = some t → wt_expr env H le e t
    | .Evar id, le, t, h => by
        simp only [ck, Option.some.injEq] at h; subst h; exact .wt_Evar _ _
    | .Eop op al, le, t, h => by
        simp only [ck] at h
        cases hm : isMove op
        · rw [hm] at h
          have hop : op ≠ Omove := by intro he; subst he; simp [isMove] at hm
          obtain ⟨hl, rfl⟩ := guardT_eq.mp h
          simp only [Bool.and_eq_true] at hl
          exact .wt_Eop _ _ _ hop (noHelper_of_all hok hl.1) (ckl_sound al hl.2)
        · rw [hm] at h
          cases op <;> simp [isMove] at hm
          match al, h with
          | .Econs a .Enil, h =>
              simp only [ckMove] at h
              exact .wt_Eopmove _ _ _ (ck_sound a h)
    | .Eload chunk addr al, le, t, h => by
        simp only [ck] at h
        obtain ⟨hl, rfl⟩ := guardT_eq.mp h
        simp only [Bool.and_eq_true] at hl
        exact .wt_Eload _ _ _ _ (noHelper_of_all hok hl.1) (ckl_sound al hl.2)
    | .Econdition c a b, le, t, h => by
        simp only [ck] at h
        split at h
        · rename_i t1 t2 hc h1 h2
          obtain ⟨he, rfl⟩ := guardT_eq.mp h
          simp only [decide_eq_true_eq] at he
          subst he
          exact .wt_Econdition _ _ _ _ _ (ckc_sound c hc) (ck_sound a h1) (ck_sound b h2)
        · cases h
    | .Elet a b, le, t, h => by
        simp only [ck] at h
        split at h
        · rename_i t1 h1
          exact .wt_Elet _ _ _ _ _ (ck_sound a h1) (ck_sound b h)
        · cases h
    | .Eletvar n, le, t, h => by
        simp only [ck] at h
        exact .wt_Eletvar _ _ _ h
    | .Ebuiltin ef al, le, t, h => by
        simp only [ck] at h
        obtain ⟨hl, rfl⟩ := guardT_eq.mp h
        exact .wt_Ebuiltin _ _ _ (ckl_sound al hl)
    | .Eexternal id sg al, le, t, h => by
        simp only [ck] at h
        obtain ⟨hl, rfl⟩ := guardT_eq.mp h
        simp only [Bool.and_eq_true] at hl
        exact .wt_Eexternal _ _ _ _ (hext id sg hl.1) (ckl_sound al hl.2)

  theorem ckl_sound : ∀ (al : exprlist) {le : List typ} {tl : List typ},
      ckl ok ext env le al tl = true → wt_exprlist env H le al tl
    | .Enil, le, [], _ => .wt_Enil _
    | .Enil, le, _ :: _, h => by simp [ckl] at h
    | .Econs a al, le, [], h => by simp [ckl] at h
    | .Econs a al, le, t :: tl, h => by
        simp only [ckl, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .wt_Econs _ _ _ _ _ (ck_sound a h.1) (ckl_sound al h.2)

  theorem ckc_sound : ∀ (c : condexpr) {le : List typ},
      ckc ok ext env le c = true → wt_condexpr env H le c
    | .CEcond cond al, le, h => by
        simp only [ckc] at h
        exact .wt_CEcond _ _ _ (ckl_sound al h)
    | .CEcondition a b c, le, h => by
        simp only [ckc, Bool.and_eq_true] at h
        exact .wt_CEcondition _ _ _ _ (ckc_sound a h.1.1) (ckc_sound b h.1.2) (ckc_sound c h.2)
    | .CElet a c, le, h => by
        simp only [ckc] at h
        split at h
        · rename_i t1 h1
          exact .wt_CElet _ _ _ _ (ck_sound a h1) (ckc_sound c h)
        · cases h
end

end Sound

/-! ## Smart constructors -/

section Ctor

variable {ok : ident → Bool} {ext : ident → signature → Bool} {env : ident → typ}

theorem tptr_eq : Tptr = Tlong := rfl

@[simp] theorem tyaddr_offset (ty : typ) (addr : addressing) (d : Z) :
    type_of_addressing_gen ty (offset_addressing_total addr d) = type_of_addressing_gen ty addr := by
  cases addr <;> rfl

@[simp] theorem globals_offset (addr : addressing) (d : Z) :
    globals_addressing (offset_addressing_total addr d) = globals_addressing addr := by
  cases addr <;> rfl

section
variable (ty : typ)
@[simp] theorem tg_indexed (n) : type_of_addressing_gen ty (.Aindexed n) = [ty] := rfl
@[simp] theorem tg_indexed2 (n) : type_of_addressing_gen ty (.Aindexed2 n) = [ty, ty] := rfl
@[simp] theorem tg_scaled (a n) : type_of_addressing_gen ty (.Ascaled a n) = [ty] := rfl
@[simp] theorem tg_indexed2scaled (a n) :
    type_of_addressing_gen ty (.Aindexed2scaled a n) = [ty, ty] := rfl
@[simp] theorem tg_global (i n) : type_of_addressing_gen ty (.Aglobal i n) = [] := rfl
@[simp] theorem tg_based (i n) : type_of_addressing_gen ty (.Abased i n) = [ty] := rfl
@[simp] theorem tg_basedscaled (a i n) :
    type_of_addressing_gen ty (.Abasedscaled a i n) = [ty] := rfl
@[simp] theorem tg_instack (n) : type_of_addressing_gen ty (.Ainstack n) = [] := rfl
end

@[simp] theorem ga_indexed (n) : globals_addressing (.Aindexed n) = [] := rfl
@[simp] theorem ga_indexed2 (n) : globals_addressing (.Aindexed2 n) = [] := rfl
@[simp] theorem ga_scaled (a n) : globals_addressing (.Ascaled a n) = [] := rfl
@[simp] theorem ga_indexed2scaled (a n) : globals_addressing (.Aindexed2scaled a n) = [] := rfl
@[simp] theorem ga_global (i n) : globals_addressing (.Aglobal i n) = [i] := rfl
@[simp] theorem ga_based (i n) : globals_addressing (.Abased i n) = [i] := rfl
@[simp] theorem ga_basedscaled (a i n) : globals_addressing (.Abasedscaled a i n) = [i] := rfl
@[simp] theorem ga_instack (n) : globals_addressing (.Ainstack n) = [] := rfl

@[simp] theorem tc_Ccomp (c) : type_of_condition (.Ccomp c) = [Tint, Tint] := rfl
@[simp] theorem tc_Ccompu (c) : type_of_condition (.Ccompu c) = [Tint, Tint] := rfl
@[simp] theorem tc_Ccompimm (c) (n) : type_of_condition (.Ccompimm c n) = [Tint] := rfl
@[simp] theorem tc_Ccompuimm (c) (n) : type_of_condition (.Ccompuimm c n) = [Tint] := rfl
@[simp] theorem tc_Ccompl (c) : type_of_condition (.Ccompl c) = [Tlong, Tlong] := rfl
@[simp] theorem tc_Ccomplu (c) : type_of_condition (.Ccomplu c) = [Tlong, Tlong] := rfl
@[simp] theorem tc_Ccomplimm (c) (n) : type_of_condition (.Ccomplimm c n) = [Tlong] := rfl
@[simp] theorem tc_Ccompluimm (c) (n) : type_of_condition (.Ccompluimm c n) = [Tlong] := rfl
@[simp] theorem tc_Ccompf (c) : type_of_condition (.Ccompf c) = [Tfloat, Tfloat] := rfl
@[simp] theorem tc_Cnotcompf (c) : type_of_condition (.Cnotcompf c) = [Tfloat, Tfloat] := rfl
@[simp] theorem tc_Ccompfs (c) : type_of_condition (.Ccompfs c) = [Tsingle, Tsingle] := rfl
@[simp] theorem tc_Cnotcompfs (c) : type_of_condition (.Cnotcompfs c) = [Tsingle, Tsingle] := rfl
@[simp] theorem tc_Cmaskzero (n) : type_of_condition (.Cmaskzero n) = [Tint] := rfl
@[simp] theorem tc_Cmasknotzero (n) : type_of_condition (.Cmasknotzero n) = [Tint] := rfl

@[simp] theorem type_negate_condition (c : condition) :
    type_of_condition (negate_condition c) = type_of_condition c := by
  cases c <;> rfl

macro "sel_auto" : tactic => `(tactic| simp_all (maxDischargeDepth := 8) [ck, ckl, ckMove, ckc, isMove,
  type_of_operation, type_of_addressing32, type_of_addressing64, type_of_addressing,
  globals_operation, tptr_eq, CompCert4Lean.X86.SelectOp.Olea_ptr,
  CompCert4Lean.X86_64.Archi.ptr64, CompCert4Lean.X86_64.Archi.splitlong])

macro "sel_ctor" f:ident : tactic => `(tactic| (unfold $f:ident; (repeat' split) <;> sel_auto))

open CompCert4Lean.X86.SelectOp

variable {le : List typ}

local notation "CK" => ck ok ext env le

@[simp] theorem addimm_ck (n : CompCert4Lean.Lib.Integers.int) {e : expr}
    (h : CK e = some Tint) : CK (addimm n e) = some Tint := by
  unfold addimm; split
  · exact h
  · generalize addimm_match e = m; cases m <;> sel_auto

@[simp] theorem add_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (add e1 e2) = some Tint := by sel_ctor add
@[simp] theorem notint_ck {e : expr} (h : CK e = some Tint) : CK (notint e) = some Tint := by
  sel_ctor notint
@[simp] theorem negint_ck {e : expr} (h : CK e = some Tint) : CK (negint e) = some Tint := by
  sel_ctor negint
@[simp] theorem sub_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (sub e1 e2) = some Tint := by sel_ctor sub
@[simp] theorem shlimm_ck (n) {e : expr} (h : CK e = some Tint) : CK (shlimm e n) = some Tint := by
  sel_ctor shlimm
@[simp] theorem shruimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (shruimm e n) = some Tint := by sel_ctor shruimm
@[simp] theorem shrimm_ck (n) {e : expr} (h : CK e = some Tint) : CK (shrimm e n) = some Tint := by
  sel_ctor shrimm

@[simp] theorem mulimm_base_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (mulimm_base n e) = some Tint := by sel_ctor mulimm_base
@[simp] theorem mulimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (mulimm n e) = some Tint := by sel_ctor mulimm
@[simp] theorem mul_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (mul e1 e2) = some Tint := by sel_ctor mul
@[simp] theorem mulhs_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (mulhs e1 e2) = some Tint := by sel_ctor mulhs
@[simp] theorem mulhu_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (mulhu e1 e2) = some Tint := by sel_ctor mulhu
@[simp] theorem andimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (andimm n e) = some Tint := by sel_ctor andimm
@[simp] theorem and_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (CompCert4Lean.X86.SelectOp.and e1 e2) = some Tint := by sel_ctor CompCert4Lean.X86.SelectOp.and
@[simp] theorem orimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (orimm n e) = some Tint := by sel_ctor orimm
@[simp] theorem or_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (CompCert4Lean.X86.SelectOp.or e1 e2) = some Tint := by sel_ctor CompCert4Lean.X86.SelectOp.or
@[simp] theorem xorimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (xorimm n e) = some Tint := by sel_ctor xorimm
@[simp] theorem xor_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (CompCert4Lean.X86.SelectOp.xor e1 e2) = some Tint := by sel_ctor CompCert4Lean.X86.SelectOp.xor
@[simp] theorem divu_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (divu_base e1 e2) = some Tint := by sel_ctor divu_base
@[simp] theorem modu_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (modu_base e1 e2) = some Tint := by sel_ctor modu_base
@[simp] theorem divs_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (divs_base e1 e2) = some Tint := by sel_ctor divs_base
@[simp] theorem mods_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (mods_base e1 e2) = some Tint := by sel_ctor mods_base
@[simp] theorem shrximm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (shrximm e n) = some Tint := by sel_ctor shrximm
@[simp] theorem shl_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (shl e1 e2) = some Tint := by sel_ctor shl
@[simp] theorem shr_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (shr e1 e2) = some Tint := by sel_ctor shr
@[simp] theorem shru_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (shru e1 e2) = some Tint := by sel_ctor shru
@[simp] theorem negf_ck {e : expr} (h : CK e = some Tfloat) : CK (negf e) = some Tfloat := by
  sel_ctor negf
@[simp] theorem absf_ck {e : expr} (h : CK e = some Tfloat) : CK (absf e) = some Tfloat := by
  sel_ctor absf
@[simp] theorem addf_ck {e1 e2 : expr} (h1 : CK e1 = some Tfloat) (h2 : CK e2 = some Tfloat) :
    CK (addf e1 e2) = some Tfloat := by sel_ctor addf
@[simp] theorem subf_ck {e1 e2 : expr} (h1 : CK e1 = some Tfloat) (h2 : CK e2 = some Tfloat) :
    CK (subf e1 e2) = some Tfloat := by sel_ctor subf
@[simp] theorem mulf_ck {e1 e2 : expr} (h1 : CK e1 = some Tfloat) (h2 : CK e2 = some Tfloat) :
    CK (mulf e1 e2) = some Tfloat := by sel_ctor mulf
@[simp] theorem negfs_ck {e : expr} (h : CK e = some Tsingle) : CK (negfs e) = some Tsingle := by
  sel_ctor negfs
@[simp] theorem absfs_ck {e : expr} (h : CK e = some Tsingle) : CK (absfs e) = some Tsingle := by
  sel_ctor absfs
@[simp] theorem addfs_ck {e1 e2 : expr} (h1 : CK e1 = some Tsingle) (h2 : CK e2 = some Tsingle) :
    CK (addfs e1 e2) = some Tsingle := by sel_ctor addfs
@[simp] theorem subfs_ck {e1 e2 : expr} (h1 : CK e1 = some Tsingle) (h2 : CK e2 = some Tsingle) :
    CK (subfs e1 e2) = some Tsingle := by sel_ctor subfs
@[simp] theorem mulfs_ck {e1 e2 : expr} (h1 : CK e1 = some Tsingle) (h2 : CK e2 = some Tsingle) :
    CK (mulfs e1 e2) = some Tsingle := by sel_ctor mulfs
theorem compimm_ck {default : CompCert4Lean.Lib.Integers.comparison → CompCert4Lean.Lib.Integers.int → condition}
    {sem} (hd : ∀ c n, type_of_condition (default c n) = [Tint]) (c n) {e : expr}
    (h : CK e = some Tint) : CK (compimm default sem c e n) = some Tint := by
  sel_ctor compimm
@[simp] theorem comp_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (comp c e1 e2) = some Tint := by
  unfold comp; split <;> first
    | exact compimm_ck (fun _ _ => rfl) _ _ (by sel_auto)
    | sel_auto
@[simp] theorem compu_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (compu c e1 e2) = some Tint := by
  unfold compu; split <;> first
    | exact compimm_ck (fun _ _ => rfl) _ _ (by sel_auto)
    | sel_auto
@[simp] theorem compf_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tfloat) (h2 : CK e2 = some Tfloat) :
    CK (compf c e1 e2) = some Tint := by sel_ctor compf
@[simp] theorem compfs_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tsingle)
    (h2 : CK e2 = some Tsingle) : CK (compfs c e1 e2) = some Tint := by sel_ctor compfs
@[simp] theorem cast8unsigned_ck {e : expr} (h : CK e = some Tint) :
    CK (cast8unsigned e) = some Tint := by sel_ctor cast8unsigned
@[simp] theorem cast8signed_ck {e : expr} (h : CK e = some Tint) :
    CK (cast8signed e) = some Tint := by sel_ctor cast8signed
@[simp] theorem cast16unsigned_ck {e : expr} (h : CK e = some Tint) :
    CK (cast16unsigned e) = some Tint := by sel_ctor cast16unsigned
@[simp] theorem cast16signed_ck {e : expr} (h : CK e = some Tint) :
    CK (cast16signed e) = some Tint := by sel_ctor cast16signed
theorem select_ck (ty cond) {args : exprlist} {e1 e2 : expr}
    (ha : ckl ok ext env le args (type_of_condition cond) = true)
    (h1 : CK e1 = some ty) (h2 : CK e2 = some ty) : CK (select ty cond args e1 e2) = some ty := by
  sel_ctor select
@[simp] theorem singleoffloat_ck {e : expr} (h : CK e = some Tfloat) :
    CK (singleoffloat e) = some Tsingle := by sel_ctor singleoffloat
@[simp] theorem floatofsingle_ck {e : expr} (h : CK e = some Tsingle) :
    CK (floatofsingle e) = some Tfloat := by sel_ctor floatofsingle
@[simp] theorem intoffloat_ck {e : expr} (h : CK e = some Tfloat) :
    CK (intoffloat e) = some Tint := by sel_ctor intoffloat
@[simp] theorem intofsingle_ck {e : expr} (h : CK e = some Tsingle) :
    CK (intofsingle e) = some Tint := by sel_ctor intofsingle

section Cert
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

@[simp] theorem floatofint_ck {e : expr} (h : CK e = some Tint) :
    CK (floatofint e) = some Tfloat := by sel_ctor floatofint
@[simp] theorem intuoffloat_ck {e : expr} (h : CK e = some Tfloat) :
    CK (intuoffloat e) = some Tint := by sel_ctor intuoffloat
@[simp] theorem floatofintu_ck {e : expr} (h : CK e = some Tint) :
    CK (floatofintu e) = some Tfloat := by sel_ctor floatofintu
@[simp] theorem singleofint_ck {e : expr} (h : CK e = some Tint) :
    CK (singleofint e) = some Tsingle := by sel_ctor singleofint
@[simp] theorem intuofsingle_ck {e : expr} (h : CK e = some Tsingle) :
    CK (intuofsingle e) = some Tint := by sel_ctor intuofsingle
@[simp] theorem singleofintu_ck {e : expr} (h : CK e = some Tint) :
    CK (singleofintu e) = some Tsingle := by sel_ctor singleofintu
end Cert

theorem addrsymbol_ck (ctx id ofs) (h : ok id = true) :
    CK (addrsymbol ctx id ofs) = some Tlong := by sel_ctor addrsymbol
theorem addrstack_ck (ofs) : CK (addrstack ofs) = some Tlong := by sel_ctor addrstack

section Long
open CompCert4Lean.X86.SelectLong

@[simp] theorem longconst_ck (n) : CK (longconst n) = some Tlong := by sel_ctor longconst
@[simp] theorem intoflong_ck {e : expr} (h : CK e = some Tlong) : CK (intoflong e) = some Tint := by
  sel_ctor intoflong
@[simp] theorem longofint_ck {e : expr} (h : CK e = some Tint) : CK (longofint e) = some Tlong := by
  sel_ctor longofint
@[simp] theorem longofintu_ck {e : expr} (h : CK e = some Tint) :
    CK (longofintu e) = some Tlong := by sel_ctor longofintu
@[simp] theorem notl_ck {e : expr} (h : CK e = some Tlong) : CK (notl e) = some Tlong := by
  sel_ctor notl
@[simp] theorem andlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (andlimm n e) = some Tlong := by sel_ctor andlimm
@[simp] theorem andl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (andl e1 e2) = some Tlong := by sel_ctor andl
@[simp] theorem orlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (orlimm n e) = some Tlong := by sel_ctor orlimm
@[simp] theorem orl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (orl e1 e2) = some Tlong := by sel_ctor orl
@[simp] theorem xorlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (xorlimm n e) = some Tlong := by sel_ctor xorlimm
@[simp] theorem xorl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (xorl e1 e2) = some Tlong := by sel_ctor xorl
@[simp] theorem shllimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (shllimm e n) = some Tlong := by sel_ctor shllimm
@[simp] theorem shrluimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (shrluimm e n) = some Tlong := by sel_ctor shrluimm
@[simp] theorem shrlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (shrlimm e n) = some Tlong := by sel_ctor shrlimm
@[simp] theorem shll_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tint) :
    CK (shll e1 e2) = some Tlong := by sel_ctor shll
@[simp] theorem shrl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tint) :
    CK (shrl e1 e2) = some Tlong := by sel_ctor shrl
@[simp] theorem shrlu_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tint) :
    CK (shrlu e1 e2) = some Tlong := by sel_ctor shrlu
@[simp] theorem addlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (addlimm n e) = some Tlong := by
  unfold addlimm; split
  · exact h
  · generalize addlimm_match e = m; cases m <;> sel_auto
@[simp] theorem addl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (addl e1 e2) = some Tlong := by sel_ctor addl
@[simp] theorem negl_ck {e : expr} (h : CK e = some Tlong) : CK (negl e) = some Tlong := by
  sel_ctor negl
@[simp] theorem subl_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (subl e1 e2) = some Tlong := by sel_ctor subl
@[simp] theorem mullimm_base_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (mullimm_base n e) = some Tlong := by sel_ctor mullimm_base
@[simp] theorem mullimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (mullimm n e) = some Tlong := by sel_ctor mullimm
@[simp] theorem mull_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (mull e1 e2) = some Tlong := by sel_ctor mull
@[simp] theorem mullhu_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (mullhu e n) = some Tlong := by sel_ctor mullhu
@[simp] theorem mullhs_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (mullhs e n) = some Tlong := by sel_ctor mullhs
@[simp] theorem shrxlimm_ck (n) {e : expr} (h : CK e = some Tlong) :
    CK (shrxlimm e n) = some Tlong := by sel_ctor shrxlimm
@[simp] theorem divlu_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (divlu_base e1 e2) = some Tlong := by sel_ctor divlu_base
@[simp] theorem modlu_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (modlu_base e1 e2) = some Tlong := by sel_ctor modlu_base
@[simp] theorem divls_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (divls_base e1 e2) = some Tlong := by sel_ctor divls_base
@[simp] theorem modls_base_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (modls_base e1 e2) = some Tlong := by sel_ctor modls_base
@[simp] theorem cmplu_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (cmplu c e1 e2) = some Tint := by sel_ctor cmplu
@[simp] theorem cmpl_ck (c) {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (cmpl c e1 e2) = some Tint := by sel_ctor cmpl
@[simp] theorem longoffloat_ck {e : expr} (h : CK e = some Tfloat) :
    CK (longoffloat e) = some Tlong := by sel_ctor longoffloat
@[simp] theorem floatoflong_ck {e : expr} (h : CK e = some Tlong) :
    CK (floatoflong e) = some Tfloat := by sel_ctor floatoflong
@[simp] theorem longofsingle_ck {e : expr} (h : CK e = some Tsingle) :
    CK (longofsingle e) = some Tlong := by sel_ctor longofsingle
@[simp] theorem singleoflong_ck {e : expr} (h : CK e = some Tlong) :
    CK (singleoflong e) = some Tsingle := by sel_ctor singleoflong

end Long

section Helpers
open CompCert4Lean.Backend.SplitLong
variable [hf : helper_functions]

macro "sel_hf" f:ident : tactic => `(tactic| (unfold $f:ident; simp_all [ck, ckl, proj_sig_args, proj_sig_res, sig_f_l, sig_l_f, sig_l_s, proj_xtype]))

theorem longuoffloat_ck (hx : ext hf.i64_dtou sig_f_l = true) {e : expr} (h : CK e = some Tfloat) :
    CK (longuoffloat e) = some Tlong := by sel_hf longuoffloat
theorem floatoflongu_ck (hx : ext hf.i64_utod sig_l_f = true) {e : expr} (h : CK e = some Tlong) :
    CK (floatoflongu e) = some Tfloat := by sel_hf floatoflongu
theorem longuofsingle_ck (hx : ext hf.i64_dtou sig_f_l = true) {e : expr}
    (h : CK e = some Tsingle) : CK (longuofsingle e) = some Tlong := by
  unfold longuofsingle; exact longuoffloat_ck hx (floatofsingle_ck h)
theorem singleoflongu_ck (hx : ext hf.i64_utof sig_l_s = true) {e : expr}
    (h : CK e = some Tlong) : CK (singleoflongu e) = some Tsingle := by sel_hf singleoflongu

end Helpers

section Div
open CompCert4Lean.Backend.SelectDiv
variable (cfg : CompCert4Lean.Config.CompilerConfig)

@[simp] theorem divu_mul_ck (p m) (hl : le[0]? = some Tint) : CK (divu_mul p m) = some Tint := by
  sel_ctor divu_mul
@[simp] theorem mod_from_div_ck (n) {e : expr} (hl : le[0]? = some Tint) (h : CK e = some Tint) :
    CK (mod_from_div e n) = some Tint := by sel_ctor mod_from_div
@[simp] theorem divs_mul_ck (p m) (hl : le[0]? = some Tint) : CK (divs_mul p m) = some Tint := by
  sel_ctor divs_mul
@[simp] theorem divuimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (divuimm cfg e n) = some Tint := by sel_ctor divuimm
@[simp] theorem divu_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (divu cfg e1 e2) = some Tint := by sel_ctor divu
@[simp] theorem moduimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (moduimm cfg e n) = some Tint := by sel_ctor moduimm
@[simp] theorem modu_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (modu cfg e1 e2) = some Tint := by sel_ctor modu
@[simp] theorem divsimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (divsimm cfg e n) = some Tint := by sel_ctor divsimm
@[simp] theorem divs_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (divs cfg e1 e2) = some Tint := by sel_ctor divs
@[simp] theorem modsimm_ck (n) {e : expr} (h : CK e = some Tint) :
    CK (modsimm cfg e n) = some Tint := by sel_ctor modsimm
@[simp] theorem mods_ck {e1 e2 : expr} (h1 : CK e1 = some Tint) (h2 : CK e2 = some Tint) :
    CK (mods cfg e1 e2) = some Tint := by sel_ctor mods

section
variable [hf : CompCert4Lean.Backend.SplitLong.helper_functions]
@[simp] theorem modl_from_divl_ck (n) {e : expr} (hl : le[0]? = some Tlong)
    (h : CK e = some Tlong) : CK (modl_from_divl e n) = some Tlong := by sel_ctor modl_from_divl
@[simp] theorem divlu_mull_ck (p m) (hl : le[0]? = some Tlong) :
    CK (divlu_mull p m) = some Tlong := by sel_ctor divlu_mull
@[simp] theorem divls_mull_ck (p m) (hl : le[0]? = some Tlong) :
    CK (divls_mull p m) = some Tlong := by sel_ctor divls_mull
@[simp] theorem divlu_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (divlu cfg e1 e2) = some Tlong := by sel_ctor divlu
@[simp] theorem modlu_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (modlu cfg e1 e2) = some Tlong := by sel_ctor modlu
@[simp] theorem divls_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (divls cfg e1 e2) = some Tlong := by sel_ctor divls
@[simp] theorem modls_ck {e1 e2 : expr} (h1 : CK e1 = some Tlong) (h2 : CK e2 = some Tlong) :
    CK (modls cfg e1 e2) = some Tlong := by sel_ctor modls
end

section
variable [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
@[simp] theorem divfimm_ck (n) {e : expr} (h : CK e = some Tfloat) :
    CK (divfimm e n) = some Tfloat := by sel_ctor divfimm
@[simp] theorem divf_ck {e1 e2 : expr} (h1 : CK e1 = some Tfloat) (h2 : CK e2 = some Tfloat) :
    CK (divf e1 e2) = some Tfloat := by sel_ctor divf
@[simp] theorem divfsimm_ck (n) {e : expr} (h : CK e = some Tsingle) :
    CK (divfsimm e n) = some Tsingle := by sel_ctor divfsimm
@[simp] theorem divfs_ck {e1 e2 : expr} (h1 : CK e1 = some Tsingle) (h2 : CK e2 = some Tsingle) :
    CK (divfs e1 e2) = some Tsingle := by sel_ctor divfs
end

end Div

end Ctor


/-! ## Selection of expressions -/

section SelExpr

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions sig_f_l sig_l_f sig_l_s)
open CompCert4Lean.Backend.Cminortyping (type_constant type_unop type_binop)

variable {ok : ident → Bool} {ext : ident → signature → Bool} {env : ident → typ}
variable {le : List typ}

local notation "CK" => ck ok ext env le

/-- Globals whose address a Cminor expression takes. -/
def cmAddrs : Cminor.expr → List ident
  | .Evar _ => []
  | .Econst (.Oaddrsymbol id _) => [id]
  | .Econst _ => []
  | .Eunop _ a => cmAddrs a
  | .Ebinop _ a b => cmAddrs a ++ cmAddrs b
  | .Eload _ a => cmAddrs a

/-- The runtime helpers that Selection calls on x86-64 pass `ext`. -/
def HelpersOk (ext : ident → signature → Bool) [hf : helper_functions] : Prop :=
  ext hf.i64_dtou sig_f_l = true ∧ ext hf.i64_utod sig_l_f = true ∧
    ext hf.i64_utof sig_l_s = true

theorem addressing_ck (chunk) {e : expr} (h : CK e = some Tlong) :
    (globals_addressing (CompCert4Lean.X86.SelectOp.addressing chunk e).1).all ok = true ∧
    ckl ok ext env le (CompCert4Lean.X86.SelectOp.addressing chunk e).2
      (type_of_addressing (CompCert4Lean.X86.SelectOp.addressing chunk e).1) = true := by
  unfold CompCert4Lean.X86.SelectOp.addressing; (repeat' split) <;> sel_auto

@[simp] theorem load_ck (chunk) {e : expr} (h : CK e = some Tlong) :
    CK (load chunk e) = some (type_of_chunk chunk) := by
  have := addressing_ck (ok := ok) (ext := ext) (env := env) (le := le) chunk h
  unfold load
  revert this
  generalize CompCert4Lean.X86.SelectOp.addressing chunk e = p
  obtain ⟨m, a⟩ := p
  intro ⟨h1, h2⟩
  simp only [ck, h1, h2, Bool.and_self, guardT_true]

theorem sel_constant_ck (cfg : CompCert4Lean.Config.CompilerConfig) (c : Cminor.constant)
    (hc : ∀ id ofs, c = .Oaddrsymbol id ofs → ok id = true) :
    CK (sel_constant cfg c) = some (type_constant c) := by
  cases c <;> simp [sel_constant, type_constant]
  · sel_auto
  · sel_auto
  · sel_auto
  · exact addrsymbol_ck _ _ _ (hc _ _ rfl)
  · exact addrstack_ck _

theorem condexpr_of_expr_ck {e : expr} : ∀ {le : List typ}, ck ok ext env le e = some Tint →
    ckc ok ext env le (condexpr_of_expr e) = true := by
  refine condexpr_of_expr_ind
    (fun e c => ∀ {le : List typ}, ck ok ext env le e = some Tint → ckc ok ext env le c = true)
    ?_ ?_ ?_ ?_ e
  · intro _ c el _ le h
    simp_all [ck, ckc, isMove, type_of_operation, globals_operation]
  · intro _ a b c _ ihb ihc le h
    simp only [ck] at h
    split at h
    · rename_i t1 t2 ha hb hc
      obtain ⟨he, rfl⟩ := guardT_eq.mp h
      simp only [decide_eq_true_eq] at he; subst he
      simp [ckc, ha, ihb hb, ihc hc]
    · cases h
  · intro _ a b _ ihb le h
    simp only [ck] at h
    split at h
    · rename_i t1 ha
      simp [ckc, ha, ihb h]
    · cases h
  · intro _ x hx _ le h
    subst hx
    simp [ckc, ckl, h]

theorem condition_of_expr_ck {e : expr} (h : CK e = some Tint) :
    ckl ok ext env le (condition_of_expr e).2 (type_of_condition (condition_of_expr e).1) = true := by
  unfold condition_of_expr; split <;> sel_auto

theorem sel_select_ck (ty : typ) {c a b : expr} (hc : CK c = some Tint) (ha : CK a = some ty)
    (hb : CK b = some ty) : CK (sel_select ty c a b) = some ty := by
  unfold sel_select
  have := condition_of_expr_ck hc
  revert this
  generalize condition_of_expr c = p
  obtain ⟨cond, args⟩ := p
  intro hp
  dsimp only
  split
  · exact select_ck ty cond hp ha hb
  · simp [ck, condexpr_of_expr_ck hc, ha, hb]

variable [hf : helper_functions]
  [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  (cfg : CompCert4Lean.Config.CompilerConfig)

theorem sel_unop_ck (hx : HelpersOk ext) (op : Cminor.unary_operation) {e : expr} {t1 t2 : typ}
    (hop : type_unop op = (t1, t2)) (h : CK e = some t1) : CK (sel_unop op e) = some t2 := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  cases op <;> simp only [type_unop, Prod.mk.injEq] at hop <;> obtain ⟨rfl, rfl⟩ := hop <;>
    simp only [sel_unop]
  all_goals first
    | simp_all
    | exact longuoffloat_ck hx1 h
    | exact floatoflongu_ck hx2 h
    | exact longuofsingle_ck hx1 h
    | exact singleoflongu_ck hx3 h

theorem sel_binop_ck (op : Cminor.binary_operation) {e1 e2 : expr} {t1 t2 t : typ}
    (hop : type_binop op = ((t1, t2), t)) (h1 : CK e1 = some t1) (h2 : CK e2 = some t2) :
    CK (sel_binop cfg op e1 e2) = some t := by
  cases op <;> simp only [type_binop, Prod.mk.injEq] at hop <;> obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hop <;>
    simp_all [sel_binop]

theorem sel_expr_ck (hx : HelpersOk ext) {e : Cminor.expr} {t : typ}
    (hwt : Cminortyping.wt_expr env e t) (ha : ∀ id, id ∈ cmAddrs e → ok id = true) :
    ∀ le, ck ok ext env le (sel_expr cfg e) = some t := by
  revert ha
  induction hwt with
  | wt_Evar => intro _ le; simp [sel_expr, ck]
  | wt_Econst c =>
      intro ha le; simp only [sel_expr]
      exact sel_constant_ck cfg c (fun id ofs hc => ha id (by subst hc; simp [cmAddrs]))
  | wt_Eunop op a t1 t2 hop _ ih =>
      intro ha le; simp only [sel_expr]
      exact sel_unop_ck hx op hop (ih (fun id h => ha id (by simpa [cmAddrs] using h)) le)
  | wt_Ebinop op a b t1 t2 t3 hop _ _ ih1 ih2 =>
      intro ha le; simp only [sel_expr]
      exact sel_binop_ck cfg op hop (ih1 (fun id h => ha id (by simp [cmAddrs, h])) le)
        (ih2 (fun id h => ha id (by simp [cmAddrs, h])) le)
  | wt_Eload chunk a _ ih =>
      intro ha le; simp only [sel_expr]
      exact load_ck chunk (ih (fun id h => ha id (by simpa [cmAddrs] using h)) le)

end SelExpr

end CompCert4Lean.Backend.Selectiontyping
