import CompCert4Lean.Backend.CminorSeltyping
import CompCert4Lean.Backend.Selection
import CompCert4Lean.Backend.Cminortyping
import CompCert4Lean.Backend.RTLgentyping
import CompCert4Lean.Backend.Selectionproof
import CompCert4Lean.Backend.Inliningtyping

/-!
# Selection produces well-typed CminorSel

Selection maps a well-typed Cminor function to one that satisfies the
CminorSel judgement of `CminorSeltyping`. RTLgen then preserves typing
(`RTLgentyping`).

The smart constructors of SelectOp, SelectLong and SelectDiv match on the
shapes of their arguments. A type checker `ck` for CminorSel lets `simp`
discharge each shape case. `ck_sound` turns a successful check into the
judgement.

Cminor typing does not give everything the judgement needs. `SelPrem` adds
the rest: no helper's address is taken outside direct calls, direct calls
use the callee's declared signature, no `Stailcall`, and a call that
Selection turns into a builtin uses the builtin's signature. `SwitchOk`
bounds the switch oracle's jumptables. `selection_rtlgen_wt` composes
Selection with RTLgen into RTL well-typedness and runtime-call agreement.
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

/-! ## Builtin arguments -/

section Barg

variable (ok : ident → Bool) (ext : ident → signature → Bool) (env : ident → typ)

/-- The checker for builtin arguments, following `wt_barg`. -/
def ckb : builtin_arg expr → Option typ
  | .BA a => ck ok ext env [] a
  | .BA_int _ => some Tint
  | .BA_long _ => some Tlong
  | .BA_float _ => some Tfloat
  | .BA_single _ => some Tsingle
  | .BA_loadstack chunk _ => some (type_of_chunk chunk)
  | .BA_addrstack _ => some Tptr
  | .BA_loadglobal chunk id _ => guardT (ok id) (type_of_chunk chunk)
  | .BA_addrglobal id _ => guardT (ok id) Tptr
  | .BA_splitlong hi lo =>
      match ckb hi, ckb lo with
      | some _, some _ => some Tlong
      | _, _ => none
  | .BA_addptr a1 a2 =>
      match ckb a1, ckb a2 with
      | some _, some _ => some Tptr
      | _, _ => none

variable {ok ext env} {H : ident → signature → Prop}
  (hok : ∀ id, ok id = true → ∀ sg, ¬ H id sg) (hext : ∀ id sg, ext id sg = true → SigAgrees H id sg)
include hok hext

theorem ckb_sound : ∀ {b : builtin_arg expr} {t : typ}, ckb ok ext env b = some t →
    wt_barg env H b t ∧ (globals_of_builtin_arg b).all ok = true
  | .BA a, t, h => ⟨.wt_BA _ _ (ck_sound hok hext a h), rfl⟩
  | .BA_int _, t, h => by cases h; exact ⟨.wt_BA_int _, rfl⟩
  | .BA_long _, t, h => by cases h; exact ⟨.wt_BA_long _, rfl⟩
  | .BA_float _, t, h => by cases h; exact ⟨.wt_BA_float _, rfl⟩
  | .BA_single _, t, h => by cases h; exact ⟨.wt_BA_single _, rfl⟩
  | .BA_loadstack _ _, t, h => by cases h; exact ⟨.wt_BA_loadstack _ _, rfl⟩
  | .BA_addrstack _, t, h => by cases h; exact ⟨.wt_BA_addrstack _, rfl⟩
  | .BA_loadglobal _ id _, t, h => by
      obtain ⟨hid, rfl⟩ := guardT_eq.mp h
      exact ⟨.wt_BA_loadglobal _ _ _, by simp [globals_of_builtin_arg, hid]⟩
  | .BA_addrglobal id _, t, h => by
      obtain ⟨hid, rfl⟩ := guardT_eq.mp h
      exact ⟨.wt_BA_addrglobal _ _, by simp [globals_of_builtin_arg, hid]⟩
  | .BA_splitlong hi lo, t, h => by
      simp only [ckb] at h
      split at h
      · rename_i t1 t2 h1 h2
        cases h
        obtain ⟨w1, g1⟩ := ckb_sound h1
        obtain ⟨w2, g2⟩ := ckb_sound h2
        exact ⟨.wt_BA_splitlong _ _ _ _ w1 w2, by simp_all [globals_of_builtin_arg]⟩
      · cases h
  | .BA_addptr a1 a2, t, h => by
      simp only [ckb] at h
      split at h
      · rename_i t1 t2 h1 h2
        cases h
        obtain ⟨w1, g1⟩ := ckb_sound h1
        obtain ⟨w2, g2⟩ := ckb_sound h2
        exact ⟨.wt_BA_addptr _ _ _ _ w1 w2, by simp_all [globals_of_builtin_arg]⟩
      · cases h

end Barg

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

theorem builtin_arg_ckb {e : expr} {t : typ} (h : ck ok ext env [] e = some t) :
    ckb ok ext env (CompCert4Lean.X86.SelectOp.builtin_arg e) = some t := by
  unfold CompCert4Lean.X86.SelectOp.builtin_arg; (repeat' split) <;> (try unfold CompCert4Lean.X86.SelectOp.builtin_arg_addr) <;> (repeat' split) <;>
    simp_all [ckb] <;> sel_auto
  all_goals (obtain ⟨⟨h1, h2⟩, rfl⟩ := h; simp_all)

open CompCert4Lean.Common.Builtins in
theorem sel_known_builtin_ck (bf : builtin_function) {args : exprlist} {a : expr}
    (ha : ckl ok ext env le args (proj_sig_args (builtin_function_sig bf)) = true)
    (h : sel_known_builtin bf args = some a) :
    CK a = some (proj_sig_res (builtin_function_sig bf)) := by
  unfold sel_known_builtin at h
  split at h
  · rename_i b _
    unfold CompCert4Lean.X86.SelectOp.platform_builtin at h
    split at h <;> cases h <;>
      simp_all [builtin_function_sig, CompCert4Lean.X86.Builtins1.platform_builtin_sig,
        proj_sig_args, proj_sig_res, proj_xtype, ck, ckl, isMove, type_of_operation,
        globals_operation]
  · rename_i ty a1 a2 a3
    cases h
    have hs : builtin_function_sig (.BI_standard (.BI_select ty)) =
        { sig_args := [.Xint, inj_type ty, inj_type ty], sig_res := inj_type ty,
          sig_cc := cc_default } := rfl
    have hp : proj_xtype (inj_type ty) = ty := by cases ty <;> rfl
    rw [hs] at ha ⊢
    simp only [proj_sig_args, proj_sig_res, List.map, hp, ckl, Bool.and_eq_true,
      decide_eq_true_eq] at ha ⊢
    exact sel_select_ck ty (by simpa [proj_xtype] using ha.1) ha.2.1 ha.2.2.1
  · cases h
    have hs : builtin_function_sig (.BI_standard .BI_fabs) =
        { sig_args := [.Xfloat], sig_res := .Xfloat, sig_cc := cc_default } := rfl
    rw [hs] at ha ⊢
    simp_all [proj_sig_args, proj_sig_res, proj_xtype, ckl]
  · cases h
    have hs : builtin_function_sig (.BI_standard .BI_fabsf) =
        { sig_args := [.Xsingle], sig_res := .Xsingle, sig_cc := cc_default } := rfl
    rw [hs] at ha ⊢
    simp_all [proj_sig_args, proj_sig_res, proj_xtype, ckl]
  · cases h

theorem lowlong_ck {e : expr} (h : CK e = some Tlong) :
    CK (CompCert4Lean.Backend.SplitLong.lowlong e) = some Tint := by
  sel_ctor CompCert4Lean.Backend.SplitLong.lowlong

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

/-- The globals whose address `e` takes pass `ok`. -/
def AOk (ok : ident → Bool) (e : Cminor.expr) : Prop := ∀ id, id ∈ cmAddrs e → ok id = true

theorem sel_exprlist_ck (hx : HelpersOk ext) {al : List Cminor.expr} {tl : List typ}
    (hwt : list_forall2 (Cminortyping.wt_expr env) al tl) (ha : ∀ a, a ∈ al → AOk ok a) :
    ∀ le, ckl ok ext env le (sel_exprlist cfg al) tl = true := by
  induction hwt with
  | nil => intro le; simp [sel_exprlist, ckl]
  | cons a t h1 _ ih =>
      intro le
      simp only [sel_exprlist, ckl, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨sel_expr_ck cfg hx h1 (ha a (by simp)) le,
        ih (fun b hb => ha b (by simp [hb])) le⟩

theorem sel_builtin_args_ckb (hx : HelpersOk ext) {al : List Cminor.expr} {tl : List typ}
    (hwt : list_forall2 (Cminortyping.wt_expr env) al tl) (ha : ∀ a, a ∈ al → AOk ok a) :
    ∀ cs, list_forall2 (fun b t => ckb ok ext env b = some t) (sel_builtin_args cfg al cs) tl := by
  induction hwt with
  | nil => intro cs; simp only [sel_builtin_args]; exact .nil _
  | cons a t h1 _ ih =>
      intro cs
      simp only [sel_builtin_args]
      refine .cons _ _ ?_ (ih (fun b hb => ha b (by simp [hb])) _)
      have he := sel_expr_ck cfg hx h1 (ha a (by simp)) []
      simp only [sel_builtin_arg]
      split
      · exact builtin_arg_ckb he
      · exact he

theorem sel_select_expr_ck (hx : HelpersOk ext) (ty : typ) {c a b : Cminor.expr}
    (hc : Cminortyping.wt_expr env c Tint) (hca : AOk ok c)
    (ha : Cminortyping.wt_expr env a ty) (haa : AOk ok a)
    (hb : Cminortyping.wt_expr env b ty) (hba : AOk ok b) :
    CK (sel_select_expr cfg ty c a b) = some ty := by
  unfold sel_select_expr
  have := condition_of_expr_ck (sel_expr_ck cfg hx hc hca le)
  revert this
  generalize condition_of_expr (sel_expr cfg c) = p
  obtain ⟨cond, args⟩ := p
  intro hp
  exact select_ck ty cond hp (sel_expr_ck cfg hx ha haa le) (sel_expr_ck cfg hx hb hba le)

end SelExpr


/-! ## Selection of statements -/

section SelStmt

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions)
open CompCert4Lean.Common.Switch

/-- Every jumptable of `t` fits RTL's `wt_Ijumptable` bound. -/
def TreeBounded : comptree → Prop
  | .CTaction _ => True
  | .CTifeq _ _ t => TreeBounded t
  | .CTiflt _ t1 t2 => TreeBounded t1 ∧ TreeBounded t2
  | .CTjumptable _ _ tbl t =>
      ZArith.BinInt.Z.le
        (ZArith.BinInt.Z.mul (list_length_z tbl) (ZArith.BinInt.Z.of_nat 4))
        CompCert4Lean.Lib.Integers.Int.max_unsigned ∧ TreeBounded t

/-- The switch compiler's validated trees have bounded jumptables. Validation
checks the table entries but not the table length. -/
def SwitchOk (oracle : SelectionOracle) : Prop :=
  ∀ m dfl cases, validate_switch m dfl cases (compile_switch oracle m dfl cases) = true →
    TreeBounded (compile_switch oracle m dfl cases)

variable {ok : ident → Bool} {ext : ident → signature → Bool} {env : ident → typ}
  {H : ident → signature → Prop}
  (hok : ∀ id, ok id = true → ∀ sg, ¬ H id sg) (hext : ∀ id sg, ext id sg = true → SigAgrees H id sg)
include hok hext

theorem sel_switch_wt {T : typ} {mk_eq mk_ltu mk_sub : expr → Z → expr} {mk_int : expr → expr}
    (heq : ∀ le e n, ck ok ext env le e = some T → ck ok ext env le (mk_eq e n) = some Tint)
    (hltu : ∀ le e n, ck ok ext env le e = some T → ck ok ext env le (mk_ltu e n) = some Tint)
    (hsub : ∀ le e n, ck ok ext env le e = some T → ck ok ext env le (mk_sub e n) = some T)
    (hint : ∀ le e, ck ok ext env le e = some T → ck ok ext env le (mk_int e) = some Tint) :
    ∀ (t : comptree), TreeBounded t → ∀ {le : List typ} {arg : Nat}, le[arg]? = some T →
      wt_exitexpr env H le (sel_switch mk_eq mk_ltu mk_sub mk_int arg t)
  | .CTaction _, _, le, arg, _ => by simp only [sel_switch]; exact .wt_XEexit _ _
  | .CTifeq key act t, hb, le, arg, ha => by
      simp only [sel_switch]
      have hv : ck ok ext env le (.Eletvar arg) = some T := by simpa [ck] using ha
      exact .wt_XEcondition _ _ _ _
        (ckc_sound hok hext _ (condexpr_of_expr_ck (heq _ _ key hv))) (.wt_XEexit _ _)
        (sel_switch_wt heq hltu hsub hint t hb ha)
  | .CTiflt key t1 t2, hb, le, arg, ha => by
      simp only [sel_switch]
      have hv : ck ok ext env le (.Eletvar arg) = some T := by simpa [ck] using ha
      exact .wt_XEcondition _ _ _ _
        (ckc_sound hok hext _ (condexpr_of_expr_ck (hltu _ _ key hv)))
        (sel_switch_wt heq hltu hsub hint t1 hb.1 ha) (sel_switch_wt heq hltu hsub hint t2 hb.2 ha)
  | .CTjumptable ofs sz tbl t, hb, le, arg, ha => by
      simp only [sel_switch]
      have hv : ck ok ext env le (.Eletvar arg) = some T := by simpa [ck] using ha
      have h0 : ck ok ext env (T :: le) (.Eletvar 0) = some T := by simp [ck]
      refine .wt_XElet _ _ _ T (ck_sound hok hext _ (hsub _ _ ofs hv)) ?_
      exact .wt_XEcondition _ _ _ _
        (ckc_sound hok hext _ (condexpr_of_expr_ck (hltu _ _ sz h0)))
        (.wt_XEjumptable _ _ _ (ck_sound hok hext _ (hint _ _ h0)) hb.1)
        (sel_switch_wt heq hltu hsub hint t hb.2 (by simpa using ha))

theorem sel_switch_int_wt {t : comptree} (hb : TreeBounded t) {le : List typ} {arg : Nat}
    (ha : le[arg]? = some Tint) : wt_exitexpr env H le (sel_switch_int arg t) :=
  sel_switch_wt hok hext (fun _ _ _ h => comp_ck _ h (by sel_auto))
    (fun _ _ _ h => compu_ck _ h (by sel_auto)) (fun _ _ _ h => sub_ck h (by sel_auto))
    (fun _ _ h => h) t hb ha

theorem sel_switch_long_wt {t : comptree} (hb : TreeBounded t) {le : List typ} {arg : Nat}
    (ha : le[arg]? = some Tlong) : wt_exitexpr env H le (sel_switch_long arg t) :=
  sel_switch_wt hok hext (fun _ _ _ h => cmpl_ck _ h (longconst_ck _))
    (fun _ _ _ h => cmplu_ck _ h (longconst_ck _)) (fun _ _ _ h => subl_ck h (longconst_ck _))
    (fun _ _ h => lowlong_ck h) t hb ha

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

omit hok hext in
/-- The callee of a call with signature `sg`: a direct call (`Selection`
calls the symbol, so its address is not taken) needs the callee's declared
signatures to agree with `sg`; any other callee takes no helper's address. -/
def CallOk (ok : ident → Bool) (ext : ident → signature → Bool) (sg : signature)
    (fn : Cminor.expr) : Prop :=
  match expr_is_addrof_ident fn with
  | some id => ext id sg = true
  | none => AOk ok fn

omit hok hext in
/-- What Selection needs of a Cminor statement beyond Cminor typing: no
helper's address is taken outside direct calls, direct calls use the
callee's declared signature, no tail call (Cshmgen emits none), and a call
that Selection turns into a builtin uses the builtin's signature. -/
def SelPrem (ok : ident → Bool) (ext : ident → signature → Bool)
    (dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef) : Cminor.stmt → Prop
  | .Sskip => True
  | .Sassign _ a => AOk ok a
  | .Sstore _ a b => AOk ok a ∧ AOk ok b
  | .Scall _ sg fn args => CallOk ok ext sg fn ∧ (∀ a, a ∈ args → AOk ok a) ∧
      ∀ ef, classify_call dm fn = .Call_builtin ef → ef_sig ef = sg
  | .Stailcall _ _ _ => False
  | .Sbuiltin _ _ args => ∀ a, a ∈ args → AOk ok a
  | .Sseq s1 s2 => SelPrem ok ext dm s1 ∧ SelPrem ok ext dm s2
  | .Sifthenelse a s1 s2 => AOk ok a ∧ SelPrem ok ext dm s1 ∧ SelPrem ok ext dm s2
  | .Sloop s => SelPrem ok ext dm s
  | .Sblock s => SelPrem ok ext dm s
  | .Sexit _ => True
  | .Sswitch _ a _ _ => AOk ok a
  | .Sreturn none => True
  | .Sreturn (some a) => AOk ok a
  | .Slabel _ s => SelPrem ok ext dm s
  | .Sgoto _ => True

omit hok hext in
theorem classify_assign {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef} {tret : xtype} :
    ∀ {s : Cminor.stmt} {id : ident} {a : Cminor.expr}, classify_stmt s = .SCassign id a →
      Cminortyping.wt_stmt env tret s → SelPrem ok ext dm s →
      Cminortyping.wt_expr env a (env id) ∧ AOk ok a
  | .Sassign id' a', id, a, h, hwt, hp => by
      have he : id' = id ∧ a' = a := by
        unfold classify_stmt at h
        split at h
        · split at h
          · cases h
          · cases h; exact ⟨rfl, rfl⟩
        · cases h; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := he
      cases hwt with
      | wt_Sassign _ _ hw => exact ⟨hw, hp⟩
  | .Sseq s1 s2, id, a, h, hwt, hp => by
      cases hwt with
      | wt_Sseq _ _ w1 w2 =>
      cases h1 : classify_stmt s1 <;> cases h2 : classify_stmt s2 <;>
        simp only [classify_stmt, h1, h2, reduceCtorEq] at h
      · exact classify_assign (h2.trans h) w2 hp.2
      · exact classify_assign (h1.trans h) w1 hp.1
  | .Sskip, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sstore .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Scall .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Stailcall .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sifthenelse .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sloop _, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sblock _, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sexit _, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sswitch .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sreturn _, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Slabel .., _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sgoto _, _, _, h, _, _ => by simp [classify_stmt] at h
  | .Sbuiltin optid ef args, _, _, h, _, _ => by
      cases optid <;> cases ef <;> simp [classify_stmt] at h

omit hok hext in
theorem aok_var (id : ident) : AOk ok (.Evar id) := fun _ h => by simp [cmAddrs] at h

theorem if_conversion_base_wt (hx : HelpersOk ext) {oracle : SelectionOracle}
    {ki : Cminortyping.known_idents} {cond a b : Cminor.expr} {id : ident} {k s' : stmt} {tret : xtype}
    (h : if_conversion_base cfg oracle ki env cond id a b k = some s')
    (hc : Cminortyping.wt_expr env cond Tint) (hca : AOk ok cond)
    (ha : Cminortyping.wt_expr env a (env id)) (haa : AOk ok a)
    (hb : Cminortyping.wt_expr env b (env id)) (hba : AOk ok b) :
    wt_stmt cfg env H tret s' := by
  unfold if_conversion_base at h
  simp only [] at h
  split at h
  · cases h
    exact .wt_Sassign _ _ (ck_sound hok hext _ (sel_select_expr_ck cfg hx _ hc hca ha haa hb hba))
  · cases h

theorem if_conversion_wt (hx : HelpersOk ext) {oracle : SelectionOracle}
    {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef}
    {ki : Cminortyping.known_idents} {cond : Cminor.expr} {ifso ifnot : Cminor.stmt} {k s' : stmt}
    {tret : xtype}
    (h : if_conversion cfg oracle ki env cond ifso ifnot k = some s')
    (hc : Cminortyping.wt_expr env cond Tint) (hca : AOk ok cond)
    (h1 : Cminortyping.wt_stmt env tret ifso) (p1 : SelPrem ok ext dm ifso)
    (h2 : Cminortyping.wt_stmt env tret ifnot) (p2 : SelPrem ok ext dm ifnot) :
    wt_stmt cfg env H tret s' := by
  unfold if_conversion at h
  split at h
  · rename_i id a _ hn
    obtain ⟨w, wa⟩ := classify_assign hn h2 p2
    exact if_conversion_base_wt hok hext cfg hx h hc hca (.wt_Evar _ _) (aok_var _) w wa
  · rename_i id a hs _
    obtain ⟨w, wa⟩ := classify_assign hs h1 p1
    exact if_conversion_base_wt hok hext cfg hx h hc hca w wa (.wt_Evar _ _) (aok_var _)
  · rename_i id1 a1 id2 a2 hs hn
    split at h
    · rename_i he _
      subst he
      obtain ⟨w1, wa1⟩ := classify_assign hs h1 p1
      obtain ⟨w2, wa2⟩ := classify_assign hn h2 p2
      exact if_conversion_base_wt hok hext cfg hx h hc hca w1 wa1 w2 wa2
    · cases h
  · cases h

theorem bargs_of_ckb {bs : List (builtin_arg expr)} {tl : List typ}
    (L : list_forall2 (fun b t => ckb ok ext env b = some t) bs tl) :
    NoHelper H (globals_of_builtin_args bs) ∧ list_forall2 (wt_barg env H) bs tl ∧
      ∀ b, b ∈ bs → ∃ t, wt_barg env H b t := by
  induction L with
  | nil => exact ⟨by simp [NoHelper, globals_of_builtin_args], .nil _, by simp⟩
  | @cons b bs' t _ hb _ ih =>
      obtain ⟨w, g⟩ := ckb_sound hok hext hb
      obtain ⟨g', L', E'⟩ := ih
      refine ⟨?_, .cons _ _ w L', ?_⟩
      · intro id hid sg hH
        have : id ∈ globals_of_builtin_arg b ∨ id ∈ globals_of_builtin_args bs' := by
          simpa [globals_of_builtin_args] using hid
        rcases this with h | h
        · exact hok id (List.all_eq_true.mp g id h) sg hH
        · exact g' id h sg hH
      · intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | h
        · exact ⟨t, w⟩
        · exact E' b' h

theorem sel_builtin_default_wt (hx : HelpersOk ext) {optid : Option ident}
    {ef : external_function} {args : List Cminor.expr} {tret : xtype}
    (hwt : list_forall2 (Cminortyping.wt_expr env) args (proj_sig_args (ef_sig ef)))
    (hres : Cminortyping.wt_opt_assign env optid (ef_sig ef).sig_res)
    (ha : ∀ a, a ∈ args → AOk ok a) :
    wt_stmt cfg env H tret (sel_builtin_default cfg optid ef args) := by
  unfold sel_builtin_default
  obtain ⟨g, L, E⟩ := bargs_of_ckb hok hext (sel_builtin_args_ckb cfg hx hwt ha _)
  refine .wt_Sbuiltin _ _ _ ⟨g, ?_⟩ ?_
  · split
    · exact E
    · exact E
    · exact L
  · cases optid with
    | none => exact trivial
    | some id => exact hres.symm

open CompCert4Lean.Common.Builtins in
theorem sel_builtin_wt (hx : HelpersOk ext) {optid : Option ident}
    {ef : external_function} {args : List Cminor.expr} {tret : xtype}
    (hwt : list_forall2 (Cminortyping.wt_expr env) args (proj_sig_args (ef_sig ef)))
    (hres : Cminortyping.wt_opt_assign env optid (ef_sig ef).sig_res)
    (ha : ∀ a, a ∈ args → AOk ok a) :
    wt_stmt cfg env H tret (sel_builtin cfg optid ef args) := by
  unfold sel_builtin
  split
  · rename_i name sg
    split
    · rename_i bf hbf
      have hsig := lookup_builtin_function_sig name sg bf hbf
      cases optid with
      | none => exact .wt_Sseq _ _ .wt_Sskip .wt_Sskip
      | some id =>
          simp only
          split
          · rename_i a hk
            have hl := sel_exprlist_ck cfg hx hwt ha []
            simp only [ef_sig] at hl hres
            rw [← hsig] at hl
            have := sel_known_builtin_ck bf hl hk
            rw [hsig] at this
            refine .wt_Sassign _ _ (ck_sound hok hext _ ?_)
            rw [this]; simp only [Cminortyping.wt_opt_assign] at hres
            exact congrArg some hres
          · exact sel_builtin_default_wt hok hext cfg hx hwt hres ha
    · exact sel_builtin_default_wt hok hext cfg hx hwt hres ha
  · exact sel_builtin_default_wt hok hext cfg hx hwt hres ha

omit hok hext in
theorem classify_call_imm {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef}
    {fn : Cminor.expr} {id : ident} (h : classify_call dm fn = .Call_imm id) :
    expr_is_addrof_ident fn = some id := by
  unfold classify_call at h
  split at h
  · cases h
  · rename_i id' hid
    have : id' = id := by
      split at h
      · split at h <;> cases h; rfl
      · cases h; rfl
    subst this
    exact hid

omit hok hext in
theorem classify_call_default {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef}
    {fn : Cminor.expr} (h : classify_call dm fn = .Call_default) :
    expr_is_addrof_ident fn = none := by
  unfold classify_call at h
  split at h
  · assumption
  · split at h
    · split at h <;> cases h
    · cases h

theorem sel_stmt_wt (hx : HelpersOk ext) {oracle : SelectionOracle} (hsw : SwitchOk oracle)
    {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef} {ki : Cminortyping.known_idents}
    {tret : xtype} :
    ∀ (s : Cminor.stmt) {k s' : stmt}, Cminortyping.wt_stmt env tret s → SelPrem ok ext dm s →
      sel_stmt cfg oracle dm ki env s k = .OK s' → wt_stmt cfg env H tret s'
  | .Sskip, k, s', _, _, h => by
      simp only [sel_stmt] at h; cases h; exact .wt_Sskip
  | .Sassign id e, k, s', hwt, hp, h => by
      simp only [sel_stmt] at h; cases h
      cases hwt with
      | wt_Sassign _ _ hw => exact .wt_Sassign _ _ (ck_sound hok hext _ (sel_expr_ck cfg hx hw hp []))
  | .Sstore chunk a b, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sstore _ _ _ wa wb =>
      have ha := addressing_ck (ok := ok) (ext := ext) (env := env) (le := []) chunk
        (sel_expr_ck cfg hx wa hp.1 [])
      simp only [sel_stmt] at h
      revert ha h
      generalize CompCert4Lean.X86.SelectOp.addressing chunk (sel_expr cfg a) = p
      obtain ⟨m, al⟩ := p
      intro h ⟨h1, h2⟩
      cases h
      exact .wt_Sstore _ _ _ _ (noHelper_of_all hok h1) (ckl_sound hok hext _ h2)
        (ck_sound hok hext _ (sel_expr_ck cfg hx wb hp.2 []))
  | .Scall optid sg fn args, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Scall _ _ _ _ wfn wargs wopt =>
      simp only [sel_stmt] at h; cases h
      obtain ⟨pfn, pargs, pbi⟩ := hp
      have hl := ckl_sound hok hext _ (sel_exprlist_ck cfg hx wargs pargs [])
      have hopt : wt_optid env optid sg := by
        cases optid with
        | none => exact trivial
        | some id => exact wopt.symm
      split
      · rename_i hc
        have pfn' : AOk ok fn := by
          unfold CallOk at pfn; rw [classify_call_default hc] at pfn; exact pfn
        exact .wt_Scall _ _ _ _ (ck_sound hok hext _ (sel_expr_ck cfg hx wfn pfn' [])) hl hopt
      · rename_i id hc
        refine .wt_Scall _ _ _ _ ?_ hl hopt
        unfold CallOk at pfn; rw [classify_call_imm hc] at pfn
        exact hext id sg pfn
      · rename_i ef hc
        have he := pbi ef hc
        subst he
        exact sel_builtin_wt hok hext cfg hx wargs wopt pargs
  | .Stailcall _ _ _, _, _, _, hp, _ => hp.elim
  | .Sbuiltin optid ef args, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sbuiltin _ _ _ wargs wres =>
      simp only [sel_stmt] at h; cases h
      exact sel_builtin_wt hok hext cfg hx wargs wres hp
  | .Sseq s1 s2, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sseq _ _ w1 w2 =>
      simp only [sel_stmt] at h
      split at h
      · cases h
      · rename_i s2' h2
        split at h
        · cases h
        · rename_i s1' h1
          cases h
          exact .wt_Sseq _ _ (sel_stmt_wt hx hsw s1 w1 hp.1 h1) (sel_stmt_wt hx hsw s2 w2 hp.2 h2)
  | .Sifthenelse e s1 s2, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sifthenelse _ _ _ we w1 w2 =>
      simp only [sel_stmt] at h
      split at h
      · rename_i s0 hc
        cases h
        exact if_conversion_wt hok hext cfg hx hc we hp.1 w1 hp.2.1 w2 hp.2.2
      · split at h
        · rename_i a b h1 h2
          cases h
          exact .wt_Sifthenelse _ _ _
            (ckc_sound hok hext _ (condexpr_of_expr_ck (sel_expr_ck cfg hx we hp.1 [])))
            (sel_stmt_wt hx hsw s1 w1 hp.2.1 h1) (sel_stmt_wt hx hsw s2 w2 hp.2.2 h2)
        · cases h
        · cases h
  | .Sloop body, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sloop _ w =>
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h; exact .wt_Sloop _ (sel_stmt_wt hx hsw body w hp hb)
      · cases h
  | .Sblock body, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sblock _ w =>
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h; exact .wt_Sblock _ (sel_stmt_wt hx hsw body w hp hb)
      · cases h
  | .Sexit n, k, s', _, _, h => by
      simp only [sel_stmt] at h; cases h; exact .wt_Sexit _
  | .Sswitch isLong e cases dfl, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sswitch _ _ _ _ we =>
      cases isLong
      · simp only [sel_stmt] at h
        split at h
        · rename_i hv
          cases h
          exact .wt_Sswitch _ (.wt_XElet _ _ _ Tint
            (ck_sound hok hext _ (sel_expr_ck cfg hx we hp []))
            (sel_switch_int_wt hok hext (hsw _ _ _ hv) (by simp)))
        · cases h
      · simp only [sel_stmt] at h
        split at h
        · rename_i hv
          cases h
          exact .wt_Sswitch _ (.wt_XElet _ _ _ Tlong
            (ck_sound hok hext _ (sel_expr_ck cfg hx we hp []))
            (sel_switch_long_wt hok hext (hsw _ _ _ hv) (by simp)))
        · cases h
  | .Sreturn none, k, s', _, _, h => by
      simp only [sel_stmt] at h; cases h; exact .wt_Sreturn_none
  | .Sreturn (some e), k, s', hwt, hp, h => by
      cases hwt with
      | wt_Sreturn_some _ we =>
      simp only [sel_stmt] at h; cases h
      exact .wt_Sreturn_some _ (ck_sound hok hext _ (sel_expr_ck cfg hx we hp []))
  | .Slabel lbl body, k, s', hwt, hp, h => by
      cases hwt with
      | wt_Slabel _ _ w =>
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h; exact .wt_Slabel _ _ (sel_stmt_wt hx hsw body w hp hb)
      · cases h
  | .Sgoto lbl, k, s', _, _, h => by
      simp only [sel_stmt] at h; cases h; exact .wt_Sgoto _

end SelStmt


/-! ## Selection of functions and programs -/

section SelProg

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions)
open CompCert4Lean.Common.Errors (res)

variable {ok : ident → Bool} {ext : ident → signature → Bool} {H : ident → signature → Prop}
  (hok : ∀ id, ok id = true → ∀ sg, ¬ H id sg) (hext : ∀ id sg, ext id sg = true → SigAgrees H id sg)
include hok hext

variable
  [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  (cfg : CompCert4Lean.Config.CompilerConfig)

theorem sel_function_wt {oracle : SelectionOracle} (hsw : SwitchOk oracle)
    {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef} {hf : helper_functions}
    (hx : HelpersOk (hf := hf) ext) {f : Cminor.function} {f' : CminorSel.function}
    (hp : SelPrem ok ext dm f.fn_body) (h : sel_function cfg oracle dm hf f = .OK f') :
    ∃ env, wt_function cfg env H f' := by
  unfold sel_function at h
  dsimp only at h
  split at h
  · cases h
  · rename_i env htf
    split at h
    · cases h
    · rename_i body hb
      cases h
      cases Cminortyping.type_function_sound f env htf with
      | wt_function_intro _ hparams hbody =>
        exact ⟨env, ⟨hparams, sel_stmt_wt (hf := hf) hok hext cfg hx hsw _ hbody hp hb⟩⟩

theorem sel_program_wt {oracle : SelectionOracle} (hsw : SwitchOk oracle) {p : Cminor.program}
    {p' : CminorSel.program}
    (hx : ∀ hf, get_helpers (prog_defmap p) = .OK hf → HelpersOk (hf := hf) ext)
    (hp : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → SelPrem ok ext (prog_defmap p) f.fn_body)
    (h : sel_program cfg oracle p = .OK p') :
    ∀ i f', (i, Gfun (Internal f')) ∈ p'.prog_defs → ∃ env, wt_function cfg env H f' := by
  unfold sel_program at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf hgh
    unfold transform_partial_program transform_partial_program2 at h
    cases hd : transf_globdefs (fun _ f => sel_fundef cfg oracle (prog_defmap p) hf f)
        (fun _ v => (Common.Errors.OK v : res Unit)) p.prog_defs with
    | Error _ => simp [hd] at h
    | OK defs =>
        simp [hd] at h
        cases h
        intro i f' hm
        obtain ⟨fd, hin, hfd⟩ := RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
        cases fd with
        | External ef =>
            simp only [sel_fundef, transf_partial_fundef] at hfd
            cases hfd
        | Internal f =>
            simp only [sel_fundef, transf_partial_fundef] at hfd
            cases hf' : sel_function cfg oracle (prog_defmap p) hf f with
            | Error _ => simp [hf'] at hfd
            | OK g =>
                simp [hf'] at hfd
                cases hfd
                exact sel_function_wt hok hext cfg hsw (hx hf hgh) (hp i f hin) hf'

end SelProg


/-! ## The RTL program reaching the RTL passes

Selection followed by RTLgen yields a well-typed RTL program whose runtime
calls agree with their declarations (`RuntimeCalls.RuntimeCallsAgree`), the
input `CompilerTyping.rtlPrefix_wt_of_agree` expects. -/

section Entry

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions sig_f_l sig_l_f sig_l_s)
open CompCert4Lean.Common.Errors (res OK)

/-- `id` is declared in the Cminor program as a runtime helper with `sg`. -/
def CIsHelper (p : Cminor.program) (id : ident) (sg : signature) : Prop :=
  ∃ name, (id, Gfun (External (EF_runtime name sg))) ∈ p.prog_defs

open Classical in
/-- The globals that are not runtime helpers. -/
noncomputable def notHelper (p : Cminor.program) (id : ident) : Bool :=
  decide (∀ sg, ¬ CIsHelper p id sg)

open Classical in
/-- The external calls whose signature is every one declared for the callee. -/
noncomputable def agreesExt (p : Cminor.program) (id : ident) (sg : signature) : Bool :=
  decide (SigAgrees (CIsHelper p) id sg)

/-- What the Cminor program must satisfy for Selection and RTLgen to produce
a well-typed RTL program with agreeing runtime calls.

`helpers` asks that the `__compcert_i64_*` helpers Selection itself calls
have a single declared signature. `funs` asks that no helper's address is
taken except as the callee of a direct call, and that direct calls (for
instance C2C's calls to the `__compcert_va_*` helpers) use the callee's
declared signature; `vars` excludes helper addresses in initializers. `funs`
also asks for no `Stailcall` (Cshmgen emits none) and for builtin calls
through a function pointer to use the builtin's signature, which the
frontend does not guarantee (a call through a cast of a builtin's address).
`switch` bounds the jumptables of the external switch compiler. -/
structure SelectionPremises (oracle : SelectionOracle) (p : Cminor.program) : Prop where
  helpers : ∀ hf, get_helpers (prog_defmap p) = .OK hf → HelpersOk (hf := hf) (agreesExt p)
  funs : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs →
    SelPrem (notHelper p) (agreesExt p) (prog_defmap p) f.fn_body
  vars : ∀ i v, (i, Gvar v) ∈ p.prog_defs →
    ∀ id ofs, Init_addrof id ofs ∈ v.gvar_init → ∀ sg, ¬ CIsHelper p id sg
  switch : SwitchOk oracle

theorem ext_of_transf {A B V : Type} {tf : A → res B}
    {defs : List (ident × globdef (fundef A) V)} {defs' : List (ident × globdef (fundef B) V)}
    (hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res V)) defs = OK defs')
    {i : ident} {ef : external_function} (hm : (i, Gfun (External ef)) ∈ defs') :
    (i, Gfun (External ef)) ∈ defs := by
  obtain ⟨fd, hin, hfd⟩ := RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  cases fd with
  | Internal f =>
      simp only [transf_partial_fundef] at hfd
      split at hfd <;> cases hfd
  | External ef' =>
      simp only [transf_partial_fundef] at hfd
      cases hfd
      exact hin

theorem transform_partial_ext {A B V : Type} {tf : A → res B} {p : program (fundef A) V}
    {p' : program (fundef B) V} (h : transform_partial_program (transf_partial_fundef tf) p = OK p')
    {i : ident} {ef : external_function} (hm : (i, Gfun (External ef)) ∈ p'.prog_defs) :
    (i, Gfun (External ef)) ∈ p.prog_defs := by
  unfold transform_partial_program transform_partial_program2 at h
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res V)) p.prog_defs with
  | Error _ => simp [hd] at h
  | OK defs =>
      simp [hd] at h
      cases h
      exact ext_of_transf hd hm

theorem transform_partial_var {A B V : Type} {tf : A → res B} {p : program (fundef A) V}
    {p' : program (fundef B) V} (h : transform_partial_program (transf_partial_fundef tf) p = OK p')
    {i : ident} {w : globvar V} (hm : (i, Gvar w) ∈ p'.prog_defs) :
    ∃ v, (i, Gvar v) ∈ p.prog_defs ∧ w.gvar_init = v.gvar_init := by
  unfold transform_partial_program transform_partial_program2 at h
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res V)) p.prog_defs with
  | Error _ => simp [hd] at h
  | OK defs =>
      simp [hd] at h
      cases h
      exact Inliningtyping.transf_globdefs_var_mem _ _ _ _ hd i w hm

variable
  [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  (cfg : CompCert4Lean.Config.CompilerConfig)

/-- Selection then RTLgen yield a well-typed RTL program whose runtime calls
agree with their declarations. -/
theorem selection_rtlgen_wt {oracle : SelectionOracle} {p : Cminor.program}
    {ps : CminorSel.program} {pr : RTL.program} (hpre : SelectionPremises oracle p)
    (hs : sel_program cfg oracle p = .OK ps) (hr : RTLgen.transl_program ps = .OK pr) :
    RTLtyping.wt_program cfg pr ∧ RuntimeCalls.RuntimeCallsAgree pr := by
  -- Helpers of the RTL program are helpers of the Cminor program.
  have hps : ∀ id ef, (id, Gfun (External ef)) ∈ ps.prog_defs →
      (id, Gfun (External ef)) ∈ p.prog_defs := by
    intro id ef hm
    unfold sel_program at hs
    dsimp only at hs
    split at hs
    · cases hs
    · exact transform_partial_ext hs hm
  have htr : ∀ id sg, RuntimeCalls.IsHelper pr id sg → CIsHelper p id sg := by
    rintro id sg ⟨name, hm⟩
    exact ⟨name, hps _ _ (transform_partial_ext hr hm)⟩
  have hok : ∀ id, notHelper p id = true → ∀ sg, ¬ RuntimeCalls.IsHelper pr id sg := by
    intro id h sg hH
    simp only [notHelper, decide_eq_true_eq] at h
    exact h sg (htr id sg hH)
  have hext : ∀ id sg, agreesExt p id sg = true → SigAgrees (RuntimeCalls.IsHelper pr) id sg := by
    intro id sg h sg' hH
    simp only [agreesExt, decide_eq_true_eq] at h
    exact h sg' (htr id sg' hH)
  have hsel := sel_program_wt hok hext cfg hpre.switch hpre.helpers hpre.funs hs
  obtain ⟨hwt, hfa⟩ := RTLgentyping.transl_program_wt (cfg := cfg) hsel hr
  refine ⟨hwt, ⟨hfa, ?_⟩⟩
  intro i w hm id ofs hin sg hH
  obtain ⟨v1, hm1, he1⟩ := transform_partial_var hr hm
  have hm0 : ∃ v, (i, Gvar v) ∈ p.prog_defs ∧ w.gvar_init = v.gvar_init := by
    unfold sel_program at hs
    dsimp only at hs
    split at hs
    · cases hs
    · obtain ⟨v0, hm0, he0⟩ := transform_partial_var hs hm1
      exact ⟨v0, hm0, he1.trans he0⟩
  obtain ⟨v0, hm0, he0⟩ := hm0
  exact hpre.vars i v0 hm0 id ofs (he0 ▸ hin) sg (htr id sg hH)

end Entry

end CompCert4Lean.Backend.Selectiontyping
