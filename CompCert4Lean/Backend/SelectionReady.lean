import CompCert4Lean.Backend.Selection
import CompCert4Lean.Backend.RTLgenSucceeds
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Selection produces CminorSel that RTLgen accepts

`RTLgenSucceeds.FunReady` asks of a CminorSel function that its variables
are declared, its let-variables are bound, its exits are in range, it
returns a value only when its signature has a result, and its labels are
distinct and defined. This file proves that Selection's output satisfies
`FunReady` when the Cminor input satisfies the Cminor counterpart
`CmReady`. Selection introduces let-variables itself (in the division and
switch expansions), and the checker `cv` shows that each smart constructor
binds them.
-/

set_option linter.unusedSectionVars false

namespace CompCert4Lean.Backend.SelectionReady

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.X86.Op

/-! ## A checker for variables and let-variables -/

mutual
  /-- Every variable of `e` passes `V` and every let-variable is below `d`. -/
  def cv (V : ident → Bool) (d : Nat) : expr → Bool
    | .Evar id => V id
    | .Eop _ al | .Eload _ _ al | .Ebuiltin _ al | .Eexternal _ _ al => cvl V d al
    | .Econdition c a b => cvc V d c && cv V d a && cv V d b
    | .Elet a b => cv V d a && cv V (d + 1) b
    | .Eletvar n => decide (n < d)

  def cvl (V : ident → Bool) (d : Nat) : exprlist → Bool
    | .Enil => true
    | .Econs a al => cv V d a && cvl V d al

  def cvc (V : ident → Bool) (d : Nat) : condexpr → Bool
    | .CEcond _ al => cvl V d al
    | .CEcondition a b c => cvc V d a && cvc V d b && cvc V d c
    | .CElet a c => cv V d a && cvc V (d + 1) c
end

section
variable {V : ident → Bool} {d : Nat}
@[simp] theorem cv_var (id) : cv V d (.Evar id) = V id := rfl
@[simp] theorem cv_op (op al) : cv V d (.Eop op al) = cvl V d al := rfl
@[simp] theorem cv_load (c a al) : cv V d (.Eload c a al) = cvl V d al := rfl
@[simp] theorem cv_builtin (ef al) : cv V d (.Ebuiltin ef al) = cvl V d al := rfl
@[simp] theorem cv_external (id sg al) : cv V d (.Eexternal id sg al) = cvl V d al := rfl
@[simp] theorem cv_condition (c a b) :
    cv V d (.Econdition c a b) = (cvc V d c && cv V d a && cv V d b) := rfl
@[simp] theorem cv_let (a b) : cv V d (.Elet a b) = (cv V d a && cv V (d + 1) b) := rfl
@[simp] theorem cv_letvar (n) : cv V d (.Eletvar n) = decide (n < d) := rfl
@[simp] theorem cvl_nil : cvl V d .Enil = true := rfl
@[simp] theorem cvl_cons (a al) : cvl V d (.Econs a al) = (cv V d a && cvl V d al) := rfl
@[simp] theorem cvc_cond (c al) : cvc V d (.CEcond c al) = cvl V d al := rfl
@[simp] theorem cvc_condition (a b c) :
    cvc V d (.CEcondition a b c) = (cvc V d a && cvc V d b && cvc V d c) := rfl
@[simp] theorem cvc_let (a c) : cvc V d (.CElet a c) = (cv V d a && cvc V (d + 1) c) := rfl
end

macro "cv_auto" : tactic => `(tactic| simp_all (maxDischargeDepth := 8) [
  CompCert4Lean.X86.SelectOp.Olea_ptr,
  CompCert4Lean.X86_64.Archi.ptr64, CompCert4Lean.X86_64.Archi.splitlong])

macro "cv_ctor" f:ident : tactic => `(tactic| (unfold $f:ident; (repeat' split) <;> cv_auto))

/-! ## Smart constructors -/

section Ctor

variable {V : ident → Bool}

open CompCert4Lean.X86.SelectOp

variable {d : Nat}

local notation "CV" => cv V d

@[simp] theorem addimm_cv (n : CompCert4Lean.Lib.Integers.int) {e : expr}
    (h : CV e = true) : CV (addimm n e) = true := by
  unfold addimm; split
  · exact h
  · generalize addimm_match e = m; cases m <;> cv_auto

@[simp] theorem add_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (add e1 e2) = true := by cv_ctor add
@[simp] theorem notint_cv {e : expr} (h : CV e = true) : CV (notint e) = true := by
  cv_ctor notint
@[simp] theorem negint_cv {e : expr} (h : CV e = true) : CV (negint e) = true := by
  cv_ctor negint
@[simp] theorem sub_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (sub e1 e2) = true := by cv_ctor sub
@[simp] theorem shlimm_cv (n) {e : expr} (h : CV e = true) : CV (shlimm e n) = true := by
  cv_ctor shlimm
@[simp] theorem shruimm_cv (n) {e : expr} (h : CV e = true) :
    CV (shruimm e n) = true := by cv_ctor shruimm
@[simp] theorem shrimm_cv (n) {e : expr} (h : CV e = true) : CV (shrimm e n) = true := by
  cv_ctor shrimm

@[simp] theorem mulimm_base_cv (n) {e : expr} (h : CV e = true) :
    CV (mulimm_base n e) = true := by cv_ctor mulimm_base
@[simp] theorem mulimm_cv (n) {e : expr} (h : CV e = true) :
    CV (mulimm n e) = true := by cv_ctor mulimm
@[simp] theorem mul_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mul e1 e2) = true := by cv_ctor mul
@[simp] theorem mulhs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mulhs e1 e2) = true := by cv_ctor mulhs
@[simp] theorem mulhu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mulhu e1 e2) = true := by cv_ctor mulhu
@[simp] theorem andimm_cv (n) {e : expr} (h : CV e = true) :
    CV (andimm n e) = true := by cv_ctor andimm
@[simp] theorem and_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (CompCert4Lean.X86.SelectOp.and e1 e2) = true := by cv_ctor CompCert4Lean.X86.SelectOp.and
@[simp] theorem orimm_cv (n) {e : expr} (h : CV e = true) :
    CV (orimm n e) = true := by cv_ctor orimm
@[simp] theorem or_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (CompCert4Lean.X86.SelectOp.or e1 e2) = true := by cv_ctor CompCert4Lean.X86.SelectOp.or
@[simp] theorem xorimm_cv (n) {e : expr} (h : CV e = true) :
    CV (xorimm n e) = true := by cv_ctor xorimm
@[simp] theorem xor_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (CompCert4Lean.X86.SelectOp.xor e1 e2) = true := by cv_ctor CompCert4Lean.X86.SelectOp.xor
@[simp] theorem divu_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divu_base e1 e2) = true := by cv_ctor divu_base
@[simp] theorem modu_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modu_base e1 e2) = true := by cv_ctor modu_base
@[simp] theorem divs_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divs_base e1 e2) = true := by cv_ctor divs_base
@[simp] theorem mods_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mods_base e1 e2) = true := by cv_ctor mods_base
@[simp] theorem shrximm_cv (n) {e : expr} (h : CV e = true) :
    CV (shrximm e n) = true := by cv_ctor shrximm
@[simp] theorem shl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shl e1 e2) = true := by cv_ctor shl
@[simp] theorem shr_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shr e1 e2) = true := by cv_ctor shr
@[simp] theorem shru_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shru e1 e2) = true := by cv_ctor shru
@[simp] theorem negf_cv {e : expr} (h : CV e = true) : CV (negf e) = true := by
  cv_ctor negf
@[simp] theorem absf_cv {e : expr} (h : CV e = true) : CV (absf e) = true := by
  cv_ctor absf
@[simp] theorem addf_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (addf e1 e2) = true := by cv_ctor addf
@[simp] theorem subf_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (subf e1 e2) = true := by cv_ctor subf
@[simp] theorem mulf_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mulf e1 e2) = true := by cv_ctor mulf
@[simp] theorem negfs_cv {e : expr} (h : CV e = true) : CV (negfs e) = true := by
  cv_ctor negfs
@[simp] theorem absfs_cv {e : expr} (h : CV e = true) : CV (absfs e) = true := by
  cv_ctor absfs
@[simp] theorem addfs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (addfs e1 e2) = true := by cv_ctor addfs
@[simp] theorem subfs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (subfs e1 e2) = true := by cv_ctor subfs
@[simp] theorem mulfs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mulfs e1 e2) = true := by cv_ctor mulfs
theorem compimm_cv {default : CompCert4Lean.Lib.Integers.comparison → CompCert4Lean.Lib.Integers.int → condition}
    {sem} (c n) {e : expr}
    (h : CV e = true) : CV (compimm default sem c e n) = true := by
  cv_ctor compimm
@[simp] theorem comp_cv (c) {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (comp c e1 e2) = true := by
  unfold comp; split <;> first
    | exact compimm_cv _ _ (by cv_auto)
    | cv_auto
@[simp] theorem compu_cv (c) {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (compu c e1 e2) = true := by
  unfold compu; split <;> first
    | exact compimm_cv _ _ (by cv_auto)
    | cv_auto
@[simp] theorem compf_cv (c) {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (compf c e1 e2) = true := by cv_ctor compf
@[simp] theorem compfs_cv (c) {e1 e2 : expr} (h1 : CV e1 = true)
    (h2 : CV e2 = true) : CV (compfs c e1 e2) = true := by cv_ctor compfs
@[simp] theorem cast8unsigned_cv {e : expr} (h : CV e = true) :
    CV (cast8unsigned e) = true := by cv_ctor cast8unsigned
@[simp] theorem cast8signed_cv {e : expr} (h : CV e = true) :
    CV (cast8signed e) = true := by cv_ctor cast8signed
@[simp] theorem cast16unsigned_cv {e : expr} (h : CV e = true) :
    CV (cast16unsigned e) = true := by cv_ctor cast16unsigned
@[simp] theorem cast16signed_cv {e : expr} (h : CV e = true) :
    CV (cast16signed e) = true := by cv_ctor cast16signed
theorem select_cv (ty cond) {args : exprlist} {e1 e2 : expr}
    (ha : cvl V d args = true)
    (h1 : CV e1 = true) (h2 : CV e2 = true) : CV (select ty cond args e1 e2) = true := by
  cv_ctor select
@[simp] theorem singleoffloat_cv {e : expr} (h : CV e = true) :
    CV (singleoffloat e) = true := by cv_ctor singleoffloat
@[simp] theorem floatofsingle_cv {e : expr} (h : CV e = true) :
    CV (floatofsingle e) = true := by cv_ctor floatofsingle
@[simp] theorem intoffloat_cv {e : expr} (h : CV e = true) :
    CV (intoffloat e) = true := by cv_ctor intoffloat
@[simp] theorem intofsingle_cv {e : expr} (h : CV e = true) :
    CV (intofsingle e) = true := by cv_ctor intofsingle

section Cert
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

@[simp] theorem floatofint_cv {e : expr} (h : CV e = true) :
    CV (floatofint e) = true := by cv_ctor floatofint
@[simp] theorem intuoffloat_cv {e : expr} (h : CV e = true) :
    CV (intuoffloat e) = true := by cv_ctor intuoffloat
@[simp] theorem floatofintu_cv {e : expr} (h : CV e = true) :
    CV (floatofintu e) = true := by cv_ctor floatofintu
@[simp] theorem singleofint_cv {e : expr} (h : CV e = true) :
    CV (singleofint e) = true := by cv_ctor singleofint
@[simp] theorem intuofsingle_cv {e : expr} (h : CV e = true) :
    CV (intuofsingle e) = true := by cv_ctor intuofsingle
@[simp] theorem singleofintu_cv {e : expr} (h : CV e = true) :
    CV (singleofintu e) = true := by cv_ctor singleofintu
end Cert

@[simp] theorem addrsymbol_cv (ctx id ofs) :
    CV (addrsymbol ctx id ofs) = true := by cv_ctor addrsymbol
@[simp] theorem addrstack_cv (ofs) : CV (addrstack ofs) = true := by cv_ctor addrstack

section Long
open CompCert4Lean.X86.SelectLong

@[simp] theorem longconst_cv (n) : CV (longconst n) = true := by cv_ctor longconst
@[simp] theorem intoflong_cv {e : expr} (h : CV e = true) : CV (intoflong e) = true := by
  cv_ctor intoflong
@[simp] theorem longofint_cv {e : expr} (h : CV e = true) : CV (longofint e) = true := by
  cv_ctor longofint
@[simp] theorem longofintu_cv {e : expr} (h : CV e = true) :
    CV (longofintu e) = true := by cv_ctor longofintu
@[simp] theorem notl_cv {e : expr} (h : CV e = true) : CV (notl e) = true := by
  cv_ctor notl
@[simp] theorem andlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (andlimm n e) = true := by cv_ctor andlimm
@[simp] theorem andl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (andl e1 e2) = true := by cv_ctor andl
@[simp] theorem orlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (orlimm n e) = true := by cv_ctor orlimm
@[simp] theorem orl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (orl e1 e2) = true := by cv_ctor orl
@[simp] theorem xorlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (xorlimm n e) = true := by cv_ctor xorlimm
@[simp] theorem xorl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (xorl e1 e2) = true := by cv_ctor xorl
@[simp] theorem shllimm_cv (n) {e : expr} (h : CV e = true) :
    CV (shllimm e n) = true := by cv_ctor shllimm
@[simp] theorem shrluimm_cv (n) {e : expr} (h : CV e = true) :
    CV (shrluimm e n) = true := by cv_ctor shrluimm
@[simp] theorem shrlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (shrlimm e n) = true := by cv_ctor shrlimm
@[simp] theorem shll_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shll e1 e2) = true := by cv_ctor shll
@[simp] theorem shrl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shrl e1 e2) = true := by cv_ctor shrl
@[simp] theorem shrlu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (shrlu e1 e2) = true := by cv_ctor shrlu
@[simp] theorem addlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (addlimm n e) = true := by
  unfold addlimm; split
  · exact h
  · generalize addlimm_match e = m; cases m <;> cv_auto
@[simp] theorem addl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (addl e1 e2) = true := by cv_ctor addl
@[simp] theorem negl_cv {e : expr} (h : CV e = true) : CV (negl e) = true := by
  cv_ctor negl
@[simp] theorem subl_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (subl e1 e2) = true := by cv_ctor subl
@[simp] theorem mullimm_base_cv (n) {e : expr} (h : CV e = true) :
    CV (mullimm_base n e) = true := by cv_ctor mullimm_base
@[simp] theorem mullimm_cv (n) {e : expr} (h : CV e = true) :
    CV (mullimm n e) = true := by cv_ctor mullimm
@[simp] theorem mull_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mull e1 e2) = true := by cv_ctor mull
@[simp] theorem mullhu_cv (n) {e : expr} (h : CV e = true) :
    CV (mullhu e n) = true := by cv_ctor mullhu
@[simp] theorem mullhs_cv (n) {e : expr} (h : CV e = true) :
    CV (mullhs e n) = true := by cv_ctor mullhs
@[simp] theorem shrxlimm_cv (n) {e : expr} (h : CV e = true) :
    CV (shrxlimm e n) = true := by cv_ctor shrxlimm
@[simp] theorem divlu_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divlu_base e1 e2) = true := by cv_ctor divlu_base
@[simp] theorem modlu_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modlu_base e1 e2) = true := by cv_ctor modlu_base
@[simp] theorem divls_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divls_base e1 e2) = true := by cv_ctor divls_base
@[simp] theorem modls_base_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modls_base e1 e2) = true := by cv_ctor modls_base
@[simp] theorem cmplu_cv (c) {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (cmplu c e1 e2) = true := by cv_ctor cmplu
@[simp] theorem cmpl_cv (c) {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (cmpl c e1 e2) = true := by cv_ctor cmpl
@[simp] theorem longoffloat_cv {e : expr} (h : CV e = true) :
    CV (longoffloat e) = true := by cv_ctor longoffloat
@[simp] theorem floatoflong_cv {e : expr} (h : CV e = true) :
    CV (floatoflong e) = true := by cv_ctor floatoflong
@[simp] theorem longofsingle_cv {e : expr} (h : CV e = true) :
    CV (longofsingle e) = true := by cv_ctor longofsingle
@[simp] theorem singleoflong_cv {e : expr} (h : CV e = true) :
    CV (singleoflong e) = true := by cv_ctor singleoflong

end Long

section Helpers
open CompCert4Lean.Backend.SplitLong
variable [hf : helper_functions]


@[simp] theorem longuoffloat_cv {e : expr} (h : CV e = true) :
    CV (longuoffloat e) = true := by cv_ctor longuoffloat
@[simp] theorem floatoflongu_cv {e : expr} (h : CV e = true) :
    CV (floatoflongu e) = true := by cv_ctor floatoflongu
@[simp] theorem longuofsingle_cv {e : expr}
    (h : CV e = true) : CV (longuofsingle e) = true := by
  unfold longuofsingle; exact longuoffloat_cv (floatofsingle_cv h)
@[simp] theorem singleoflongu_cv {e : expr}
    (h : CV e = true) : CV (singleoflongu e) = true := by cv_ctor singleoflongu

end Helpers

section Div
open CompCert4Lean.Backend.SelectDiv
variable (cfg : CompCert4Lean.Config.CompilerConfig)

theorem divu_mul_cv (p m) (hl : 0 < d) : CV (divu_mul p m) = true := by
  unfold divu_mul
  apply shruimm_cv
  exact mulhu_cv (by simp [hl]) rfl
@[simp] theorem mod_from_div_cv (n) {e : expr} (hl : 0 < d) (h : CV e = true) :
    CV (mod_from_div e n) = true := by cv_ctor mod_from_div
theorem cv_lv {n : Nat} (h : n < d) : CV (Eletvar n) = true := by simp [h]
theorem cv_ic (n) : CV (Eop (Ointconst n) Enil) = true := rfl
theorem cv_let' {a b : expr} (ha : CV a = true) (hb : cv V (d + 1) b = true) :
    CV (Elet a b) = true := by simp [ha, hb]

theorem divs_mul_cv (p m) (hl : 0 < d) : CV (divs_mul p m) = true := by
  unfold divs_mul; dsimp only; split <;>
    apply_rules [add_cv, shrimm_cv, mulhs_cv, shruimm_cv, cv_lv, cv_ic]

macro "cv_div" f:ident : tactic => `(tactic| (unfold $f:ident; (repeat' split) <;>
  apply_rules [cv_let', shruimm_cv, divu_base_cv, modu_base_cv, divs_base_cv, mods_base_cv,
    shrximm_cv, andimm_cv, mulimm_cv, divu_mul_cv, divs_mul_cv, mod_from_div_cv, cv_lv, cv_ic,
    Nat.zero_lt_succ]))

@[simp] theorem divuimm_cv (n) {e : expr} (h : CV e = true) :
    CV (divuimm cfg e n) = true := by cv_div divuimm
@[simp] theorem divu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divu cfg e1 e2) = true := by cv_ctor divu
@[simp] theorem moduimm_cv (n) {e : expr} (h : CV e = true) :
    CV (moduimm cfg e n) = true := by cv_div moduimm
@[simp] theorem modu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modu cfg e1 e2) = true := by cv_ctor modu
@[simp] theorem divsimm_cv (n) {e : expr} (h : CV e = true) :
    CV (divsimm cfg e n) = true := by cv_div divsimm
@[simp] theorem divs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divs cfg e1 e2) = true := by cv_ctor divs
@[simp] theorem modsimm_cv (n) {e : expr} (h : CV e = true) :
    CV (modsimm cfg e n) = true := by cv_div modsimm
@[simp] theorem mods_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (mods cfg e1 e2) = true := by cv_ctor mods

section
variable [hf : CompCert4Lean.Backend.SplitLong.helper_functions]
@[simp] theorem modl_from_divl_cv (n) {e : expr} (hl : 0 < d)
    (h : CV e = true) : CV (modl_from_divl e n) = true := by cv_ctor modl_from_divl
@[simp] theorem divlu_mull_cv (p m) (hl : 0 < d) :
    CV (divlu_mull p m) = true := by cv_ctor divlu_mull
@[simp] theorem divls_mull_cv (p m) (hl : 0 < d) :
    CV (divls_mull p m) = true := by cv_ctor divls_mull
@[simp] theorem divlu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divlu cfg e1 e2) = true := by cv_ctor divlu
@[simp] theorem modlu_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modlu cfg e1 e2) = true := by cv_ctor modlu
@[simp] theorem divls_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divls cfg e1 e2) = true := by cv_ctor divls
@[simp] theorem modls_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (modls cfg e1 e2) = true := by cv_ctor modls
end

section
variable [i64 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [i32 : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
@[simp] theorem divfimm_cv (n) {e : expr} (h : CV e = true) :
    CV (divfimm e n) = true := by cv_ctor divfimm
@[simp] theorem divf_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divf e1 e2) = true := by cv_ctor divf
@[simp] theorem divfsimm_cv (n) {e : expr} (h : CV e = true) :
    CV (divfsimm e n) = true := by cv_ctor divfsimm
@[simp] theorem divfs_cv {e1 e2 : expr} (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (divfs e1 e2) = true := by cv_ctor divfs
end

end Div

end Ctor

/-! ## Selection of expressions -/

section SelExpr

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions)

variable {V : ident → Bool} {d : Nat}

local notation "CV" => cv V d

/-- Every variable of a Cminor expression passes `V`. -/
def CmV (V : ident → Bool) : Cminor.expr → Prop
  | .Evar id => V id = true
  | .Econst _ => True
  | .Eunop _ a | .Eload _ a => CmV V a
  | .Ebinop _ a b => CmV V a ∧ CmV V b

theorem addressing_cv (chunk) {e : expr} (h : CV e = true) :
    cvl V d (CompCert4Lean.X86.SelectOp.addressing chunk e).2 = true := by
  unfold CompCert4Lean.X86.SelectOp.addressing; (repeat' split) <;> cv_auto

@[simp] theorem load_cv (chunk) {e : expr} (h : CV e = true) : CV (load chunk e) = true := by
  have := addressing_cv (V := V) (d := d) chunk h
  unfold load
  revert this
  generalize CompCert4Lean.X86.SelectOp.addressing chunk e = p
  obtain ⟨m, a⟩ := p
  intro h2
  simpa using h2

theorem sel_constant_cv (cfg : CompCert4Lean.Config.CompilerConfig) (c : Cminor.constant) :
    CV (sel_constant cfg c) = true := by
  cases c <;> simp [sel_constant] <;> cv_auto

theorem condexpr_of_expr_cv {e : expr} : ∀ {d : Nat}, cv V d e = true →
    cvc V d (condexpr_of_expr e) = true := by
  refine condexpr_of_expr_ind
    (fun e c => ∀ {d : Nat}, cv V d e = true → cvc V d c = true) ?_ ?_ ?_ ?_ e
  · intro _ c el _ d h; simpa using h
  · intro _ a b c _ ihb ihc d h
    simp only [cv_condition, Bool.and_eq_true] at h
    simp [h.1.1, ihb h.1.2, ihc h.2]
  · intro _ a b _ ihb d h
    simp only [cv_let, Bool.and_eq_true] at h
    simp [h.1, ihb h.2]
  · intro _ x hx _ d h
    subst hx
    simp [h]

theorem condition_of_expr_cv {e : expr} (h : CV e = true) :
    cvl V d (condition_of_expr e).2 = true := by
  unfold condition_of_expr; split <;> cv_auto

theorem select_cv' (ty cond) {args : exprlist} {e1 e2 : expr} (ha : cvl V d args = true)
    (h1 : CV e1 = true) (h2 : CV e2 = true) :
    CV (CompCert4Lean.X86.SelectOp.select ty cond args e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.select; (repeat' split) <;> cv_auto

theorem sel_select_cv (ty : typ) {c a b : expr} (hc : CV c = true) (ha : CV a = true)
    (hb : CV b = true) : CV (sel_select ty c a b) = true := by
  unfold sel_select
  have := condition_of_expr_cv hc
  revert this
  generalize condition_of_expr c = p
  obtain ⟨cond, args⟩ := p
  intro hp
  dsimp only
  split
  · exact select_cv' ty cond hp ha hb
  · simp [condexpr_of_expr_cv hc, ha, hb]

/-- Every expression of a builtin argument passes `cv V 0`. -/
def cvb (V : ident → Bool) (b : builtin_arg expr) : Prop :=
  ∀ e ∈ params_of_builtin_arg b, cv V 0 e = true

theorem builtin_arg_cvb {e : expr} (h : cv V 0 e = true) :
    cvb V (CompCert4Lean.X86.SelectOp.builtin_arg e) := by
  unfold CompCert4Lean.X86.SelectOp.builtin_arg; (repeat' split) <;>
    (try unfold CompCert4Lean.X86.SelectOp.builtin_arg_addr) <;> (repeat' split) <;>
    simp_all [cvb, params_of_builtin_arg] <;> cv_auto

open CompCert4Lean.Common.Builtins in
theorem sel_known_builtin_cv (bf : builtin_function) {args : exprlist} {a : expr}
    (ha : cvl V d args = true) (h : sel_known_builtin bf args = some a) : CV a = true := by
  unfold sel_known_builtin at h
  split at h
  · unfold CompCert4Lean.X86.SelectOp.platform_builtin at h
    split at h <;> cases h <;> cv_auto
  · cases h
    simp only [cvl_cons, Bool.and_eq_true] at ha
    exact sel_select_cv _ ha.1 ha.2.1 ha.2.2.1
  · cases h; cv_auto
  · cases h; cv_auto
  · cases h

theorem lowlong_cv {e : expr} (h : CV e = true) :
    CV (CompCert4Lean.Backend.SplitLong.lowlong e) = true := by
  cv_ctor CompCert4Lean.Backend.SplitLong.lowlong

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

theorem sel_unop_cv (op : Cminor.unary_operation) {e : expr} (h : CV e = true) :
    CV (sel_unop op e) = true := by
  cases op <;> simp_all [sel_unop]

theorem sel_binop_cv (op : Cminor.binary_operation) {e1 e2 : expr} (h1 : CV e1 = true)
    (h2 : CV e2 = true) : CV (sel_binop cfg op e1 e2) = true := by
  cases op <;> simp_all [sel_binop]

theorem sel_expr_cv : ∀ {e : Cminor.expr}, CmV V e → ∀ d, cv V d (sel_expr cfg e) = true
  | .Evar id, h, d => by simpa [sel_expr, CmV] using h
  | .Econst c, _, d => by simp only [sel_expr]; exact sel_constant_cv cfg c
  | .Eunop op a, h, d => by
      simp only [sel_expr]; exact sel_unop_cv op (sel_expr_cv (e := a) h d)
  | .Ebinop op a b, h, d => by
      simp only [sel_expr]
      exact sel_binop_cv cfg op (sel_expr_cv (e := a) h.1 d) (sel_expr_cv (e := b) h.2 d)
  | .Eload chunk a, h, d => by
      simp only [sel_expr]; exact load_cv chunk (sel_expr_cv (e := a) h d)

theorem sel_exprlist_cv : ∀ {al : List Cminor.expr}, (∀ a ∈ al, CmV V a) →
    ∀ d, cvl V d (sel_exprlist cfg al) = true
  | [], _, d => rfl
  | a :: al, h, d => by
      simp only [sel_exprlist, cvl_cons, Bool.and_eq_true]
      exact ⟨sel_expr_cv cfg (h a (by simp)) d,
        sel_exprlist_cv (fun b hb => h b (by simp [hb])) d⟩

theorem sel_builtin_args_cvb : ∀ {al : List Cminor.expr}, (∀ a ∈ al, CmV V a) →
    ∀ cs, ∀ b ∈ sel_builtin_args cfg al cs, cvb V b
  | [], _, cs, b, hb => by simp [sel_builtin_args] at hb
  | a :: al, h, cs, b, hb => by
      simp only [sel_builtin_args, List.mem_cons] at hb
      rcases hb with rfl | hb
      · have he := sel_expr_cv cfg (h a (by simp)) 0
        simp only [sel_builtin_arg]
        split
        · exact builtin_arg_cvb he
        · intro x hx; simp [params_of_builtin_arg] at hx; subst hx; exact he
      · exact sel_builtin_args_cvb (fun b hb => h b (by simp [hb])) _ b hb

theorem sel_select_expr_cv (ty : typ) {c a b : Cminor.expr} (hc : CmV V c) (ha : CmV V a)
    (hb : CmV V b) : CV (sel_select_expr cfg ty c a b) = true := by
  unfold sel_select_expr
  have := condition_of_expr_cv (sel_expr_cv cfg hc d)
  revert this
  generalize condition_of_expr (sel_expr cfg c) = p
  obtain ⟨cond, args⟩ := p
  intro hp
  exact select_cv' ty cond hp (sel_expr_cv cfg ha d) (sel_expr_cv cfg hb d)

end SelExpr

/-! ## Validated switch trees jump to the table's exits -/

section Switch

open CompCert4Lean.Common.Switch
open CompCert4Lean.Lib.Maps

/-- Every exit of `t`, including its jumptable entries, satisfies `P`. -/
def Acts (P : Nat → Prop) : comptree → Prop
  | .CTaction a => P a
  | .CTifeq _ a t => P a ∧ Acts P t
  | .CTiflt _ t1 t2 => Acts P t1 ∧ Acts P t2
  | .CTjumptable _ _ tbl t => (∀ a ∈ tbl, P a) ∧ Acts P t

/-- Every exit of a case table satisfies `P`. -/
def AllP (P : Nat → Prop) (l : List (Z × Nat)) : Prop := ∀ c ∈ l, P c.2

variable {P : Nat → Prop}

theorem allP_nil : AllP P [] := by simp [AllP]

theorem allP_cons {a : Z × Nat} {l : List (Z × Nat)} (ha : P a.2) (hl : AllP P l) :
    AllP P (a :: l) := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact ha
  · exact hl c hc

theorem eqb_true {a b : Nat} (h : Foundation.Numbers.Rocq.Coq.Arith.PeanoNat.Nat.eqb a b = true) :
    a = b := (Foundation.Numbers.Rocq.Coq.Arith.PeanoNat.Nat.eqb_eq a b).mp h

theorem split_eq_acts (pivot : Z) : ∀ (cases : List (Z × Nat)), (∀ c ∈ cases, P c.2) →
    (∀ a, (split_eq pivot cases).1 = some a → P a) ∧ AllP P (split_eq pivot cases).2
  | [], _ => ⟨by simp [split_eq], allP_nil⟩
  | (key, act) :: rem, h => by
      have ih := split_eq_acts pivot rem (fun c hc => h c (by simp [hc]))
      have hk : P act := h (key, act) (by simp)
      simp only [split_eq]
      revert ih
      generalize split_eq pivot rem = r
      obtain ⟨same, others⟩ := r
      intro ih
      split
      · exact ⟨fun a ha => by cases ha; exact hk, ih.2⟩
      · exact ⟨ih.1, allP_cons hk ih.2⟩

theorem split_lt_acts (pivot : Z) : ∀ (cases : List (Z × Nat)), (∀ c ∈ cases, P c.2) →
    (AllP P (split_lt pivot cases).1) ∧ AllP P (split_lt pivot cases).2
  | [], _ => ⟨allP_nil, allP_nil⟩
  | (key, act) :: rem, h => by
      have ih := split_lt_acts pivot rem (fun c hc => h c (by simp [hc]))
      have hk : P act := h (key, act) (by simp)
      simp only [split_lt]
      revert ih
      generalize split_lt pivot rem = r
      obtain ⟨l, r⟩ := r
      intro ih
      split
      · exact ⟨allP_cons hk ih.1, ih.2⟩
      · exact ⟨ih.1, allP_cons hk ih.2⟩

theorem zmap_set_all {m : ZMap.t Nat} {j : ZMap.elt} {x : Nat} (hx : P x)
    (hm : ∀ i, P (ZMap.get i m)) : ∀ i, P (ZMap.get i (ZMap.set j x m)) := by
  intro i
  rw [ZMap.gsspec_proof]
  split
  · exact hx
  · exact hm i

theorem split_between_acts (modulus : Z) (dfl : Nat) (ofs sz : Z) (hd : P dfl) :
    ∀ (cases : List (Z × Nat)), (∀ c ∈ cases, P c.2) →
    (∀ i, P (ZMap.get i (split_between modulus dfl ofs sz cases).1)) ∧
      AllP P (split_between modulus dfl ofs sz cases).2
  | [], _ => by
      refine ⟨fun i => ?_, allP_nil⟩
      simp only [split_between]
      rw [ZMap.gi_proof]; exact hd
  | (key, act) :: rem, h => by
      have ih := split_between_acts modulus dfl ofs sz hd rem (fun c hc => h c (by simp [hc]))
      have hk : P act := h (key, act) (by simp)
      simp only [split_between]
      revert ih
      generalize split_between modulus dfl ofs sz rem = r
      obtain ⟨inside, outside⟩ := r
      intro ih
      split
      · exact ⟨zmap_set_all hk ih.1, ih.2⟩
      · exact ⟨ih.1, allP_cons hk ih.2⟩

theorem validate_jumptable_acts {inside : ZMap.t Nat} (hi : ∀ i, P (ZMap.get i inside)) :
    ∀ (tbl : List Nat) (n : Z), validate_jumptable inside tbl n = true → ∀ a ∈ tbl, P a
  | [], _, _ => by simp
  | act :: rem, n, h => by
      simp only [validate_jumptable, Bool.and_eq_true] at h
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · rw [eqb_true h.1]; exact hi _
      · exact validate_jumptable_acts hi rem _ h.2 a ha

theorem validate_acts (modulus : Z) (dfl : Nat) (hd : P dfl) :
    ∀ (t : comptree) (cases : List (Z × Nat)) (lo hi : Z), validate modulus dfl cases t lo hi = true →
      (∀ c ∈ cases, P c.2) → Acts P t
  | .CTaction act, cases, lo, hi, h, hc => by
      simp only [validate] at h
      split at h
      · exact (eqb_true h) ▸ hd
      · simp only [Bool.and_eq_true] at h
        rw [Acts, eqb_true h.2.2]; exact hc (_, _) (List.mem_cons_self ..)
  | .CTifeq pivot act t, cases, lo, hi, h, hc => by
      simp only [validate, Bool.and_eq_true] at h
      obtain ⟨_, _, h⟩ := h
      have hs := split_eq_acts pivot cases hc
      revert h hs
      generalize split_eq pivot cases = r
      obtain ⟨same, others⟩ := r
      intro h hs
      cases same with
      | none => cases h
      | some act' =>
          simp only [Bool.and_eq_true] at h
          exact ⟨(eqb_true h.1) ▸ hs.1 act' rfl,
            validate_acts modulus dfl hd t others _ _ h.2 hs.2⟩
  | .CTiflt pivot t1 t2, cases, lo, hi, h, hc => by
      simp only [validate, Bool.and_eq_true] at h
      obtain ⟨_, _, h⟩ := h
      have hs := split_lt_acts pivot cases hc
      revert h hs
      generalize split_lt pivot cases = r
      obtain ⟨l, r⟩ := r
      intro h hs
      simp only [Bool.and_eq_true] at h
      exact ⟨validate_acts modulus dfl hd t1 l _ _ h.1 hs.1,
        validate_acts modulus dfl hd t2 r _ _ h.2 hs.2⟩
  | .CTjumptable ofs sz tbl t, cases, lo, hi, h, hc => by
      simp only [validate, Bool.and_eq_true] at h
      obtain ⟨_, _, _, _, _, _, _, h⟩ := h
      have hs := split_between_acts modulus dfl ofs sz hd cases hc
      revert h hs
      generalize split_between modulus dfl ofs sz cases = r
      obtain ⟨inside, outside⟩ := r
      intro h hs
      simp only [Bool.and_eq_true] at h
      exact ⟨validate_jumptable_acts hs.1 tbl ofs h.1,
        validate_acts modulus dfl hd t outside _ _ h.2 hs.2⟩

theorem validate_switch_acts {modulus : Z} {dfl : Nat} {cases : List (Z × Nat)} {t : comptree}
    (h : validate_switch modulus dfl cases t = true) (hd : P dfl) (hc : ∀ c ∈ cases, P c.2) :
    Acts P t :=
  validate_acts modulus dfl hd t cases _ _ h hc

end Switch

/-! ## From the checker to RTLgen's predicates -/

section Bridge

open CompCert4Lean.Backend.RTLgenSucceeds (EOk LOk COk)

variable {V : ident → Bool}

mutual
  theorem cv_eok : ∀ {d : Nat} {e : expr}, cv V d e = true → EOk (V · = true) d e
    | _, .Evar _, h => h
    | _, .Eop _ al, h | _, .Eload _ _ al, h | _, .Ebuiltin _ al, h | _, .Eexternal _ _ al, h =>
        cvl_lok (al := al) h
    | _, .Econdition c a b, h => by
        simp only [cv_condition, Bool.and_eq_true] at h
        exact ⟨cvc_cok h.1.1, cv_eok h.1.2, cv_eok h.2⟩
    | _, .Elet a b, h => by
        simp only [cv_let, Bool.and_eq_true] at h
        exact ⟨cv_eok h.1, cv_eok h.2⟩
    | _, .Eletvar n, h => by simpa [EOk] using h

  theorem cvl_lok : ∀ {d : Nat} {al : exprlist}, cvl V d al = true → LOk (V · = true) d al
    | _, .Enil, _ => trivial
    | _, .Econs a al, h => by
        simp only [cvl_cons, Bool.and_eq_true] at h
        exact ⟨cv_eok h.1, cvl_lok h.2⟩

  theorem cvc_cok : ∀ {d : Nat} {c : condexpr}, cvc V d c = true → COk (V · = true) d c
    | _, .CEcond _ al, h => cvl_lok (al := al) h
    | _, .CEcondition a b c, h => by
        simp only [cvc_condition, Bool.and_eq_true] at h
        exact ⟨cvc_cok h.1.1, cvc_cok h.1.2, cvc_cok h.2⟩
    | _, .CElet a c, h => by
        simp only [cvc_let, Bool.and_eq_true] at h
        exact ⟨cv_eok h.1, cvc_cok h.2⟩
end

end Bridge

/-! ## Selection of statements -/

section SelStmt

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions)
open CompCert4Lean.Common.Switch
open CompCert4Lean.Backend.RTLgenSucceeds (EOk LOk COk XOk SOk ResOk OptOk CalleeOk FunReady)

variable {V : ident → Bool}

/-- What RTLgen needs of a Cminor statement, before Selection: variables pass
`V`, exits are below the block depth `k` (for a switch, its default and every
case), and `return e` only occurs when `R`. -/
def CmReady (V : ident → Bool) (R : Prop) : Nat → Cminor.stmt → Prop
  | _, .Sskip | _, .Sreturn none | _, .Sgoto _ => True
  | _, .Sassign id a => V id = true ∧ CmV V a
  | _, .Sstore _ a b => CmV V a ∧ CmV V b
  | _, .Scall optid _ fn args =>
      (∀ id, optid = some id → V id = true) ∧ CmV V fn ∧ ∀ a ∈ args, CmV V a
  | _, .Stailcall _ fn args => CmV V fn ∧ ∀ a ∈ args, CmV V a
  | _, .Sbuiltin optid _ args => (∀ id, optid = some id → V id = true) ∧ ∀ a ∈ args, CmV V a
  | k, .Sseq s1 s2 => CmReady V R k s1 ∧ CmReady V R k s2
  | k, .Sifthenelse c s1 s2 => CmV V c ∧ CmReady V R k s1 ∧ CmReady V R k s2
  | k, .Sloop s | k, .Slabel _ s => CmReady V R k s
  | k, .Sblock s => CmReady V R (k + 1) s
  | k, .Sexit n => n < k
  | k, .Sswitch _ a cases dfl => CmV V a ∧ dfl < k ∧ ∀ c ∈ cases, c.2 < k
  | _, .Sreturn (some a) => R ∧ CmV V a

def cmLabels : Cminor.stmt → List ident
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => cmLabels s1 ++ cmLabels s2
  | .Sloop s | .Sblock s => cmLabels s
  | .Slabel l s => l :: cmLabels s
  | _ => []

def cmGotos : Cminor.stmt → List ident
  | .Sseq s1 s2 | .Sifthenelse _ s1 s2 => cmGotos s1 ++ cmGotos s2
  | .Sloop s | .Sblock s | .Slabel _ s => cmGotos s
  | .Sgoto l => [l]
  | _ => []

/-- The Cminor counterpart of `RTLgenSucceeds.FunReady`. -/
def CmFunReady (f : Cminor.function) : Prop :=
  CmReady (fun x => decide (x ∈ f.fn_params ++ f.fn_vars)) (f.fn_sig.sig_res ≠ Xvoid) 0 f.fn_body ∧
  (cmLabels f.fn_body).Nodup ∧ ∀ g ∈ cmGotos f.fn_body, g ∈ cmLabels f.fn_body

theorem sel_switch_xok {k : Nat} {mk_eq mk_ltu mk_sub : expr → Z → expr} {mk_int : expr → expr}
    (heq : ∀ d e n, cv V d e = true → cv V d (mk_eq e n) = true)
    (hltu : ∀ d e n, cv V d e = true → cv V d (mk_ltu e n) = true)
    (hsub : ∀ d e n, cv V d e = true → cv V d (mk_sub e n) = true)
    (hint : ∀ d e, cv V d e = true → cv V d (mk_int e) = true) :
    ∀ (t : comptree), Acts (· < k) t → ∀ {d arg : Nat}, arg < d →
      XOk (V · = true) d k (sel_switch mk_eq mk_ltu mk_sub mk_int arg t)
  | .CTaction _, h, _, _, _ => h
  | .CTifeq _ _ t, h, d, arg, ha => by
      simp only [sel_switch]
      exact ⟨cvc_cok (condexpr_of_expr_cv (heq _ _ _ (cv_lv ha))), h.1,
        sel_switch_xok heq hltu hsub hint t h.2 ha⟩
  | .CTiflt _ t1 t2, h, d, arg, ha => by
      simp only [sel_switch]
      exact ⟨cvc_cok (condexpr_of_expr_cv (hltu _ _ _ (cv_lv ha))),
        sel_switch_xok heq hltu hsub hint t1 h.1 ha, sel_switch_xok heq hltu hsub hint t2 h.2 ha⟩
  | .CTjumptable _ _ tbl t, h, d, arg, ha => by
      simp only [sel_switch]
      have h0 : cv V (d + 1) (Eletvar 0) = true := cv_lv (Nat.zero_lt_succ _)
      exact ⟨cv_eok (hsub _ _ _ (cv_lv ha)),
        cvc_cok (condexpr_of_expr_cv (hltu _ _ _ h0)),
        ⟨cv_eok (hint _ _ h0), h.1⟩,
        sel_switch_xok heq hltu hsub hint t h.2 (Nat.succ_lt_succ ha)⟩

theorem sel_switch_int_xok {k : Nat} {t : comptree} (h : Acts (· < k) t) {d arg : Nat}
    (ha : arg < d) : XOk (V · = true) d k (sel_switch_int arg t) :=
  sel_switch_xok (fun _ _ _ h => comp_cv _ h rfl) (fun _ _ _ h => compu_cv _ h rfl)
    (fun _ _ _ h => sub_cv h rfl) (fun _ _ h => h) t h ha

theorem sel_switch_long_xok {k : Nat} {t : comptree} (h : Acts (· < k) t) {d arg : Nat}
    (ha : arg < d) : XOk (V · = true) d k (sel_switch_long arg t) :=
  sel_switch_xok (fun _ _ _ h => cmpl_cv _ h (longconst_cv _))
    (fun _ _ _ h => cmplu_cv _ h (longconst_cv _)) (fun _ _ _ h => subl_cv h (longconst_cv _))
    (fun _ _ h => lowlong_cv h) t h ha

theorem classify_assign_ready {R : Prop} :
    ∀ {s : Cminor.stmt} {k : Nat} {id : ident} {a : Cminor.expr},
      classify_stmt s = .SCassign id a → CmReady V R k s → V id = true ∧ CmV V a
  | .Sassign id' a', k, id, a, h, hr => by
      have he : id' = id ∧ a' = a := by
        unfold classify_stmt at h
        split at h
        · split at h
          · cases h
          · cases h; exact ⟨rfl, rfl⟩
        · cases h; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := he
      exact hr
  | .Sseq s1 s2, k, id, a, h, hr => by
      cases h1 : classify_stmt s1 <;> cases h2 : classify_stmt s2 <;>
        simp only [classify_stmt, h1, h2, reduceCtorEq] at h
      · exact classify_assign_ready (h2.trans h) hr.2
      · exact classify_assign_ready (h1.trans h) hr.1
  | .Sskip, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sstore .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Scall .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Stailcall .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sifthenelse .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sloop _, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sblock _, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sexit _, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sswitch .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sreturn _, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Slabel .., _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sgoto _, _, _, _, h, _ => by simp [classify_stmt] at h
  | .Sbuiltin optid ef args, _, _, _, h, _ => by
      cases optid <;> cases ef <;> simp [classify_stmt] at h

/-- A statement that `classify_stmt` recognises has no labels or gotos. -/
theorem classify_nolabels : ∀ {s : Cminor.stmt}, classify_stmt s ≠ .SCother →
    cmLabels s = [] ∧ cmGotos s = []
  | .Sseq s1 s2, h => by
      have : classify_stmt s1 ≠ .SCother ∧ classify_stmt s2 ≠ .SCother := by
        cases h1 : classify_stmt s1 <;> cases h2 : classify_stmt s2 <;>
          simp_all [classify_stmt]
      obtain ⟨a1, b1⟩ := classify_nolabels this.1
      obtain ⟨a2, b2⟩ := classify_nolabels this.2
      simp [cmLabels, cmGotos, a1, a2, b1, b2]
  | .Sifthenelse .., h | .Sloop _, h | .Sblock _, h | .Slabel .., h | .Sgoto _, h => by
      simp [classify_stmt] at h
  | .Sskip, _ | .Sassign .., _ | .Sstore .., _ | .Scall .., _ | .Stailcall .., _
  | .Sbuiltin .., _ | .Sexit _, _ | .Sswitch .., _ | .Sreturn _, _ => by
      simp [cmLabels, cmGotos]

theorem params_mem {A : Type} {e : A} :
    ∀ {l : List (builtin_arg A)}, e ∈ params_of_builtin_args l →
      ∃ b ∈ l, e ∈ params_of_builtin_arg b
  | [], h => by simp [params_of_builtin_args] at h
  | b :: l, h => by
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at h
      rcases h with h | h
      · exact ⟨b, by simp, h⟩
      · obtain ⟨b', hb', he⟩ := params_mem (l := l) h
        exact ⟨b', by simp [hb'], he⟩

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

/-- `s'` satisfies `SOk` and has no labels or gotos. -/
def Flat (V : ident → Bool) (R : Prop) (k : Nat) (s' : stmt) : Prop :=
  SOk (V · = true) R k s' ∧ RTLgenSucceeds.labels s' = [] ∧ RTLgenSucceeds.gotos s' = []

theorem sel_builtin_default_flat {R : Prop} {k : Nat} {optid : Option ident}
    {ef : external_function} {args : List Cminor.expr}
    (ho : ∀ id, optid = some id → V id = true) (ha : ∀ a ∈ args, CmV V a) :
    Flat V R k (sel_builtin_default cfg optid ef args) := by
  unfold sel_builtin_default
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · cases optid with
    | none => trivial
    | some id => exact ho id rfl
  · intro e he
    obtain ⟨b, hb, he⟩ := params_mem he
    exact cv_eok (sel_builtin_args_cvb cfg ha _ b hb e he)

theorem sel_builtin_flat {R : Prop} {k : Nat} {optid : Option ident}
    {ef : external_function} {args : List Cminor.expr}
    (ho : ∀ id, optid = some id → V id = true) (ha : ∀ a ∈ args, CmV V a) :
    Flat V R k (sel_builtin cfg optid ef args) := by
  unfold sel_builtin
  split
  · split
    · cases optid with
      | none => exact ⟨⟨trivial, trivial⟩, rfl, rfl⟩
      | some id =>
          simp only
          split
          · rename_i a hk
            exact ⟨⟨ho id rfl, cv_eok (sel_known_builtin_cv _ (sel_exprlist_cv cfg ha 0) hk)⟩,
              rfl, rfl⟩
          · exact sel_builtin_default_flat cfg ho ha
    · exact sel_builtin_default_flat cfg ho ha
  · exact sel_builtin_default_flat cfg ho ha

theorem if_conversion_base_flat {R : Prop} {k : Nat} {oracle : SelectionOracle}
    {ki : Cminortyping.known_idents} {env : Cminortyping.typenv} {cond a b : Cminor.expr}
    {id : ident} {kont s' : stmt}
    (h : if_conversion_base cfg oracle ki env cond id a b kont = some s')
    (hc : CmV V cond) (hid : V id = true) (ha : CmV V a) (hb : CmV V b) : Flat V R k s' := by
  unfold if_conversion_base at h
  simp only [] at h
  split at h
  · cases h
    exact ⟨⟨hid, cv_eok (sel_select_expr_cv cfg _ hc ha hb)⟩, rfl, rfl⟩
  · cases h

theorem if_conversion_flat {R : Prop} {k : Nat} {oracle : SelectionOracle}
    {ki : Cminortyping.known_idents} {env : Cminortyping.typenv} {cond : Cminor.expr}
    {ifso ifnot : Cminor.stmt} {kont s' : stmt}
    (h : if_conversion cfg oracle ki env cond ifso ifnot kont = some s')
    (hc : CmV V cond) (h1 : CmReady V R k ifso) (h2 : CmReady V R k ifnot) :
    Flat V R k s' ∧ cmLabels ifso ++ cmLabels ifnot = [] ∧ cmGotos ifso ++ cmGotos ifnot = [] := by
  unfold if_conversion at h
  split at h
  · rename_i id a hs hn
    obtain ⟨w, wa⟩ := classify_assign_ready hn h2
    obtain ⟨l1, g1⟩ := classify_nolabels (s := ifso) (by rw [hs]; simp)
    obtain ⟨l2, g2⟩ := classify_nolabels (s := ifnot) (by rw [hn]; simp)
    exact ⟨if_conversion_base_flat cfg h hc w (by simpa [CmV] using w) wa,
      by simp [l1, l2], by simp [g1, g2]⟩
  · rename_i id a hs hn
    obtain ⟨w, wa⟩ := classify_assign_ready hs h1
    obtain ⟨l1, g1⟩ := classify_nolabels (s := ifso) (by rw [hs]; simp)
    obtain ⟨l2, g2⟩ := classify_nolabels (s := ifnot) (by rw [hn]; simp)
    exact ⟨if_conversion_base_flat cfg h hc w wa (by simpa [CmV] using w),
      by simp [l1, l2], by simp [g1, g2]⟩
  · rename_i id1 a1 id2 a2 hs hn
    split at h
    · rename_i he _
      subst he
      obtain ⟨w1, wa1⟩ := classify_assign_ready hs h1
      obtain ⟨_, wa2⟩ := classify_assign_ready hn h2
      obtain ⟨l1, g1⟩ := classify_nolabels (s := ifso) (by rw [hs]; simp)
      obtain ⟨l2, g2⟩ := classify_nolabels (s := ifnot) (by rw [hn]; simp)
      exact ⟨if_conversion_base_flat cfg h hc w1 wa1 wa2, by simp [l1, l2], by simp [g1, g2]⟩
    · cases h
  · cases h

theorem sel_stmt_ready {R : Prop} {oracle : SelectionOracle}
    {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef} {ki : Cminortyping.known_idents}
    {env : Cminortyping.typenv} :
    ∀ (s : Cminor.stmt) {k : Nat} {kont s' : stmt}, CmReady V R k s →
      sel_stmt cfg oracle dm ki env s kont = .OK s' →
      SOk (V · = true) R k s' ∧ RTLgenSucceeds.labels s' = cmLabels s ∧
        RTLgenSucceeds.gotos s' = cmGotos s
  | .Sskip, k, kont, s', _, h => by
      simp only [sel_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
  | .Sassign id e, k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h
      exact ⟨⟨hr.1, cv_eok (sel_expr_cv cfg hr.2 0)⟩, rfl, rfl⟩
  | .Sstore chunk a b, k, kont, s', hr, h => by
      have ha := addressing_cv (V := V) (d := 0) chunk (sel_expr_cv cfg hr.1 0)
      simp only [sel_stmt] at h
      revert ha h
      generalize CompCert4Lean.X86.SelectOp.addressing chunk (sel_expr cfg a) = p
      obtain ⟨m, al⟩ := p
      intro h ha
      cases h
      exact ⟨⟨cvl_lok ha, cv_eok (sel_expr_cv cfg hr.2 0)⟩, rfl, rfl⟩
  | .Scall optid sg fn args, k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h
      obtain ⟨ho, hfn, hargs⟩ := hr
      have hopt : OptOk (V · = true) optid := by
        cases optid with
        | none => trivial
        | some id => exact ho id rfl
      have hl := cvl_lok (sel_exprlist_cv cfg hargs 0)
      split
      · exact ⟨⟨hopt, cv_eok (sel_expr_cv cfg hfn 0), hl⟩, rfl, rfl⟩
      · exact ⟨⟨hopt, trivial, hl⟩, rfl, rfl⟩
      · split
        · obtain ⟨h1, h2, h3⟩ := sel_builtin_flat (R := R) (k := k) cfg ho hargs
          exact ⟨h1, h2, h3⟩
        · split
          · exact ⟨⟨hopt, trivial, hl⟩, rfl, rfl⟩
          · exact ⟨⟨hopt, cv_eok (sel_expr_cv cfg hfn 0), hl⟩, rfl, rfl⟩
  | .Stailcall sg fn args, k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h
      have hl := cvl_lok (sel_exprlist_cv cfg hr.2 0)
      split
      · exact ⟨⟨trivial, hl⟩, rfl, rfl⟩
      · exact ⟨⟨cv_eok (sel_expr_cv cfg hr.1 0), hl⟩, rfl, rfl⟩
  | .Sbuiltin optid ef args, k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h
      exact sel_builtin_flat cfg hr.1 hr.2
  | .Sseq s1 s2, k, kont, s', hr, h => by
      simp only [sel_stmt] at h
      split at h
      · cases h
      · rename_i s2' h2
        split at h
        · cases h
        · rename_i s1' h1
          cases h
          obtain ⟨a1, b1, c1⟩ := sel_stmt_ready s1 hr.1 h1
          obtain ⟨a2, b2, c2⟩ := sel_stmt_ready s2 hr.2 h2
          exact ⟨⟨a1, a2⟩, by simp [RTLgenSucceeds.labels, cmLabels, b1, b2],
            by simp [RTLgenSucceeds.gotos, cmGotos, c1, c2]⟩
  | .Sifthenelse e s1 s2, k, kont, s', hr, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i s0 hc
        cases h
        obtain ⟨⟨a, b, c⟩, l, g⟩ := if_conversion_flat cfg hc hr.1 hr.2.1 hr.2.2
        exact ⟨a, by simp [cmLabels, b, l], by simp [cmGotos, c, g]⟩
      · split at h
        · rename_i a b h1 h2
          cases h
          obtain ⟨a1, b1, c1⟩ := sel_stmt_ready s1 hr.2.1 h1
          obtain ⟨a2, b2, c2⟩ := sel_stmt_ready s2 hr.2.2 h2
          exact ⟨⟨cvc_cok (condexpr_of_expr_cv (sel_expr_cv cfg hr.1 0)), a1, a2⟩,
            by simp [RTLgenSucceeds.labels, cmLabels, b1, b2],
            by simp [RTLgenSucceeds.gotos, cmGotos, c1, c2]⟩
        · cases h
        · cases h
  | .Sloop body, k, kont, s', hr, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h
        obtain ⟨a1, b1, c1⟩ := sel_stmt_ready body hr hb
        exact ⟨a1, by simp [RTLgenSucceeds.labels, cmLabels, b1],
          by simp [RTLgenSucceeds.gotos, cmGotos, c1]⟩
      · cases h
  | .Sblock body, k, kont, s', hr, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h
        obtain ⟨a1, b1, c1⟩ := sel_stmt_ready body hr hb
        exact ⟨a1, by simp [RTLgenSucceeds.labels, cmLabels, b1],
          by simp [RTLgenSucceeds.gotos, cmGotos, c1]⟩
      · cases h
  | .Sexit n, k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h; exact ⟨hr, rfl, rfl⟩
  | .Sswitch isLong e cases dfl, k, kont, s', hr, h => by
      obtain ⟨he, hd, hc⟩ := hr
      have hc' : ∀ c ∈ cases, c.2 < k := hc
      cases isLong
      · simp only [sel_stmt] at h
        split at h
        · rename_i hv
          cases h
          exact ⟨⟨cv_eok (sel_expr_cv cfg he 0),
            sel_switch_int_xok (validate_switch_acts (P := (· < k)) hv hd hc') (Nat.zero_lt_one)⟩,
            rfl, rfl⟩
        · cases h
      · simp only [sel_stmt] at h
        split at h
        · rename_i hv
          cases h
          exact ⟨⟨cv_eok (sel_expr_cv cfg he 0),
            sel_switch_long_xok (validate_switch_acts (P := (· < k)) hv hd hc') (Nat.zero_lt_one)⟩,
            rfl, rfl⟩
        · cases h
  | .Sreturn none, k, kont, s', _, h => by
      simp only [sel_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩
  | .Sreturn (some e), k, kont, s', hr, h => by
      simp only [sel_stmt] at h; cases h
      exact ⟨⟨hr.1, cv_eok (sel_expr_cv cfg hr.2 0)⟩, rfl, rfl⟩
  | .Slabel lbl body, k, kont, s', hr, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb; cases h
        obtain ⟨a1, b1, c1⟩ := sel_stmt_ready body hr hb
        exact ⟨a1, by simp [RTLgenSucceeds.labels, cmLabels, b1],
          by simp [RTLgenSucceeds.gotos, cmGotos, c1]⟩
      · cases h
  | .Sgoto lbl, k, kont, s', _, h => by
      simp only [sel_stmt] at h; cases h; exact ⟨trivial, rfl, rfl⟩

end SelStmt

/-! ## Selection of functions and programs -/

section SelProg

open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.SplitLong (helper_functions)
open CompCert4Lean.Common.Errors (res OK)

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

theorem sel_function_ready {oracle : SelectionOracle}
    {dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef} {hf : helper_functions}
    {f : Cminor.function} {f' : CminorSel.function} (hr : CmFunReady f)
    (h : sel_function cfg oracle dm hf f = .OK f') : RTLgenSucceeds.FunReady f' := by
  unfold sel_function at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i body hb
      cases h
      obtain ⟨hs, hnd, hgo⟩ := hr
      obtain ⟨a, l, g⟩ := sel_stmt_ready (hf := hf) cfg _ hs hb
      refine ⟨?_, ?_, ?_⟩
      · simpa only [decide_eq_true_eq] using a
      · simpa only [l] using hnd
      · simpa only [l, g] using hgo

/-- Selection's output passes RTLgen when every Cminor function is `CmFunReady`. -/
theorem rtlgen_succeeds {oracle : SelectionOracle} {p : Cminor.program}
    {ps : CminorSel.program} (hs : sel_program cfg oracle p = .OK ps)
    (hr : ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → CmFunReady f) :
    ∃ tp, RTLgen.transl_program ps = .OK tp := by
  apply RTLgenSucceeds.transl_program_succeeds
  unfold sel_program at hs
  dsimp only at hs
  split at hs
  · cases hs
  · rename_i hf _
    unfold transform_partial_program transform_partial_program2 at hs
    cases hd : transf_globdefs (fun _ f => sel_fundef cfg oracle (prog_defmap p) hf f)
        (fun _ v => (OK v : res Unit)) p.prog_defs with
    | Error _ => simp [hd] at hs
    | OK defs =>
        simp [hd] at hs
        cases hs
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
                exact sel_function_ready cfg (hr i f hin) hf'

end SelProg

/-! ## An executable check of `CmFunReady` -/

section Check

def cmVB (V : ident → Bool) : Cminor.expr → Bool
  | .Evar id => V id
  | .Econst _ => true
  | .Eunop _ a | .Eload _ a => cmVB V a
  | .Ebinop _ a b => cmVB V a && cmVB V b

def optVB (V : ident → Bool) : Option ident → Bool
  | some id => V id
  | none => true

def cmReadyB (V : ident → Bool) (R : Bool) : Nat → Cminor.stmt → Bool
  | _, .Sskip | _, .Sreturn none | _, .Sgoto _ => true
  | _, .Sassign id a => V id && cmVB V a
  | _, .Sstore _ a b => cmVB V a && cmVB V b
  | _, .Scall optid _ fn args => optVB V optid && cmVB V fn && args.all (cmVB V)
  | _, .Stailcall _ fn args => cmVB V fn && args.all (cmVB V)
  | _, .Sbuiltin optid _ args => optVB V optid && args.all (cmVB V)
  | k, .Sseq s1 s2 => cmReadyB V R k s1 && cmReadyB V R k s2
  | k, .Sifthenelse c s1 s2 => cmVB V c && cmReadyB V R k s1 && cmReadyB V R k s2
  | k, .Sloop s | k, .Slabel _ s => cmReadyB V R k s
  | k, .Sblock s => cmReadyB V R (k + 1) s
  | k, .Sexit n => decide (n < k)
  | k, .Sswitch _ a cases dfl => cmVB V a && decide (dfl < k) && cases.all (fun c => decide (c.2 < k))
  | _, .Sreturn (some a) => R && cmVB V a

theorem cmVB_sound {V : ident → Bool} : ∀ {a : Cminor.expr}, cmVB V a = true → CmV V a
  | .Evar _, h => h
  | .Econst _, _ => trivial
  | .Eunop _ a, h | .Eload _ a, h => cmVB_sound (a := a) h
  | .Ebinop _ a b, h => by
      simp only [cmVB, Bool.and_eq_true] at h
      exact ⟨cmVB_sound h.1, cmVB_sound h.2⟩

theorem optVB_sound {V : ident → Bool} {o : Option ident} (h : optVB V o = true) :
    ∀ id, o = some id → V id = true := by
  rintro id rfl; exact h

theorem cmReadyB_sound {V : ident → Bool} {Rb : Bool} {R : Prop} (hR : Rb = true → R) :
    ∀ {k : Nat} {s : Cminor.stmt}, cmReadyB V Rb k s = true → CmReady V R k s
  | _, .Sskip, _ | _, .Sgoto _, _ | _, .Sreturn none, _ => trivial
  | _, .Sassign _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true] at h; exact ⟨h.1, cmVB_sound h.2⟩
  | _, .Sstore _ _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true] at h; exact ⟨cmVB_sound h.1, cmVB_sound h.2⟩
  | _, .Scall _ _ _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨optVB_sound h.1.1, cmVB_sound h.1.2, fun a ha => cmVB_sound (h.2 a ha)⟩
  | _, .Stailcall _ _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨cmVB_sound h.1, fun a ha => cmVB_sound (h.2 a ha)⟩
  | _, .Sbuiltin _ _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨optVB_sound h.1, fun a ha => cmVB_sound (h.2 a ha)⟩
  | _, .Sseq s1 s2, h => by
      simp only [cmReadyB, Bool.and_eq_true] at h
      exact ⟨cmReadyB_sound hR (s := s1) h.1, cmReadyB_sound hR (s := s2) h.2⟩
  | _, .Sifthenelse _ s1 s2, h => by
      simp only [cmReadyB, Bool.and_eq_true] at h
      exact ⟨cmVB_sound h.1.1, cmReadyB_sound hR (s := s1) h.1.2, cmReadyB_sound hR (s := s2) h.2⟩
  | _, .Sloop s, h | _, .Slabel _ s, h | _, .Sblock s, h => cmReadyB_sound hR (s := s) h
  | _, .Sexit _, h => by simpa [cmReadyB, CmReady] using h
  | _, .Sswitch _ _ _ _, h => by
      simp only [cmReadyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact ⟨cmVB_sound h.1.1, h.1.2, h.2⟩
  | _, .Sreturn (some _), h => by
      simp only [cmReadyB, Bool.and_eq_true] at h; exact ⟨hR h.1, cmVB_sound h.2⟩

open Classical in
/-- The executable check of `CmFunReady`. -/
def cmFunReadyB (f : Cminor.function) : Bool :=
  cmReadyB (fun x => decide (x ∈ f.fn_params ++ f.fn_vars)) (decide (f.fn_sig.sig_res ≠ Xvoid)) 0
      f.fn_body &&
    (cmLabels f.fn_body).Nodup && (cmGotos f.fn_body).all (fun g => decide (g ∈ cmLabels f.fn_body))

theorem cmFunReadyB_sound {f : Cminor.function} (h : cmFunReadyB f = true) : CmFunReady f := by
  simp only [cmFunReadyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨cmReadyB_sound (fun h => of_decide_eq_true h) h.1.1, h.1.2, h.2⟩

end Check

end CompCert4Lean.Backend.SelectionReady
