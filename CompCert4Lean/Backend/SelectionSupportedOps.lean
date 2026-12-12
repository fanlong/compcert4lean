import CompCert4Lean.Backend.Selection
import CompCert4Lean.Backend.RTLSupportedOps
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Selection produces no operation or chunk Asmgen lacks

Instruction selection never builds `Omakelong`/`Ohighlong` (x86-64 does not
split 64-bit integers; only the helper-call wrappers of `SplitLong` are
reachable), never builds a conditional move on a float type (`sel_select` and
`if_conversion_base` check `select_supported`), and copies memory chunks from
Cminor. So if the Cminor input has no `Many32`/`Many64` chunk, the CminorSel
output satisfies `exprOK`/`stmtOK` below, the CminorSel counterpart of
`RTLSupportedOps.NoUnsupportedOps`.

The smart-constructor lemmas (`SelectOp_*_ok`, `SelectLong_*_ok`,
`SelectDiv_*_ok`, `SplitLong_*_ok`) are mechanical: unfold the constructor and
its `_match` classifier, split every case, and close each by the lemmas already
proved for the constructors it calls.
-/

namespace CompCert4Lean.Backend.SelectionSupportedOps

open CompCert4Lean.Backend CompCert4Lean.Backend.CminorSel CompCert4Lean.X86.Op
open CompCert4Lean.Common.AST
open CompCert4Lean.Backend.RTLSupportedOps (opOK chunkOK sigNA xtypeNA)

mutual
def exprOK : expr → Bool
  | .Evar _ => true
  | .Eop op args => opOK op && exprlistOK args
  | .Eload chunk _ args => chunkOK chunk && exprlistOK args
  | .Econdition c a b => condexprOK c && exprOK a && exprOK b
  | .Elet a b => exprOK a && exprOK b
  | .Eletvar _ => true
  | .Ebuiltin _ _ => false
  | .Eexternal _ sg args => sigNA sg && exprlistOK args
def exprlistOK : exprlist → Bool
  | .Enil => true
  | .Econs a rest => exprOK a && exprlistOK rest
def condexprOK : condexpr → Bool
  | .CEcond _ args => exprlistOK args
  | .CEcondition a b c => condexprOK a && condexprOK b && condexprOK c
  | .CElet a b => exprOK a && condexprOK b
end

attribute [local simp] exprOK exprlistOK condexprOK
  CompCert4Lean.Backend.RTLSupportedOps.opOK.eq_def
  CompCert4Lean.Backend.RTLSupportedOps.chunkOK.eq_def
  CompCert4Lean.Backend.RTLSupportedOps.sigNA
  CompCert4Lean.Backend.RTLSupportedOps.xtypeNA.eq_def

/-- Apply whichever constructor lemma matches the goal's head. -/
syntax "sel_apply" : tactic

/-- Unfold-and-split closer for the constructor lemmas. -/
macro "selok" : tactic => `(tactic| (
  repeat (first
    | (simp (config := {decide := true, maxDischargeDepth := 8}) [*, CompCert4Lean.X86.SelectOp.Olea_ptr]; done)
    | split
    | sel_apply
    | simp_all (config := {decide := true, maxDischargeDepth := 8}) [CompCert4Lean.X86.SelectOp.Olea_ptr])))

set_option hygiene false in
macro_rules | `(tactic| sel_apply) => `(tactic| first
    | with_reducible apply SelectOp_addrsymbol_ok
    | with_reducible apply SelectOp_addrstack_ok
    | with_reducible apply SelectOp_notint_ok
    | with_reducible apply SelectOp_addimm_ok
    | with_reducible apply SelectOp_add_ok
    | with_reducible apply SelectOp_negint_ok
    | with_reducible apply SelectOp_sub_ok
    | with_reducible apply SelectOp_shlimm_ok
    | with_reducible apply SelectOp_shruimm_ok
    | with_reducible apply SelectOp_shrimm_ok
    | with_reducible apply SelectOp_mulimm_base_ok
    | with_reducible apply SelectOp_mulimm_ok
    | with_reducible apply SelectOp_mul_ok
    | with_reducible apply SelectOp_mulhs_ok
    | with_reducible apply SelectOp_mulhu_ok
    | with_reducible apply SelectOp_andimm_ok
    | with_reducible apply SelectOp_and_ok
    | with_reducible apply SelectOp_orimm_ok
    | with_reducible apply SelectOp_or_ok
    | with_reducible apply SelectOp_xorimm_ok
    | with_reducible apply SelectOp_xor_ok
    | with_reducible apply SelectOp_divu_base_ok
    | with_reducible apply SelectOp_modu_base_ok
    | with_reducible apply SelectOp_divs_base_ok
    | with_reducible apply SelectOp_mods_base_ok
    | with_reducible apply SelectOp_shrximm_ok
    | with_reducible apply SelectOp_shl_ok
    | with_reducible apply SelectOp_shr_ok
    | with_reducible apply SelectOp_shru_ok
    | with_reducible apply SelectOp_negf_ok
    | with_reducible apply SelectOp_absf_ok
    | with_reducible apply SelectOp_addf_ok
    | with_reducible apply SelectOp_subf_ok
    | with_reducible apply SelectOp_mulf_ok
    | with_reducible apply SelectOp_negfs_ok
    | with_reducible apply SelectOp_absfs_ok
    | with_reducible apply SelectOp_addfs_ok
    | with_reducible apply SelectOp_subfs_ok
    | with_reducible apply SelectOp_mulfs_ok
    | with_reducible apply SelectOp_compimm_ok
    | with_reducible apply SelectOp_comp_ok
    | with_reducible apply SelectOp_compu_ok
    | with_reducible apply SelectOp_compf_ok
    | with_reducible apply SelectOp_compfs_ok
    | with_reducible apply SelectOp_cast8unsigned_ok
    | with_reducible apply SelectOp_cast8signed_ok
    | with_reducible apply SelectOp_cast16unsigned_ok
    | with_reducible apply SelectOp_cast16signed_ok
    | with_reducible apply SelectOp_singleoffloat_ok
    | with_reducible apply SelectOp_floatofsingle_ok
    | with_reducible apply SelectOp_intoffloat_ok
    | with_reducible apply SelectOp_floatofint_ok
    | with_reducible apply SelectOp_intuoffloat_ok
    | with_reducible apply SelectOp_floatofintu_ok
    | with_reducible apply SelectOp_intofsingle_ok
    | with_reducible apply SelectOp_singleofint_ok
    | with_reducible apply SelectOp_intuofsingle_ok
    | with_reducible apply SelectOp_singleofintu_ok
    | with_reducible apply SplitLong_lowlong_ok
    | with_reducible apply SplitLong_intoflong_ok
    | with_reducible apply SplitLong_longoffloat_ok
    | with_reducible apply SplitLong_longuoffloat_ok
    | with_reducible apply SplitLong_floatoflong_ok
    | with_reducible apply SplitLong_floatoflongu_ok
    | with_reducible apply SplitLong_longuofsingle_ok
    | with_reducible apply SplitLong_singleoflong_ok
    | with_reducible apply SplitLong_singleoflongu_ok
    | with_reducible apply SplitLong_divlu_base_ok
    | with_reducible apply SplitLong_modlu_base_ok
    | with_reducible apply SplitLong_divls_base_ok
    | with_reducible apply SplitLong_modls_base_ok
    | with_reducible apply SelectLong_longconst_ok
    | with_reducible apply SelectLong_intoflong_ok
    | with_reducible apply SelectLong_longofint_ok
    | with_reducible apply SelectLong_longofintu_ok
    | with_reducible apply SelectLong_notl_ok
    | with_reducible apply SelectLong_andlimm_ok
    | with_reducible apply SelectLong_andl_ok
    | with_reducible apply SelectLong_orlimm_ok
    | with_reducible apply SelectLong_orl_ok
    | with_reducible apply SelectLong_xorlimm_ok
    | with_reducible apply SelectLong_xorl_ok
    | with_reducible apply SelectLong_shllimm_ok
    | with_reducible apply SelectLong_shrluimm_ok
    | with_reducible apply SelectLong_shrlimm_ok
    | with_reducible apply SelectLong_shll_ok
    | with_reducible apply SelectLong_shrl_ok
    | with_reducible apply SelectLong_shrlu_ok
    | with_reducible apply SelectLong_addlimm_ok
    | with_reducible apply SelectLong_addl_ok
    | with_reducible apply SelectLong_negl_ok
    | with_reducible apply SelectLong_subl_ok
    | with_reducible apply SelectLong_mullimm_base_ok
    | with_reducible apply SelectLong_mullimm_ok
    | with_reducible apply SelectLong_mull_ok
    | with_reducible apply SelectLong_mullhu_ok
    | with_reducible apply SelectLong_mullhs_ok
    | with_reducible apply SelectLong_shrxlimm_ok
    | with_reducible apply SelectLong_divlu_base_ok
    | with_reducible apply SelectLong_modlu_base_ok
    | with_reducible apply SelectLong_divls_base_ok
    | with_reducible apply SelectLong_modls_base_ok
    | with_reducible apply SelectLong_cmplu_ok
    | with_reducible apply SelectLong_cmpl_ok
    | with_reducible apply SelectLong_longoffloat_ok
    | with_reducible apply SelectLong_floatoflong_ok
    | with_reducible apply SelectLong_longofsingle_ok
    | with_reducible apply SelectLong_singleoflong_ok
    | with_reducible apply SelectDiv_divu_mul_ok
    | with_reducible apply SelectDiv_divuimm_ok
    | with_reducible apply SelectDiv_divu_ok
    | with_reducible apply SelectDiv_mod_from_div_ok
    | with_reducible apply SelectDiv_moduimm_ok
    | with_reducible apply SelectDiv_modu_ok
    | with_reducible apply SelectDiv_divs_mul_ok
    | with_reducible apply SelectDiv_divsimm_ok
    | with_reducible apply SelectDiv_divs_ok
    | with_reducible apply SelectDiv_modsimm_ok
    | with_reducible apply SelectDiv_mods_ok
    | with_reducible apply SelectDiv_modl_from_divl_ok
    | with_reducible apply SelectDiv_divlu_mull_ok
    | with_reducible apply SelectDiv_divlu_ok
    | with_reducible apply SelectDiv_modlu_ok
    | with_reducible apply SelectDiv_divls_mull_ok
    | with_reducible apply SelectDiv_divls_ok
    | with_reducible apply SelectDiv_modls_ok
    | with_reducible apply SelectDiv_divfimm_ok
    | with_reducible apply SelectDiv_divf_ok
    | with_reducible apply SelectDiv_divfsimm_ok
    | with_reducible apply SelectDiv_divfs_ok
    | with_reducible apply SelectOp_select_ok)

@[local simp] theorem SelectOp_addrsymbol_ok (ctx) (id) (ofs)  :
    exprOK (CompCert4Lean.X86.SelectOp.addrsymbol ctx id ofs) = true := by
  unfold CompCert4Lean.X86.SelectOp.addrsymbol
  selok

@[local simp] theorem SelectOp_addrstack_ok (ofs)  :
    exprOK (CompCert4Lean.X86.SelectOp.addrstack ofs) = true := by
  unfold CompCert4Lean.X86.SelectOp.addrstack
  selok

@[local simp] theorem SelectOp_notint_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.notint e) = true := by
  unfold CompCert4Lean.X86.SelectOp.notint CompCert4Lean.X86.SelectOp.notint_match
  selok

@[local simp] theorem SelectOp_addimm_ok (n) (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.addimm n e) = true := by
  unfold CompCert4Lean.X86.SelectOp.addimm CompCert4Lean.X86.SelectOp.addimm_match
  selok

@[local simp] theorem SelectOp_add_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.add e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.add CompCert4Lean.X86.SelectOp.add_match
  selok

@[local simp] theorem SelectOp_negint_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.negint e) = true := by
  unfold CompCert4Lean.X86.SelectOp.negint CompCert4Lean.X86.SelectOp.negint_match
  selok

@[local simp] theorem SelectOp_sub_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.sub e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.sub CompCert4Lean.X86.SelectOp.sub_match
  selok

@[local simp] theorem SelectOp_shlimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shlimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectOp.shlimm CompCert4Lean.X86.SelectOp.shlimm_match
  selok

@[local simp] theorem SelectOp_shruimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shruimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectOp.shruimm CompCert4Lean.X86.SelectOp.shruimm_match
  selok

@[local simp] theorem SelectOp_shrimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shrimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectOp.shrimm CompCert4Lean.X86.SelectOp.shrimm_match
  selok

@[local simp] theorem SelectOp_mulimm_base_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulimm_base n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulimm_base
  selok

@[local simp] theorem SelectOp_mulimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulimm CompCert4Lean.X86.SelectOp.mulimm_match
  selok

@[local simp] theorem SelectOp_mul_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mul e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mul CompCert4Lean.X86.SelectOp.mul_match
  selok

@[local simp] theorem SelectOp_mulhs_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulhs e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulhs
  selok

@[local simp] theorem SelectOp_mulhu_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulhu e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulhu
  selok

@[local simp] theorem SelectOp_andimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.andimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.andimm CompCert4Lean.X86.SelectOp.andimm_match
  selok

@[local simp] theorem SelectOp_and_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.and e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.and CompCert4Lean.X86.SelectOp.and_match
  selok

@[local simp] theorem SelectOp_orimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.orimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.orimm CompCert4Lean.X86.SelectOp.orimm_match
  selok

@[local simp] theorem SelectOp_or_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.or e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.or CompCert4Lean.X86.SelectOp.or_match
  selok

@[local simp] theorem SelectOp_xorimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.xorimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.xorimm CompCert4Lean.X86.SelectOp.xorimm_match
  selok

@[local simp] theorem SelectOp_xor_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.xor e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.xor CompCert4Lean.X86.SelectOp.xor_match
  selok

@[local simp] theorem SelectOp_divu_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.divu_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.divu_base
  selok

@[local simp] theorem SelectOp_modu_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.modu_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.modu_base
  selok

@[local simp] theorem SelectOp_divs_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.divs_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.divs_base
  selok

@[local simp] theorem SelectOp_mods_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mods_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mods_base
  selok

@[local simp] theorem SelectOp_shrximm_ok (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shrximm e1 n2) = true := by
  unfold CompCert4Lean.X86.SelectOp.shrximm
  selok

@[local simp] theorem SelectOp_shl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.shl CompCert4Lean.X86.SelectOp.shl_match
  selok

@[local simp] theorem SelectOp_shr_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shr e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.shr CompCert4Lean.X86.SelectOp.shr_match
  selok

@[local simp] theorem SelectOp_shru_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.shru e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.shru CompCert4Lean.X86.SelectOp.shru_match
  selok

@[local simp] theorem SelectOp_negf_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.negf e) = true := by
  unfold CompCert4Lean.X86.SelectOp.negf
  selok

@[local simp] theorem SelectOp_absf_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.absf e) = true := by
  unfold CompCert4Lean.X86.SelectOp.absf
  selok

@[local simp] theorem SelectOp_addf_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.addf e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.addf
  selok

@[local simp] theorem SelectOp_subf_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.subf e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.subf
  selok

@[local simp] theorem SelectOp_mulf_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulf e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulf
  selok

@[local simp] theorem SelectOp_negfs_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.negfs e) = true := by
  unfold CompCert4Lean.X86.SelectOp.negfs
  selok

@[local simp] theorem SelectOp_absfs_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.absfs e) = true := by
  unfold CompCert4Lean.X86.SelectOp.absfs
  selok

@[local simp] theorem SelectOp_addfs_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.addfs e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.addfs
  selok

@[local simp] theorem SelectOp_subfs_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.subfs e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.subfs
  selok

@[local simp] theorem SelectOp_mulfs_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.mulfs e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.mulfs
  selok

@[local simp] theorem SelectOp_compimm_ok (default) (sem) (c) (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.compimm default sem c e1 n2) = true := by
  unfold CompCert4Lean.X86.SelectOp.compimm CompCert4Lean.X86.SelectOp.compimm_match
  selok

@[local simp] theorem SelectOp_comp_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.comp c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.comp CompCert4Lean.X86.SelectOp.comp_match
  selok

@[local simp] theorem SelectOp_compu_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.compu c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.compu CompCert4Lean.X86.SelectOp.compu_match
  selok

@[local simp] theorem SelectOp_compf_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.compf c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.compf
  selok

@[local simp] theorem SelectOp_compfs_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.compfs c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.compfs
  selok

@[local simp] theorem SelectOp_cast8unsigned_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.cast8unsigned e) = true := by
  unfold CompCert4Lean.X86.SelectOp.cast8unsigned CompCert4Lean.X86.SelectOp.cast8unsigned_match
  selok

@[local simp] theorem SelectOp_cast8signed_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.cast8signed e) = true := by
  unfold CompCert4Lean.X86.SelectOp.cast8signed CompCert4Lean.X86.SelectOp.cast8signed_match
  selok

@[local simp] theorem SelectOp_cast16unsigned_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.cast16unsigned e) = true := by
  unfold CompCert4Lean.X86.SelectOp.cast16unsigned CompCert4Lean.X86.SelectOp.cast16unsigned_match
  selok

@[local simp] theorem SelectOp_cast16signed_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.cast16signed e) = true := by
  unfold CompCert4Lean.X86.SelectOp.cast16signed CompCert4Lean.X86.SelectOp.cast16signed_match
  selok

@[local simp] theorem SelectOp_singleoffloat_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.singleoffloat e) = true := by
  unfold CompCert4Lean.X86.SelectOp.singleoffloat
  selok

@[local simp] theorem SelectOp_floatofsingle_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.floatofsingle e) = true := by
  unfold CompCert4Lean.X86.SelectOp.floatofsingle
  selok

@[local simp] theorem SelectOp_intoffloat_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.intoffloat e) = true := by
  unfold CompCert4Lean.X86.SelectOp.intoffloat
  selok

@[local simp] theorem SelectOp_floatofint_ok [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.floatofint e) = true := by
  unfold CompCert4Lean.X86.SelectOp.floatofint CompCert4Lean.X86.SelectOp.floatofint_match
  selok

@[local simp] theorem SelectOp_intuoffloat_ok [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.intuoffloat e) = true := by
  unfold CompCert4Lean.X86.SelectOp.intuoffloat
  selok

@[local simp] theorem SelectOp_floatofintu_ok [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.floatofintu e) = true := by
  unfold CompCert4Lean.X86.SelectOp.floatofintu CompCert4Lean.X86.SelectOp.floatofintu_match
  selok

@[local simp] theorem SelectOp_intofsingle_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.intofsingle e) = true := by
  unfold CompCert4Lean.X86.SelectOp.intofsingle
  selok

@[local simp] theorem SelectOp_singleofint_ok [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.singleofint e) = true := by
  unfold CompCert4Lean.X86.SelectOp.singleofint CompCert4Lean.X86.SelectOp.singleofint_match
  selok

@[local simp] theorem SelectOp_intuofsingle_ok [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.intuofsingle e) = true := by
  unfold CompCert4Lean.X86.SelectOp.intuofsingle
  selok

@[local simp] theorem SelectOp_singleofintu_ok [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)] (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectOp.singleofintu e) = true := by
  unfold CompCert4Lean.X86.SelectOp.singleofintu CompCert4Lean.X86.SelectOp.singleofintu_match
  selok

@[local simp] theorem SelectOp_select_ok (ty : typ) (cond : condition) (args : exprlist)
    (e1 e2 : CminorSel.expr) (hty : CompCert4Lean.X86.SelectOp.select_supported ty = true)
    (h_args : exprlistOK args = true) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectOp.select ty cond args e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectOp.select
  cases ty <;> simp_all [CompCert4Lean.X86.SelectOp.select_supported] <;> split <;>
    simp_all [CompCert4Lean.Backend.RTLSupportedOps.select_swap_negate]

@[local simp] theorem SplitLong_lowlong_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.lowlong e) = true := by
  unfold CompCert4Lean.Backend.SplitLong.lowlong CompCert4Lean.Backend.SplitLong.lowlong_match
  selok

@[local simp] theorem SplitLong_intoflong_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.intoflong e) = true := by
  unfold CompCert4Lean.Backend.SplitLong.intoflong
  selok

@[local simp] theorem SplitLong_longoffloat_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.longoffloat arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.longoffloat
  selok

@[local simp] theorem SplitLong_longuoffloat_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.longuoffloat arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.longuoffloat
  selok

@[local simp] theorem SplitLong_floatoflong_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.floatoflong arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.floatoflong
  selok

@[local simp] theorem SplitLong_floatoflongu_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.floatoflongu arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.floatoflongu
  selok

@[local simp] theorem SplitLong_longuofsingle_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.longuofsingle arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.longuofsingle
  selok

@[local simp] theorem SplitLong_singleoflong_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.singleoflong arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.singleoflong
  selok

@[local simp] theorem SplitLong_singleoflongu_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (arg : CminorSel.expr) (h_arg : exprOK arg = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.singleoflongu arg) = true := by
  unfold CompCert4Lean.Backend.SplitLong.singleoflongu
  selok

@[local simp] theorem SplitLong_divlu_base_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.divlu_base e1 e2) = true := by
  unfold CompCert4Lean.Backend.SplitLong.divlu_base
  selok

@[local simp] theorem SplitLong_modlu_base_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.modlu_base e1 e2) = true := by
  unfold CompCert4Lean.Backend.SplitLong.modlu_base
  selok

@[local simp] theorem SplitLong_divls_base_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.divls_base e1 e2) = true := by
  unfold CompCert4Lean.Backend.SplitLong.divls_base
  selok

@[local simp] theorem SplitLong_modls_base_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SplitLong.modls_base e1 e2) = true := by
  unfold CompCert4Lean.Backend.SplitLong.modls_base
  selok

@[local simp] theorem SelectLong_longconst_ok (n)  :
    exprOK (CompCert4Lean.X86.SelectLong.longconst n) = true := by
  unfold CompCert4Lean.X86.SelectLong.longconst
  selok

@[local simp] theorem SelectLong_intoflong_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.intoflong e) = true := by
  unfold CompCert4Lean.X86.SelectLong.intoflong
  selok

@[local simp] theorem SelectLong_longofint_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.longofint e) = true := by
  unfold CompCert4Lean.X86.SelectLong.longofint
  selok

@[local simp] theorem SelectLong_longofintu_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.longofintu e) = true := by
  unfold CompCert4Lean.X86.SelectLong.longofintu
  selok

@[local simp] theorem SelectLong_notl_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.notl e) = true := by
  unfold CompCert4Lean.X86.SelectLong.notl CompCert4Lean.X86.SelectLong.notl_match
  selok

@[local simp] theorem SelectLong_andlimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.andlimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.andlimm CompCert4Lean.X86.SelectLong.andlimm_match
  selok

@[local simp] theorem SelectLong_andl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.andl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.andl CompCert4Lean.X86.SelectLong.andl_match
  selok

@[local simp] theorem SelectLong_orlimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.orlimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.orlimm CompCert4Lean.X86.SelectLong.orlimm_match
  selok

@[local simp] theorem SelectLong_orl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.orl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.orl CompCert4Lean.X86.SelectLong.orl_match
  selok

@[local simp] theorem SelectLong_xorlimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.xorlimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.xorlimm CompCert4Lean.X86.SelectLong.xorlimm_match
  selok

@[local simp] theorem SelectLong_xorl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.xorl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.xorl CompCert4Lean.X86.SelectLong.xorl_match
  selok

@[local simp] theorem SelectLong_shllimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shllimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectLong.shllimm CompCert4Lean.X86.SelectLong.shllimm_match
  selok

@[local simp] theorem SelectLong_shrluimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shrluimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectLong.shrluimm CompCert4Lean.X86.SelectLong.shrluimm_match
  selok

@[local simp] theorem SelectLong_shrlimm_ok (e1 : CminorSel.expr) (n) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shrlimm e1 n) = true := by
  unfold CompCert4Lean.X86.SelectLong.shrlimm CompCert4Lean.X86.SelectLong.shrlimm_match
  selok

@[local simp] theorem SelectLong_shll_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shll e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.shll
  selok

@[local simp] theorem SelectLong_shrl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shrl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.shrl
  selok

@[local simp] theorem SelectLong_shrlu_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shrlu e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.shrlu
  selok

@[local simp] theorem SelectLong_addlimm_ok (n) (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.addlimm n e) = true := by
  unfold CompCert4Lean.X86.SelectLong.addlimm CompCert4Lean.X86.SelectLong.addlimm_match
  selok

@[local simp] theorem SelectLong_addl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.addl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.addl CompCert4Lean.X86.SelectLong.addl_match
  selok

@[local simp] theorem SelectLong_negl_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.negl e) = true := by
  unfold CompCert4Lean.X86.SelectLong.negl
  selok

@[local simp] theorem SelectLong_subl_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.subl e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.subl CompCert4Lean.X86.SelectLong.subl_match
  selok

@[local simp] theorem SelectLong_mullimm_base_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.mullimm_base n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.mullimm_base
  selok

@[local simp] theorem SelectLong_mullimm_ok (n1) (e2 : CminorSel.expr) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.mullimm n1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.mullimm CompCert4Lean.X86.SelectLong.mullimm_match
  selok

@[local simp] theorem SelectLong_mull_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.mull e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.mull CompCert4Lean.X86.SelectLong.mull_match
  selok

@[local simp] theorem SelectLong_mullhu_ok (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.mullhu e1 n2) = true := by
  unfold CompCert4Lean.X86.SelectLong.mullhu
  selok

@[local simp] theorem SelectLong_mullhs_ok (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.mullhs e1 n2) = true := by
  unfold CompCert4Lean.X86.SelectLong.mullhs
  selok

@[local simp] theorem SelectLong_shrxlimm_ok (e : CminorSel.expr) (n) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.shrxlimm e n) = true := by
  unfold CompCert4Lean.X86.SelectLong.shrxlimm
  selok

@[local simp] theorem SelectLong_divlu_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.divlu_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.divlu_base
  selok

@[local simp] theorem SelectLong_modlu_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.modlu_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.modlu_base
  selok

@[local simp] theorem SelectLong_divls_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.divls_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.divls_base
  selok

@[local simp] theorem SelectLong_modls_base_ok (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.modls_base e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.modls_base
  selok

@[local simp] theorem SelectLong_cmplu_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.cmplu c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.cmplu
  selok

@[local simp] theorem SelectLong_cmpl_ok (c) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.X86.SelectLong.cmpl c e1 e2) = true := by
  unfold CompCert4Lean.X86.SelectLong.cmpl
  selok

@[local simp] theorem SelectLong_longoffloat_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.longoffloat e) = true := by
  unfold CompCert4Lean.X86.SelectLong.longoffloat
  selok

@[local simp] theorem SelectLong_floatoflong_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.floatoflong e) = true := by
  unfold CompCert4Lean.X86.SelectLong.floatoflong
  selok

@[local simp] theorem SelectLong_longofsingle_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.longofsingle e) = true := by
  unfold CompCert4Lean.X86.SelectLong.longofsingle
  selok

@[local simp] theorem SelectLong_singleoflong_ok (e : CminorSel.expr) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.X86.SelectLong.singleoflong e) = true := by
  unfold CompCert4Lean.X86.SelectLong.singleoflong
  selok

@[local simp] theorem SelectDiv_divu_mul_ok (p) (m)  :
    exprOK (CompCert4Lean.Backend.SelectDiv.divu_mul p m) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divu_mul
  selok

@[local simp] theorem SelectDiv_divuimm_ok (cfg) (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divuimm cfg e1 n2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divuimm
  selok

@[local simp] theorem SelectDiv_divu_ok (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divu cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divu
  selok

@[local simp] theorem SelectDiv_mod_from_div_ok (equo : CminorSel.expr) (n) (h_equo : exprOK equo = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.mod_from_div equo n) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.mod_from_div
  selok

@[local simp] theorem SelectDiv_moduimm_ok (cfg) (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.moduimm cfg e1 n2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.moduimm
  selok

@[local simp] theorem SelectDiv_modu_ok (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.modu cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.modu
  selok

@[local simp] theorem SelectDiv_divs_mul_ok (p) (m)  :
    exprOK (CompCert4Lean.Backend.SelectDiv.divs_mul p m) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divs_mul
  selok

@[local simp] theorem SelectDiv_divsimm_ok (cfg) (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divsimm cfg e1 n2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divsimm
  selok

@[local simp] theorem SelectDiv_divs_ok (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divs cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divs
  selok

@[local simp] theorem SelectDiv_modsimm_ok (cfg) (e1 : CminorSel.expr) (n2) (h_e1 : exprOK e1 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.modsimm cfg e1 n2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.modsimm
  selok

@[local simp] theorem SelectDiv_mods_ok (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.mods cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.mods
  selok

@[local simp] theorem SelectDiv_modl_from_divl_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (equo : CminorSel.expr) (n) (h_equo : exprOK equo = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.modl_from_divl equo n) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.modl_from_divl
  selok

@[local simp] theorem SelectDiv_divlu_mull_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (p) (m)  :
    exprOK (CompCert4Lean.Backend.SelectDiv.divlu_mull p m) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divlu_mull
  selok

@[local simp] theorem SelectDiv_divlu_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divlu cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divlu
  selok

@[local simp] theorem SelectDiv_modlu_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.modlu cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.modlu
  selok

@[local simp] theorem SelectDiv_divls_mull_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (p) (m)  :
    exprOK (CompCert4Lean.Backend.SelectDiv.divls_mull p m) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divls_mull
  selok

@[local simp] theorem SelectDiv_divls_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divls cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divls
  selok

@[local simp] theorem SelectDiv_modls_ok [hf : CompCert4Lean.Backend.SplitLong.helper_functions] (cfg) (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.modls cfg e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.modls
  selok

@[local simp] theorem SelectDiv_divfimm_ok [certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e : CminorSel.expr) (n) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divfimm e n) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divfimm
  selok

@[local simp] theorem SelectDiv_divf_ok [certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divf e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divf CompCert4Lean.Backend.SelectDiv.divf_match
  selok

@[local simp] theorem SelectDiv_divfsimm_ok [certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)] (e : CminorSel.expr) (n) (h_e : exprOK e = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divfsimm e n) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divfsimm
  selok

@[local simp] theorem SelectDiv_divfs_ok [certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)] (e1 : CminorSel.expr) (e2 : CminorSel.expr) (h_e1 : exprOK e1 = true) (h_e2 : exprOK e2 = true) :
    exprOK (CompCert4Lean.Backend.SelectDiv.divfs e1 e2) = true := by
  unfold CompCert4Lean.Backend.SelectDiv.divfs CompCert4Lean.Backend.SelectDiv.divfs_match
  selok

/-! ## Addressing, loads and builtin arguments -/

theorem addressing_ok (chunk : memory_chunk) (e : CminorSel.expr) (h : exprOK e = true) :
    exprlistOK (CompCert4Lean.X86.SelectOp.addressing chunk e).2 = true := by
  unfold CompCert4Lean.X86.SelectOp.addressing CompCert4Lean.X86.SelectOp.addressing_match
  selok

/-- Builtin arguments whose expressions are all supported. (`exprOK` also
excludes `Ebuiltin`: only `SplitLong`, unused on x86-64, builds one.) -/
def baOK : builtin_arg CminorSel.expr → Bool
  | .BA e => exprOK e
  | .BA_splitlong a b | .BA_addptr a b => baOK a && baOK b
  | _ => true

attribute [local simp] baOK

theorem builtin_arg_addr_ok (addr) (el : exprlist) (h : exprlistOK el = true) :
    baOK (CompCert4Lean.X86.SelectOp.builtin_arg_addr addr el) = true := by
  unfold CompCert4Lean.X86.SelectOp.builtin_arg_addr CompCert4Lean.X86.SelectOp.builtin_arg_addr_match
  selok

theorem builtin_arg_ok (e : CminorSel.expr) (h : exprOK e = true) :
    baOK (CompCert4Lean.X86.SelectOp.builtin_arg e) = true := by
  unfold CompCert4Lean.X86.SelectOp.builtin_arg CompCert4Lean.X86.SelectOp.builtin_arg_match
  repeat (first
    | (simp (config := {decide := true}) [*]; done)
    | split
    | (apply builtin_arg_addr_ok; simp_all)
    | simp_all (config := {decide := true}))

theorem platform_builtin_ok (b) (args : exprlist) (e : CminorSel.expr) (h : exprlistOK args = true)
    (he : CompCert4Lean.X86.SelectOp.platform_builtin b args = some e) : exprOK e = true := by
  unfold CompCert4Lean.X86.SelectOp.platform_builtin at he
  split at he <;> simp_all <;> (cases he; simp_all)

/-! ## Selection of expressions -/

section Sel

open CompCert4Lean.Backend.Selection

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [hf : CompCert4Lean.Backend.SplitLong.helper_functions]

-- The lemmas share Selection's certificate and helper instances; not all use every one.
set_option linter.unusedSectionVars false

theorem sel_constant_ok (cfg : CompCert4Lean.Config.CompilerConfig) (cst : Cminor.constant) :
    exprOK (sel_constant cfg cst) = true := by
  cases cst <;> simp only [sel_constant] <;> selok

theorem sel_unop_ok (op : Cminor.unary_operation) (e : CminorSel.expr) (h : exprOK e = true) :
    exprOK (sel_unop op e) = true := by
  cases op <;> simp only [sel_unop] <;> selok

theorem sel_binop_ok (cfg : CompCert4Lean.Config.CompilerConfig) (op : Cminor.binary_operation)
    (e1 e2 : CminorSel.expr) (h1 : exprOK e1 = true) (h2 : exprOK e2 = true) :
    exprOK (sel_binop cfg op e1 e2) = true := by
  cases op <;> simp only [sel_binop] <;> selok

theorem condexpr_of_expr_ok : ∀ (e : CminorSel.expr), exprOK e = true →
    condexprOK (condexpr_of_expr e) = true
  | .Eop (.Ocmp c) el, h => by simpa [condexpr_of_expr] using h
  | .Econdition a b c, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      simp only [condexpr_of_expr, condexprOK, Bool.and_eq_true]
      exact ⟨⟨h.1.1, condexpr_of_expr_ok b h.1.2⟩, condexpr_of_expr_ok c h.2⟩
  | .Elet a b, h => by
      simp only [exprOK, Bool.and_eq_true] at h
      simp only [condexpr_of_expr, condexprOK, Bool.and_eq_true]
      exact ⟨h.1, condexpr_of_expr_ok b h.2⟩
  | .Evar _, h | .Eload _ _ _, h | .Eletvar _, h | .Ebuiltin _ _, h
  | .Eexternal _ _ _, h => by simp_all [condexpr_of_expr]
  | .Eop op el, h => by
      cases op <;> simp_all [condexpr_of_expr]

theorem condition_of_expr_ok (e : CminorSel.expr) (h : exprOK e = true) :
    exprlistOK (condition_of_expr e).2 = true := by
  unfold condition_of_expr
  split <;> simp_all

theorem sel_select_ok (ty : typ) (c a b : CminorSel.expr) (hc : exprOK c = true)
    (ha : exprOK a = true) (hb : exprOK b = true) :
    exprOK (sel_select ty c a b) = true := by
  unfold sel_select
  split
  rename_i cond args heq
  have hargs : exprlistOK args = true := by simpa [heq] using condition_of_expr_ok c hc
  split
  · exact SelectOp_select_ok _ _ _ _ _ (by assumption) hargs ha hb
  · simp [condexpr_of_expr_ok c hc, ha, hb]

theorem load_ok (chunk : memory_chunk) (e : CminorSel.expr) (hc : chunkOK chunk = true)
    (h : exprOK e = true) : exprOK (load chunk e) = true := by
  unfold load
  split
  rename_i mode args heq
  simp only [exprOK, Bool.and_eq_true]
  exact ⟨hc, by simpa [heq] using addressing_ok chunk e h⟩

/-! ## Cminor: no unsupported chunk -/

/-- A Cminor expression with no `Many32`/`Many64` load. -/
def cminorExprOK : Cminor.expr → Bool
  | .Eload chunk a => chunkOK chunk && cminorExprOK a
  | .Eunop _ a => cminorExprOK a
  | .Ebinop _ a b => cminorExprOK a && cminorExprOK b
  | _ => true

/-- A Cminor statement with no `Many32`/`Many64` load or store. -/
def cminorStmtOK : Cminor.stmt → Bool
  | .Sassign _ a => cminorExprOK a
  | .Sstore chunk a v => chunkOK chunk && cminorExprOK a && cminorExprOK v
  | .Scall _ _ fn args => cminorExprOK fn && args.all cminorExprOK
  | .Stailcall _ fn args => cminorExprOK fn && args.all cminorExprOK
  | .Sbuiltin _ _ args => args.all cminorExprOK
  | .Sseq a b => cminorStmtOK a && cminorStmtOK b
  | .Sifthenelse c a b => cminorExprOK c && cminorStmtOK a && cminorStmtOK b
  | .Sloop a | .Sblock a | .Slabel _ a => cminorStmtOK a
  | .Sswitch _ e _ _ => cminorExprOK e
  | .Sreturn (some e) => cminorExprOK e
  | _ => true

def CminorProgramOK (p : Cminor.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → cminorStmtOK f.fn_body = true

attribute [local simp] cminorExprOK cminorStmtOK

theorem sel_expr_ok (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (e : Cminor.expr), cminorExprOK e = true → exprOK (sel_expr cfg e) = true
  | .Evar _, _ => by simp [sel_expr]
  | .Econst c, _ => by simp only [sel_expr]; exact sel_constant_ok cfg c
  | .Eunop op a, h => by
      simp only [sel_expr]; exact sel_unop_ok op _ (sel_expr_ok cfg a (by simpa using h))
  | .Ebinop op a b, h => by
      simp only [cminorExprOK, Bool.and_eq_true] at h
      simp only [sel_expr]
      exact sel_binop_ok cfg op _ _ (sel_expr_ok cfg a h.1) (sel_expr_ok cfg b h.2)
  | .Eload chunk a, h => by
      simp only [cminorExprOK, Bool.and_eq_true] at h
      simp only [sel_expr]
      exact load_ok chunk _ h.1 (sel_expr_ok cfg a h.2)

theorem sel_exprlist_ok (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (l : List Cminor.expr), l.all cminorExprOK = true → exprlistOK (sel_exprlist cfg l) = true
  | [], _ => by simp [sel_exprlist]
  | a :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp [sel_exprlist, sel_expr_ok cfg a h.1, sel_exprlist_ok cfg rest h.2]

theorem sel_select_expr_ok (cfg : CompCert4Lean.Config.CompilerConfig) (ty : typ)
    (hty : CompCert4Lean.X86.SelectOp.select_supported ty = true)
    (a b c : Cminor.expr) (ha : cminorExprOK a = true) (hb : cminorExprOK b = true)
    (hc : cminorExprOK c = true) : exprOK (sel_select_expr cfg ty a b c) = true := by
  unfold sel_select_expr
  split
  rename_i cond args heq
  apply SelectOp_select_ok _ _ _ _ _ hty
  · simpa [heq] using condition_of_expr_ok _ (sel_expr_ok cfg a ha)
  · exact sel_expr_ok cfg b hb
  · exact sel_expr_ok cfg c hc

/-! ## Statements -/

def exitexprOK : exitexpr → Bool
  | .XEexit _ => true
  | .XEjumptable e _ => exprOK e
  | .XEcondition c a b => condexprOK c && exitexprOK a && exitexprOK b
  | .XElet e b => exprOK e && exitexprOK b

def calleeOK : Sum CminorSel.expr ident → Bool
  | .inl e => exprOK e
  | .inr _ => true

/-- The CminorSel counterpart of `RTLSupportedOps.NoUnsupportedOps`: every
expression the statement evaluates is supported. -/
def stmtOK : CminorSel.stmt → Bool
  | .Sskip | .Sexit _ | .Sgoto _ | .Sreturn none => true
  | .Sassign _ e => exprOK e
  | .Sstore chunk _ args v => chunkOK chunk && exprlistOK args && exprOK v
  | .Scall _ _ fn args => calleeOK fn && exprlistOK args
  | .Stailcall _ fn args => calleeOK fn && exprlistOK args
  | .Sbuiltin _ _ args => args.all baOK
  | .Sseq a b => stmtOK a && stmtOK b
  | .Sifthenelse c a b => condexprOK c && stmtOK a && stmtOK b
  | .Sloop a | .Sblock a | .Slabel _ a => stmtOK a
  | .Sswitch x => exitexprOK x
  | .Sreturn (some e) => exprOK e

attribute [local simp] exitexprOK calleeOK stmtOK

theorem sel_builtin_arg_ok (cfg : CompCert4Lean.Config.CompilerConfig) (e : Cminor.expr)
    (c : builtin_arg_constraint) (h : cminorExprOK e = true) :
    baOK (sel_builtin_arg cfg e c) = true := by
  unfold sel_builtin_arg
  have he := sel_expr_ok cfg e h
  dsimp only
  split
  · exact builtin_arg_ok _ he
  · simpa using he

theorem sel_builtin_args_ok (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (l : List Cminor.expr) (cs : List builtin_arg_constraint), l.all cminorExprOK = true →
      (sel_builtin_args cfg l cs).all baOK = true
  | [], _, _ => by simp [sel_builtin_args]
  | a :: rest, cs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [sel_builtin_args, List.all_cons, Bool.and_eq_true]
      exact ⟨sel_builtin_arg_ok cfg a _ h.1, sel_builtin_args_ok cfg rest _ h.2⟩

theorem sel_known_builtin_ok (bf : CompCert4Lean.Common.Builtins.builtin_function) (args : exprlist) (e : CminorSel.expr)
    (h : exprlistOK args = true) (he : sel_known_builtin bf args = some e) : exprOK e = true := by
  unfold sel_known_builtin at he
  split at he
  · exact platform_builtin_ok _ _ _ h he
  · cases he
    simp only [exprlistOK, Bool.and_eq_true] at h
    exact sel_select_ok _ _ _ _ h.1 h.2.1 h.2.2.1
  · cases he; simp_all [CompCert4Lean.X86.SelectOp.absf]
  · cases he; simp_all [CompCert4Lean.X86.SelectOp.absfs]
  · cases he

theorem sel_builtin_default_ok (cfg : CompCert4Lean.Config.CompilerConfig) (optid) (ef)
    (args : List Cminor.expr) (h : args.all cminorExprOK = true) :
    stmtOK (sel_builtin_default cfg optid ef args) = true := by
  simp only [sel_builtin_default, stmtOK]
  exact sel_builtin_args_ok cfg _ _ h

theorem sel_builtin_ok (cfg : CompCert4Lean.Config.CompilerConfig) (optid) (ef)
    (args : List Cminor.expr) (h : args.all cminorExprOK = true) :
    stmtOK (sel_builtin cfg optid ef args) = true := by
  unfold sel_builtin
  split
  · split
    · split
      · split
        · rename_i a ha
          simp only [stmtOK]
          exact sel_known_builtin_ok _ _ _ (sel_exprlist_ok cfg args h) ha
        · exact sel_builtin_default_ok cfg _ _ _ h
      · simp [Sno_op]
    · exact sel_builtin_default_ok cfg _ _ _ h
  · exact sel_builtin_default_ok cfg _ _ _ h

theorem sel_switch_ok (make_cmp_eq make_cmp_ltu make_sub :
      CminorSel.expr → CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z → CminorSel.expr)
    (make_to_int : CminorSel.expr → CminorSel.expr)
    (h1 : ∀ e n, exprOK e = true → exprOK (make_cmp_eq e n) = true)
    (h2 : ∀ e n, exprOK e = true → exprOK (make_cmp_ltu e n) = true)
    (h3 : ∀ e n, exprOK e = true → exprOK (make_sub e n) = true)
    (h4 : ∀ e, exprOK e = true → exprOK (make_to_int e) = true) :
    ∀ arg t, exitexprOK (sel_switch make_cmp_eq make_cmp_ltu make_sub make_to_int arg t) = true
  | arg, .CTaction _ => by simp [sel_switch]
  | arg, .CTifeq key act t => by
      simp only [sel_switch, exitexprOK, Bool.and_eq_true]
      exact ⟨⟨condexpr_of_expr_ok _ (h1 _ _ (by simp)), trivial⟩,
        sel_switch_ok _ _ _ _ h1 h2 h3 h4 arg t⟩
  | arg, .CTiflt key t1 t2 => by
      simp only [sel_switch, exitexprOK, Bool.and_eq_true]
      exact ⟨⟨condexpr_of_expr_ok _ (h2 _ _ (by simp)), sel_switch_ok _ _ _ _ h1 h2 h3 h4 arg t1⟩,
        sel_switch_ok _ _ _ _ h1 h2 h3 h4 arg t2⟩
  | arg, .CTjumptable ofs sz tbl t => by
      simp only [sel_switch, exitexprOK, Bool.and_eq_true]
      exact ⟨h3 _ _ (by simp), ⟨condexpr_of_expr_ok _ (h2 _ _ (by simp)), h4 _ (by simp)⟩,
        sel_switch_ok _ _ _ _ h1 h2 h3 h4 (arg + 1) t⟩

theorem sel_switch_int_ok (arg t) : exitexprOK (sel_switch_int arg t) = true := by
  unfold sel_switch_int
  apply sel_switch_ok <;> intros <;> selok

theorem sel_switch_long_ok (arg t) : exitexprOK (sel_switch_long arg t) = true := by
  unfold sel_switch_long
  apply sel_switch_ok <;> intros <;> selok

theorem classify_stmt_ok : ∀ (s : Cminor.stmt) (id : ident) (a : Cminor.expr),
    classify_stmt s = .SCassign id a → cminorStmtOK s = true → cminorExprOK a = true
  | .Sassign id' b, id, a, hc, hs => by
      simp only [classify_stmt] at hc
      split at hc
      · split at hc
        · cases hc
        · cases hc; simp_all
      · cases hc; simp_all
  | .Sseq s1 s2, id, a, hc, hs => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [classify_stmt] at hc
      split at hc
      · exact classify_stmt_ok s2 id a hc hs.2
      · exact classify_stmt_ok s1 id a hc hs.1
      · cases hc
  | .Sskip, _, _, hc, _ | .Sstore .., _, _, hc, _ | .Scall .., _, _, hc, _
  | .Stailcall .., _, _, hc, _ | .Sifthenelse .., _, _, hc, _
  | .Sloop .., _, _, hc, _ | .Sblock .., _, _, hc, _ | .Sexit .., _, _, hc, _
  | .Sswitch .., _, _, hc, _ | .Sreturn .., _, _, hc, _ | .Slabel .., _, _, hc, _
  | .Sgoto .., _, _, hc, _ => by simp [classify_stmt] at hc
  | .Sbuiltin optid ef args, _, _, hc, _ => by
      cases optid <;> cases ef <;> simp [classify_stmt] at hc

theorem if_conversion_base_ok (cfg : CompCert4Lean.Config.CompilerConfig) (oracle) (ki) (env)
    (cond : Cminor.expr) (id : ident) (ifso ifnot : Cminor.expr) (kont) (s)
    (hc : cminorExprOK cond = true) (h1 : cminorExprOK ifso = true)
    (h2 : cminorExprOK ifnot = true)
    (h : if_conversion_base cfg oracle ki env cond id ifso ifnot kont = some s) :
    stmtOK s = true := by
  unfold if_conversion_base at h
  dsimp only at h
  split at h
  · rename_i hif
    cases h
    simp only [Bool.and_eq_true] at hif
    simp only [stmtOK]
    exact sel_select_expr_ok cfg _ hif.1.1.1.1 _ _ _ hc h1 h2
  · cases h

theorem if_conversion_ok (cfg : CompCert4Lean.Config.CompilerConfig) (oracle) (ki) (env)
    (cond : Cminor.expr) (ifso ifnot : Cminor.stmt) (kont) (s)
    (hc : cminorExprOK cond = true) (h1 : cminorStmtOK ifso = true)
    (h2 : cminorStmtOK ifnot = true)
    (h : if_conversion cfg oracle ki env cond ifso ifnot kont = some s) :
    stmtOK s = true := by
  unfold if_conversion at h
  split at h
  · rename_i id a _ hb
    exact if_conversion_base_ok cfg oracle ki env cond _ _ _ _ _ hc rfl
      (classify_stmt_ok _ _ _ hb h2) h
  · rename_i id a ha _
    exact if_conversion_base_ok cfg oracle ki env cond _ _ _ _ _ hc
      (classify_stmt_ok _ _ _ ha h1) rfl h
  · rename_i id1 a1 id2 a2 ha hb
    split at h
    · exact if_conversion_base_ok cfg oracle ki env cond _ _ _ _ _ hc
        (classify_stmt_ok _ _ _ ha h1) (classify_stmt_ok _ _ _ hb h2) h
    · cases h
  · cases h

theorem sel_stmt_ok (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef) (ki) (env) :
    ∀ (s : Cminor.stmt) (k s' : CminorSel.stmt), cminorStmtOK s = true →
      sel_stmt cfg oracle dm ki env s k = .OK s' → stmtOK s' = true
  | .Sskip, _, _, _, h => by simp [sel_stmt] at h; subst h; rfl
  | .Sassign id e, _, _, hs, h => by
      simp [sel_stmt] at h; subst h
      simpa using sel_expr_ok cfg e (by simpa using hs)
  | .Sstore chunk a v, _, _, hs, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      unfold sel_stmt at h
      split at h
      rename_i mode args heq
      simp at h; subst h
      simp only [stmtOK, Bool.and_eq_true]
      exact ⟨⟨hs.1.1, by simpa [heq] using addressing_ok chunk _ (sel_expr_ok cfg a hs.1.2)⟩,
        sel_expr_ok cfg v hs.2⟩
  | .Scall optid sg fn args, _, _, hs, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      split
      · simp [sel_expr_ok cfg fn hs.1, sel_exprlist_ok cfg args hs.2]
      · simp [sel_exprlist_ok cfg args hs.2]
      · split
        · exact sel_builtin_ok cfg _ _ _ hs.2
        · split
          · simp [sel_exprlist_ok cfg args hs.2]
          · simp [sel_expr_ok cfg fn hs.1, sel_exprlist_ok cfg args hs.2]
  | .Stailcall sg fn args, _, _, hs, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      split
      · simp [sel_exprlist_ok cfg args hs.2]
      · simp [sel_expr_ok cfg fn hs.1, sel_exprlist_ok cfg args hs.2]
  | .Sbuiltin optid ef args, _, _, hs, h => by
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      exact sel_builtin_ok cfg _ _ _ (by simpa using hs)
  | .Sseq s1 s2, k, s', hs, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [sel_stmt] at h
      split at h
      · cases h
      · rename_i s2' h2
        split at h
        · cases h
        · rename_i s1' h1
          cases h
          simp only [stmtOK, Bool.and_eq_true]
          exact ⟨sel_stmt_ok cfg oracle dm ki env s1 _ _ hs.1 h1,
            sel_stmt_ok cfg oracle dm ki env s2 _ _ hs.2 h2⟩
  | .Sifthenelse c s1 s2, k, s', hs, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [sel_stmt] at h
      split at h
      · rename_i s0 hif
        cases h
        exact if_conversion_ok cfg oracle ki env c s1 s2 k _ hs.1.1 hs.1.2 hs.2 hif
      · split at h
        · rename_i s1' s2' h1 h2
          cases h
          simp only [stmtOK, Bool.and_eq_true]
          exact ⟨⟨condexpr_of_expr_ok _ (sel_expr_ok cfg c hs.1.1),
            sel_stmt_ok cfg oracle dm ki env s1 _ _ hs.1.2 h1⟩,
            sel_stmt_ok cfg oracle dm ki env s2 _ _ hs.2 h2⟩
        · cases h
        · cases h
  | .Sloop body, k, s', hs, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb
        cases h
        simp only [stmtOK]
        exact sel_stmt_ok cfg oracle dm ki env body _ _ (by simpa using hs) hb
      · cases h
  | .Sblock body, k, s', hs, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb
        cases h
        simp only [stmtOK]
        exact sel_stmt_ok cfg oracle dm ki env body _ _ (by simpa using hs) hb
      · cases h
  | .Slabel lbl body, k, s', hs, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb
        cases h
        simp only [stmtOK]
        exact sel_stmt_ok cfg oracle dm ki env body _ _ (by simpa using hs) hb
      · cases h
  | .Sexit n, _, _, _, h => by simp [sel_stmt] at h; subst h; rfl
  | .Sgoto n, _, _, _, h => by simp [sel_stmt] at h; subst h; rfl
  | .Sreturn none, _, _, _, h => by simp [sel_stmt] at h; subst h; rfl
  | .Sreturn (some e), _, _, hs, h => by
      simp [sel_stmt] at h; subst h
      simpa using sel_expr_ok cfg e (by simpa using hs)
  | .Sswitch false e cases dfl, _, _, hs, h => by
      simp only [sel_stmt] at h
      split at h
      · cases h
        simp only [stmtOK, exitexprOK, Bool.and_eq_true]
        exact ⟨sel_expr_ok cfg e (by simpa using hs), sel_switch_int_ok _ _⟩
      · cases h
  | .Sswitch true e cases dfl, _, _, hs, h => by
      simp only [sel_stmt] at h
      split at h
      · cases h
        simp only [stmtOK, exitexprOK, Bool.and_eq_true]
        exact ⟨sel_expr_ok cfg e (by simpa using hs), sel_switch_long_ok _ _⟩
      · cases h

end Sel

/-! ## Functions and programs -/

/-- Every internal function of a partially transformed program comes from an
internal function of the source. -/
theorem transform_partial_program_internal {A B V : Type}
    (tf : A → CompCert4Lean.Common.Errors.res B) (p : CompCert4Lean.Common.AST.program (fundef A) V)
    (p' : CompCert4Lean.Common.AST.program (fundef B) V)
    (ht : transform_partial_program (transf_partial_fundef tf) p = .OK p') :
    ∀ i f', (i, Gfun (Internal f')) ∈ p'.prog_defs →
      ∃ f, (i, Gfun (Internal f)) ∈ p.prog_defs ∧ tf f = .OK f' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (CompCert4Lean.Common.Errors.OK v : CompCert4Lean.Common.Errors.res V))
      p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      cases ht
      intro i f' hm
      obtain ⟨fd, hin, hfd⟩ :=
        CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
      cases fd with
      | External ef => simp [transf_partial_fundef] at hfd
      | Internal f =>
          simp only [transf_partial_fundef] at hfd
          cases hf : tf f with
          | Error _ => simp [hf] at hfd
          | OK g =>
              simp [hf] at hfd
              subst hfd
              exact ⟨f, hin, hf⟩

def CminorSelProgramOK (p : CminorSel.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → stmtOK f.fn_body = true

section Prog

open CompCert4Lean.Backend.Selection

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

theorem sel_function_ok (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm) (hf : CompCert4Lean.Backend.SplitLong.helper_functions) (f : Cminor.function)
    (f' : CminorSel.function) (hs : cminorStmtOK f.fn_body = true)
    (h : sel_function cfg oracle dm hf f = .OK f') : stmtOK f'.fn_body = true := by
  unfold sel_function at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i body' hb
      cases h
      exact sel_stmt_ok (hf := hf) cfg oracle dm _ _ _ _ _ hs hb

/-- Selection's output has no unsupported operation or chunk, provided its
Cminor input has no `Many32`/`Many64` chunk. -/
theorem sel_program_ok (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (p : Cminor.program) (p' : CminorSel.program) (hp : CminorProgramOK p)
    (h : sel_program cfg oracle p = .OK p') : CminorSelProgramOK p' := by
  unfold sel_program at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf _
    intro i f' hm
    obtain ⟨f, hin, hf'⟩ := transform_partial_program_internal _ p p' h i f' hm
    exact sel_function_ok cfg oracle _ hf f f' (hp i f hin) hf'

end Prog

end CompCert4Lean.Backend.SelectionSupportedOps
