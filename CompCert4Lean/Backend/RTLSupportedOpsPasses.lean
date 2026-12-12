import CompCert4Lean.Backend.RTLSupportedOps
import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.Constprop
import CompCert4Lean.Backend.CSE
import CompCert4Lean.Backend.Deadcode

/-!
# Constprop, CSE and Deadcode keep `NoUnsupportedOps`

None of the three passes introduces `Omakelong`, `Ohighlong`, a float `Osel`
or a `Many32`/`Many64` chunk. Constprop's and CSE's rewrites of an `Osel`
keep its type, and every other rewrite produces integer operations, moves or
constants. Loads and stores keep their chunk.
-/

namespace CompCert4Lean.Backend.RTLSupportedOps

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.RTLtyping
open CompCert4Lean.X86.Op
open CompCert4Lean.X86.ConstpropOp

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-! ## Lifting per-instruction preservation -/

theorem transf_function_ok (tr : node → instruction → instruction) (f : function)
    (htr : ∀ pc i, PTree.get pc f.fn_code = some i → instrOK i = true →
      instrOK (tr pc i) = true)
    (h : NoUnsupportedOps f) : NoUnsupportedOps (RTL.transf_function tr f) := by
  intro pc i' hi'
  have hi' := (get_transf tr f pc).symm.trans hi'
  cases hi : PTree.get pc f.fn_code with
  | none => simp [hi] at hi'
  | some i =>
      simp only [hi, Option.map_some, Option.some.injEq] at hi'
      subst hi'
      exact htr pc i hi (h pc i hi)

theorem transform_program_ok (tf : function → function)
    (htf : ∀ f, NoUnsupportedOps f → NoUnsupportedOps (tf f)) (p : program)
    (h : NoUnsupportedOpsProgram p) :
    NoUnsupportedOpsProgram (transform_program (transf_fundef tf) p) := by
  intro id fd hin
  obtain ⟨⟨j, gd⟩, hin', heq⟩ := List.mem_map.mp hin
  cases gd with
  | Gfun fd0 =>
      cases fd0 with
      | Internal f0 =>
          cases heq
          exact htf f0 (h _ _ hin')
      | External ef =>
          cases heq
          trivial
  | Gvar v => cases heq

theorem transform_partial_program_ok (tf : function → res function)
    (htf : ∀ f f', tf f = OK f' → NoUnsupportedOps f → NoUnsupportedOps f')
    (p p' : program) (ht : transform_partial_program (transf_partial_fundef tf) p = OK p')
    (h : NoUnsupportedOpsProgram p) : NoUnsupportedOpsProgram p' := by
  unfold transform_partial_program transform_partial_program2 at ht
  cases hd : transf_globdefs (fun _ f => transf_partial_fundef tf f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at ht
  | OK defs =>
      simp [hd] at ht
      have hdefs : p'.prog_defs = defs := by injection ht with ht'; subst ht'; rfl
      intro id fd' hin
      rw [hdefs] at hin
      obtain ⟨fd, hin', hfd⟩ := transf_globdefs_mem _ _ _ _ hd id _ hin
      cases fd with
      | External ef =>
          simp [transf_partial_fundef] at hfd
          cases hfd
          trivial
      | Internal f =>
          simp only [transf_partial_fundef] at hfd
          cases hf : tf f with
          | Error _ => simp [hf] at hfd
          | OK g =>
              simp [hf] at hfd
              cases hfd
              exact htf f g hf (h id _ hin')

/-! ## Constprop -/

theorem const_for_result_ok (cfg : Cfg) (ctx : _) (a : _) (op : operation)
    (h : const_for_result cfg ctx a = some op) : opOK op = true := by
  unfold const_for_result at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp only [Option.some.injEq] at h; subst h; unfold Olea_ptr; split <;> rfl)
    | cases h

theorem cond_strength_reduction_select_swap (c : condition) (args : List _) (vl : List _) :
    CompCert4Lean.X86.SelectOp.select_swap (cond_strength_reduction c args vl).1 =
      CompCert4Lean.X86.SelectOp.select_swap c := by
  unfold cond_strength_reduction cond_strength_reduction_match
  split <;> rfl

theorem opOK_Osel_cond_strength_reduction (c : condition) (ty : typ) (args : List _)
    (vl : List _) : opOK (.Osel (cond_strength_reduction c args vl).1 ty) = opOK (.Osel c ty) := by
  simp only [opOK, cond_strength_reduction_select_swap]

theorem op_strength_reduction_ok
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (op : operation) (args : List _) (vl : List _) (hop : opOK op = true) :
    opOK (op_strength_reduction cfg op args vl).1 = true := by
  unfold op_strength_reduction
  split
  all_goals first
    | exact hop
    | (simp only [make_cmp_base, make_cmp_imm_eq, make_cmp_imm_ne, make_cmp, make_select, make_addimm, make_shlimm, make_shrimm, make_shruimm, make_mulimm, make_andimm, make_orimm, make_xorimm, make_divimm, make_divuimm, make_moduimm, make_addlimm, make_shllimm, make_shrlimm, make_shrluimm, make_mullimm, make_andlimm, make_orlimm, make_xorlimm, make_divlimm, make_divluimm, make_modluimm, make_mulfimm, make_mulfsimm, make_cast8signed, make_cast8unsigned, make_cast16signed, make_cast16unsigned]
       repeat' (first | (dsimp only) | split)
       all_goals first | rfl | exact hop | (rw [opOK_Osel_cond_strength_reduction]; exact hop))

/-! ## CSE -/

theorem combine_op_ok (get : _) (op op' : operation) (args args' : List _)
    (h : CompCert4Lean.X86.CombineOp.combine_op get op args = some (op', args'))
    (hop : opOK op = true) : opOK op' = true := by
  unfold CompCert4Lean.X86.CombineOp.combine_op at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; first | rfl | exact hop | (split <;> rfl) | (simp_all [opOK, select_swap_negate]))
    | cases h

theorem reduce_rec_ok {A : Type} (P : A → Prop)
    (f : (CompCert4Lean.Backend.CSEdomain.valnum → Option CompCert4Lean.Backend.CSEdomain.rhs) → A → List CompCert4Lean.Backend.CSEdomain.valnum → Option (A × List CompCert4Lean.Backend.CSEdomain.valnum))
    (hf : ∀ get a args a' args', f get a args = some (a', args') → P a → P a')
    (n : CompCert4Lean.Backend.CSEdomain.numbering) : ∀ (k : Nat) (a : A) (vl : List CompCert4Lean.Backend.CSEdomain.valnum) a' rl,
      CSE.reduce_rec f n k a vl = some (a', rl) → P a → P a'
  | 0, _, _, _, _, h, _ => by simp [CSE.reduce_rec] at h
  | k + 1, a, vl, a', rl, h, ha => by
      simp only [CSE.reduce_rec] at h
      split at h
      · cases h
      · rename_i a1 args1 h1
        have ha1 := hf _ _ _ _ _ h1 ha
        split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact ha1
          · cases h
        · rename_i res hres
          cases h
          exact reduce_rec_ok P f hf n k a1 args1 _ _ hres ha1

theorem reduce_ok {A : Type} (P : A → Prop)
    (f : (CompCert4Lean.Backend.CSEdomain.valnum → Option CompCert4Lean.Backend.CSEdomain.rhs) → A → List CompCert4Lean.Backend.CSEdomain.valnum → Option (A × List CompCert4Lean.Backend.CSEdomain.valnum))
    (hf : ∀ get a args a' args', f get a args = some (a', args') → P a → P a')
    (n : CompCert4Lean.Backend.CSEdomain.numbering) (a : A) (rl : List _) (vl : List CompCert4Lean.Backend.CSEdomain.valnum) (ha : P a) :
    P (CSE.reduce f n a rl vl).1 := by
  unfold CSE.reduce
  split
  · exact ha
  · rename_i res hres
    obtain ⟨a', rl'⟩ := res
    exact reduce_rec_ok P f hf n 4 a vl a' rl' hres ha

theorem cse_transf_instr_ok (dm : _) (n : CompCert4Lean.Backend.CSEdomain.numbering) (i : instruction)
    (h : instrOK i = true) : instrOK (CSE.transf_instr dm n i) = true := by
  cases i with
  | Iop op args res s =>
      simp only [CSE.transf_instr]
      split
      · exact h
      · split
        · rfl
        · exact reduce_ok (fun op => opOK op = true) _
            (fun get a args a' args' h1 h2 => combine_op_ok get a a' args args' h1 h2) _ _ _ _ h
  | Iload chunk addr args dst s =>
      simp only [CSE.transf_instr]
      split
      · rfl
      · exact h
  | Istore chunk addr args src s => exact h
  | Icall sg ros args res s =>
      simp only [CSE.transf_instr]
      repeat' (first | (dsimp only) | split)
      all_goals first | rfl | contradiction
  | Ibuiltin ef args res s =>
      unfold CSE.transf_instr
      repeat' (first | (dsimp only) | split)
      all_goals first | rfl | contradiction
  | Icond cond args s1 s2 =>
      simp only [CSE.transf_instr]
      repeat' (first | (dsimp only) | split)
      all_goals first | rfl | contradiction
  | _ => exact h

theorem cse_transf_program_ok
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (ht : CSE.transf_program cfg p = .OK p')
    (h : NoUnsupportedOpsProgram p) : NoUnsupportedOpsProgram p' := by
  refine transform_partial_program_ok _ ?_ p p' ht h
  intro f f' hf hok
  unfold CSE.transf_function at hf
  dsimp only at hf
  split at hf
  · cases hf
  · rename_i approxs _
    cases hf
    intro pc i' hi'
    have hmap := @PTree.gmap instruction instruction
      (fun pc instr => CSE.transf_instr (prog_defmap p) (PMap.get pc approxs) instr)
      (show positive from pc) f.fn_code
    change PTree.get pc (PTree.map _ f.fn_code) = _ at hi'
    rw [hmap] at hi'
    cases hget : PTree.get pc f.fn_code with
    | none => rw [hget] at hi'; cases hi'
    | some i =>
        rw [hget] at hi'
        simp only [Option.map, Option.some.injEq] at hi'
        subst hi'
        exact cse_transf_instr_ok _ _ i (hok pc i hget)

theorem constprop_transf_instr_ok
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : _) (rm : _) (pc : node) (i : instruction)
    (h : instrOK i = true) :
    instrOK (Constprop.transf_instr cfg f an rm pc i) = true := by
  unfold Constprop.transf_instr
  split
  · exact h
  · rename_i ae am _
    cases i with
    | Iop op args res s =>
        dsimp only
        split
        · exact const_for_result_ok _ _ _ _ ‹_›
        · have hsr := op_strength_reduction_ok cfg op args
            (CompCert4Lean.Backend.ValueAnalysis.aregs ae args) h
          revert hsr
          cases op_strength_reduction cfg op args (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          intro hsr
          exact hsr
    | Iload chunk addr args dst s =>
        dsimp only
        split
        · exact const_for_result_ok _ _ _ _ ‹_›
        · cases addr_strength_reduction addr args (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          exact h
    | Istore chunk addr args src s =>
        dsimp only
        cases addr_strength_reduction addr args (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
        exact h
    | Ibuiltin ef args res s =>
        dsimp only
        repeat' split
        all_goals first | rfl | exact const_for_result_ok _ _ _ _ ‹_›
    | Icond cond args s1 s2 =>
        dsimp only
        split
        · split <;> rfl
        · cases cond_strength_reduction cond args (CompCert4Lean.Backend.ValueAnalysis.aregs ae args)
          rfl
    | Ijumptable arg tbl =>
        dsimp only
        repeat' split
        all_goals rfl
    | Inop _ => rfl
    | Icall _ _ _ _ _ => rfl
    | Itailcall _ _ _ => rfl
    | Ireturn _ => rfl

theorem constprop_transf_program_ok
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p : program) (h : NoUnsupportedOpsProgram p) :
    NoUnsupportedOpsProgram (Constprop.transf_program cfg p) := by
  refine transform_program_ok _ (fun f hf => ?_) p h
  have : Constprop.transf_function cfg (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p)
      (Constprop.helpers_for p) f =
      RTL.transf_function (Constprop.transf_instr_checked cfg f
        (CompCert4Lean.Backend.ValueAnalysis.analyze cfg
          (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p) f)
        (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p) (Constprop.helpers_for p)
        (Constprop.type_env cfg f)) f := rfl
  rw [this]
  refine transf_function_ok _ f (fun pc i _ hi => ?_) hf
  unfold Constprop.transf_instr_checked
  dsimp only
  split
  · exact constprop_transf_instr_ok cfg f _ _ pc i hi
  · exact hi

/-! ## Deadcode -/

theorem deadcode_transf_program_ok
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (p p' : program) (ht : Deadcode.transf_program cfg p = .OK p')
    (h : NoUnsupportedOpsProgram p) : NoUnsupportedOpsProgram p' := by
  refine transform_partial_program_ok _ ?_ p p' ht h
  intro f f' hf hok
  unfold Deadcode.transf_function at hf
  dsimp only at hf
  split at hf
  · rename_i an _
    cases hf
    have : ∀ (f' : function), f' = RTL.transf_function (Deadcode.transf_instr cfg (prog_defmap p)
        (CompCert4Lean.Backend.ValueAnalysis.analyze cfg
          (CompCert4Lean.Backend.ValueAnalysis.romem_for cfg p) f) an) f →
        NoUnsupportedOps f' := by
      intro f' hf'
      subst hf'
      refine transf_function_ok _ f (fun pc i _ hi => ?_) hok
      unfold Deadcode.transf_instr
      repeat' (first | (dsimp only) | split)
      all_goals first | rfl | exact hi
    exact this _ rfl
  · cases hf

end CompCert4Lean.Backend.RTLSupportedOps
