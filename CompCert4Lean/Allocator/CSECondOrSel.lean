import CompCert4Lean.Allocator.AsmgenSupport
import CompCert4Lean.Backend.RTLSupportedOpsPasses

/-!
# CSE keeps `NoCondOrSel`

Asmgen has no code for an `Osel` whose condition tests a disjunction
(`Cond_or`). The conditions with a `Cond_or` test are exactly those
`SelectOp.select_swap` flags, so after upstream CompCert a3606608 every
`Osel` that `CombineOp.combine_op` builds avoids them: when the combined
condition would be one, `combine_op` negates it and swaps the arms. CSE either
keeps an instruction's operation, replaces it with a move, or applies
`combine_op` (via `reduce`), so it introduces no `Osel` under `Cond_or`.
-/

namespace CompCert4Lean.Allocator.AsmgenReady

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.Backend.RTL
open CompCert4Lean.X86.Op

private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

theorem condIsOr_eq_select_swap (c : condition) :
    condIsOr c = CompCert4Lean.X86.SelectOp.select_swap c := by
  cases c <;> (try rename_i cmp) <;> (try cases cmp) <;> rfl

theorem condIsOr_negate_of_select_swap (c : condition)
    (h : CompCert4Lean.X86.SelectOp.select_swap c = true) :
    condIsOr (negate_condition c) = false := by
  cases c <;> (try rename_i cmp) <;> (try cases cmp) <;>
    first | rfl | (simp [CompCert4Lean.X86.SelectOp.select_swap] at h)

/-- An operation that is not an `Osel` under a `Cond_or` test. -/
def SelNotOr (op : operation) : Prop :=
  ∀ c ty, op = .Osel c ty → condIsOr c = false

/-- `combine_op` never produces an `Osel` under a `Cond_or` test. -/
theorem combine_op_selNotOr (get : _) (op op' : operation) (args args' : List _)
    (h : CompCert4Lean.X86.CombineOp.combine_op get op args = some (op', args')) :
    SelNotOr op' := by
  unfold CompCert4Lean.X86.CombineOp.combine_op at h
  repeat' split at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
       intro c ty hop
       cases hop
       first
        | done
        | (exact condIsOr_negate_of_select_swap _ (by assumption))
        | (rw [condIsOr_eq_select_swap]; exact Bool.eq_false_iff.mpr (by assumption)))
    | cases h

theorem cse_transf_instr_selNotOr (dm : _) (n : CompCert4Lean.Backend.CSEdomain.numbering)
    (op : operation) (args : List _) (res : _) (s : _) (c : condition) (ty : typ)
    (args' : List _) (res' : _) (s' : _)
    (hin : SelNotOr op)
    (h : CSE.transf_instr dm n (.Iop op args res s) = .Iop (.Osel c ty) args' res' s') :
    condIsOr c = false := by
  simp only [CSE.transf_instr] at h
  split at h
  · cases h
    exact hin c ty rfl
  · split at h
    · cases h
    · simp only [instruction.Iop.injEq] at h
      exact CompCert4Lean.Backend.RTLSupportedOps.reduce_ok SelNotOr _
        (fun get a args a' args' h1 _ => combine_op_selNotOr get a a' args args' h1)
        _ _ _ _ hin c ty h.1

/-- No instruction CSE rewrites to an `Osel` under a `Cond_or` test unless it
already was one. -/
theorem cse_transf_instr_condIsOr (dm : _) (n : CompCert4Lean.Backend.CSEdomain.numbering)
    (i : instruction) (hin : ∀ c ty args dst s, i = .Iop (.Osel c ty) args dst s → condIsOr c = false)
    (c : condition) (ty : typ) (args' : List _) (res' : _) (s' : _)
    (h : CSE.transf_instr dm n i = .Iop (.Osel c ty) args' res' s') :
    condIsOr c = false := by
  cases i with
  | Iop op args res s =>
      exact cse_transf_instr_selNotOr dm n op args res s c ty args' res' s'
        (fun c ty hop => by subst hop; exact hin c ty args res s rfl) h
  | Iload chunk addr args dst s =>
      simp only [CSE.transf_instr] at h
      split at h <;> cases h
  | Istore chunk addr args src s =>
      simp only [CSE.transf_instr] at h
      cases h
  | Icall sg ros args res s =>
      simp only [CSE.transf_instr] at h
      repeat' (first | (dsimp only at h) | split at h)
      all_goals cases h
  | Ibuiltin ef args res s =>
      unfold CSE.transf_instr at h
      repeat' (first | (dsimp only at h) | split at h)
      all_goals first | cases h | contradiction | simp_all
  | Icond cond args s1 s2 =>
      simp only [CSE.transf_instr] at h
      repeat' (first | (dsimp only at h) | split at h)
      all_goals cases h
  | _ =>
      simp only [CSE.transf_instr] at h
      cases h

/-- CSE keeps `NoCondOrSel`. -/
theorem cse_transf_function_noCondOrSel
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig) (dm : _) (rm : _) (f f' : function)
    (hf : CSE.transf_function cfg dm rm f = .OK f') (h : NoCondOrSel f) :
    NoCondOrSel f' := by
  unfold CSE.transf_function at hf
  dsimp only at hf
  split at hf
  · cases hf
  · rename_i approxs _
    cases hf
    intro pc c ty args dst s hi'
    have hmap := @PTree.gmap instruction instruction
      (fun pc instr => CSE.transf_instr dm (PMap.get pc approxs) instr)
      (show positive from pc) f.fn_code
    change PTree.get pc (PTree.map _ f.fn_code) = _ at hi'
    rw [hmap] at hi'
    cases hget : PTree.get pc f.fn_code with
    | none => rw [hget] at hi'; cases hi'
    | some i =>
        rw [hget] at hi'
        simp only [Option.map, Option.some.injEq] at hi'
        exact cse_transf_instr_condIsOr dm _ i
          (fun c ty args dst s hi => h pc c ty args dst s (hget.trans (congrArg some hi)))
          c ty args dst s hi'

end CompCert4Lean.Allocator.AsmgenReady
