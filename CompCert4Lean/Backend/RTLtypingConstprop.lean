import CompCert4Lean.Backend.RTLtypingPreserve
import CompCert4Lean.Backend.Constprop

/-!
# Constprop and RTL typing: what the pass may change at calls

Constprop does not preserve `wt_function` unconditionally:
`tests/typing/ConstpropLea32.lean` folds a 32-bit `Olea (Aglobal ..)`, whose
result type is `Tint`, to a `Tlong` pointer constant. Selection does not emit
that shape on x86-64, so a preservation theorem needs it as a premise, plus a
typing invariant on the value analysis (each register's abstract value fits its
type) that is not proved here.

What this file proves is the call-site fact the `EF_runtime` agreement check
needs. Constprop keeps every call's signature, arguments, result and successor.
The only change it makes is to turn an indirect call `inl r` into a direct call
`inr id`, and only when the value analysis says `r` holds the address of `id`
at offset zero.
-/

namespace CompCert4Lean.Backend.RTLtyping

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.RTL
open CompCert4Lean.Backend.ValueDomain
open CompCert4Lean.Backend.ValueAnalysis

private abbrev Cfg := CompCert4Lean.Config.CompilerConfig
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-- `transf_ros` only turns `inl r` into `inr id` when `r` is known to hold the
address of `id` at offset zero. -/
theorem constprop_transf_ros_inr (ae : aenv) (ros : Sum reg ident) (id : ident)
    (h : Constprop.transf_ros ae ros = .inr id) :
    ros = .inr id ∨
      ∃ r ofs, ros = .inl r ∧ areg ae r = Ptr (Gl id ofs) ∧
        CompCert4Lean.Lib.Integers.Ptrofs.eq ofs CompCert4Lean.Lib.Integers.Ptrofs.zero = true := by
  cases ros with
  | inr j => exact .inl h
  | inl r =>
      refine .inr ?_
      unfold Constprop.transf_ros at h
      dsimp only at h
      split at h
      · rename_i symb ofs hareg
        split at h
        · rename_i hofs
          simp only [Sum.inr.injEq] at h
          subst h
          exact ⟨r, ofs, rfl, hareg, hofs⟩
        · simp at h
      · simp at h

/-- `transf_ros` leaves a call target alone unless it makes it direct. -/
theorem constprop_transf_ros_inl (ae : aenv) (ros : Sum reg ident) (r : reg)
    (h : Constprop.transf_ros ae ros = .inl r) : ros = .inl r := by
  cases ros with
  | inr j => exact h
  | inl r0 =>
      unfold Constprop.transf_ros at h
      dsimp only at h
      split at h
      · split at h
        · simp at h
        · exact h
      · exact h

/-- Constprop rewrites a call only by `transf_ros`; no other instruction
becomes a call. -/
theorem constprop_transf_instr_call
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (sig : signature) (ros' : Sum reg ident) (args : List reg)
    (res : reg) (s : node)
    (h : Constprop.transf_instr cfg f an rm pc i = Icall sig ros' args res s) :
    ∃ ros, i = Icall sig ros args res s ∧
      (ros = ros' ∨ ∃ ae am, PMap.get pc an = .State ae am ∧
        Constprop.transf_ros ae ros = ros') := by
  unfold Constprop.transf_instr at h
  split at h
  · exact ⟨ros', h, .inl rfl⟩
  · rename_i ae am han
    cases i with
    | Icall sig0 ros0 args0 res0 s0 =>
        injection h with h1 h2 h3 h4 h5
        subst h1 h3 h4 h5
        exact ⟨ros0, rfl, .inr ⟨ae, am, han, h2⟩⟩
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

theorem constprop_transf_instr_tailcall
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (f : function) (an : PMap.t VA.t) (rm : romem) (pc : node)
    (i : instruction) (sig : signature) (ros' : Sum reg ident) (args : List reg)
    (h : Constprop.transf_instr cfg f an rm pc i = Itailcall sig ros' args) :
    ∃ ros, i = Itailcall sig ros args ∧
      (ros = ros' ∨ ∃ ae am, PMap.get pc an = .State ae am ∧
        Constprop.transf_ros ae ros = ros') := by
  unfold Constprop.transf_instr at h
  split at h
  · exact ⟨ros', h, .inl rfl⟩
  · rename_i ae am han
    cases i with
    | Itailcall sig0 ros0 args0 =>
        injection h with h1 h2 h3
        subst h1 h3
        exact ⟨ros0, rfl, .inr ⟨ae, am, han, h2⟩⟩
    | _ =>
        simp only [] at h
        repeat' split at h
        all_goals simp at h

/-- Every call in Constprop's output sits at a node holding a call with the
same signature, arguments, result and successor; its target is the original
one or `transf_ros` of it under the analysis result at that node. -/
theorem constprop_call_origin
    [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]
    (cfg : Cfg) (rm : romem) (f : function) (pc : node) (sig : signature)
    (ros' : Sum reg ident) (args : List reg) (res : reg) (s : node)
    (h : PTree.get pc (Constprop.transf_function cfg rm f).fn_code =
      some (Icall sig ros' args res s)) :
    ∃ ros, PTree.get pc f.fn_code = some (Icall sig ros args res s) ∧
      (ros = ros' ∨ ∃ ae am, PMap.get pc (ValueAnalysis.analyze cfg rm f) = .State ae am ∧
        Constprop.transf_ros ae ros = ros') := by
  have hmap := @PTree.gmap instruction instruction
    (Constprop.transf_instr cfg f (ValueAnalysis.analyze cfg rm f) rm)
    (show positive from pc) f.fn_code
  change PTree.get pc (PTree.map _ f.fn_code) = _ at h
  rw [hmap] at h
  cases hget : PTree.get pc f.fn_code with
  | none => rw [hget] at h; cases h
  | some i =>
      rw [hget] at h
      simp only [Option.map, Option.some.injEq] at h
      obtain ⟨ros, hi, hros⟩ := constprop_transf_instr_call cfg f _ rm pc i sig ros' args res s h
      exact ⟨ros, by rw [hi], hros⟩

end CompCert4Lean.Backend.RTLtyping
