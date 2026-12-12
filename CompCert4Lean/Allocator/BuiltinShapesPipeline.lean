import CompCert4Lean.Allocator.BuiltinShapesSelection
import CompCert4Lean.Allocator.BuiltinShapesInlining
import CompCert4Lean.Driver.CompilerTyping

/-!
# Builtin shapes along the RTL pipeline

`rtlPrefix_ready` carries `ShapesReadyProgram` through
`CompilerTyping.rtlPrefix`, the passes before register allocation, given
(P2') that the frontend marks variadic functions `noinline`.
`sel_rtl_ready` adds Selection and RTL generation in front.
-/

namespace CompCert4Lean.Allocator.BuiltinShapesPipeline

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Backend
open CompCert4Lean.Driver.Compiler
open CompCert4Lean.Allocator.BuiltinShapesPasses
open CompCert4Lean.Allocator.BuiltinShapesInlining

private abbrev Res := CompCert4Lean.Common.Errors.res
private abbrev BinaryNormalizeCertificate :=
  CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
private abbrev zOfNat := ZArith.BinInt.Z.of_nat

/-! ## Driver combinators -/

theorem total_P {P Q : RTL.program → Prop} {g : RTL.program → RTL.program}
    (hg : ∀ p, P p → Q (g p)) :
    ∀ (x : Res RTL.program), (∀ p, x = .OK p → P p) →
      ∀ q, apply_total _ _ x g = .OK q → Q q
  | .Error _, _, _, h => by cases h
  | .OK p, hx, q, h => by
      simp only [apply_total] at h
      cases h
      exact hg p (hx p rfl)

theorem partial_P {P Q : RTL.program → Prop} {g : RTL.program → Res RTL.program}
    (hg : ∀ p p', g p = .OK p' → P p → Q p') :
    ∀ (x : Res RTL.program), (∀ p, x = .OK p → P p) →
      ∀ q, apply_partial _ _ x g = .OK q → Q q
  | .Error _, _, _, h => by cases h
  | .OK p, hx, q, h => by
      simp only [apply_partial] at h
      exact hg p q h (hx p rfl)

theorem total_if_P {P : RTL.program → Prop} (flag : Unit → Bool)
    {g : RTL.program → RTL.program} (hg : ∀ p, P p → P (g p)) :
    ∀ p, P p → P (total_if flag g p) := by
  intro p hp
  unfold total_if
  split
  · exact hg p hp
  · exact hp

theorem partial_if_P {P : RTL.program → Prop} (flag : Unit → Bool)
    {g : RTL.program → Res RTL.program} (hg : ∀ p p', g p = .OK p' → P p → P p') :
    ∀ p p', partial_if flag g p = .OK p' → P p → P p' := by
  intro p p' h hp
  unfold partial_if at h
  split at h
  · exact hg p p' h hp
  · cases h
    exact hp

theorem print_P {P : RTL.program → Prop} (printer : RTL.program → Unit) :
    ∀ p, P p → P (print printer p) := fun _ h => h

/-! ## Tailcall keeps the no-variadic-inlining premise -/

theorem tailcall_variadicNoinline (cfg) (inlineCfg : Inlining.InliningConfig) (p : RTL.program)
    (h : VariadicNoinline inlineCfg p) :
    VariadicNoinline inlineCfg (Tailcall.transf_program cfg p) := by
  intro id f' hm hv
  obtain ⟨f, hin, rfl⟩ := transform_program_internal _ p id f' hm
  have hs : (Tailcall.transf_function cfg f).fn_sig = f.fn_sig := by
    unfold Tailcall.transf_function; split <;> rfl
  rw [hs] at hv
  exact h id f hin hv

section

variable [binary64_certificate : BinaryNormalizeCertificate (zOfNat 53) (zOfNat 1024)]
variable [binary32_certificate : BinaryNormalizeCertificate (zOfNat 24) (zOfNat 128)]

/-- **Builtin shapes reach register allocation.** -/
theorem rtlPrefix_ready (cfg) (inlineCfg : Inlining.InliningConfig) (f q : RTL.program)
    (hf : ShapesReadyProgram f) (hv : VariadicNoinline inlineCfg f)
    (h : CompCert4Lean.Driver.CompilerTyping.rtlPrefix cfg inlineCfg f = .OK q) :
    ShapesReadyProgram q := by
  unfold CompCert4Lean.Driver.CompilerTyping.rtlPrefix at h
  refine total_P (print_P _) _ ?_ q h
  refine partial_P (fun p p' h hp => unusedglob_program_ready p p' hp h) _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => deadcode_program_ready cfg p p' h hp)) _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (partial_if_P _ (fun p p' h hp => cse_program_ready cfg p p' h hp)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ renumber_program_ready) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (total_if_P _ (constprop_program_ready cfg)) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P renumber_program_ready _ ?_
  refine total_P (print_P _) _ ?_
  refine partial_P (P := fun p => ShapesReadyProgram p ∧ VariadicNoinline inlineCfg p)
    (fun p p' h hp => inlining_program_ready inlineCfg p p' hp.1
      (noVariadicInlined_of inlineCfg p hp.2) h) _ ?_
  refine total_P (print_P _) _ ?_
  refine total_P (P := fun p => ShapesReadyProgram p ∧ VariadicNoinline inlineCfg p)
    (total_if_P _ (fun p hp => ⟨tailcall_program_ready cfg p hp.1,
      tailcall_variadicNoinline cfg inlineCfg p hp.2⟩)) _ ?_
  refine total_P (print_P _) _ ?_
  intro p hp
  cases hp
  exact ⟨hf, hv⟩

end

end CompCert4Lean.Allocator.BuiltinShapesPipeline
