import CompCert4Lean.X86.Asmgen

/-!
# Unfolding facts for Asmgen's helpers

Rewrite rules for the monadic helpers of `X86/Asmgen.lean`, used by the
success proofs in `Allocator/AsmgenReady.lean`.
-/

namespace CompCert4Lean.X86.Asmgen

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.X86.Op
open CompCert4Lean.X86.Asm
open CompCert4Lean.Backend.Mach

theorem bindRes_eq {A B : Type} (x : res A) (f : A → res B) :
    bindRes x f = CompCert4Lean.Common.Errors.bind x f := rfl

theorem assertMregEq_self {A : Type} (x : CompCert4Lean.X86.Machregs.mreg) (k : res A) : assertMregEq x x k = k := by
  unfold assertMregEq
  cases h : CompCert4Lean.Backend.Mach.RegEq.eq x x with
  | left _ => rfl
  | right hne => exact absurd rfl hne

theorem pure_eq {A : Type} (a : A) : (pure a : res A) = .OK a := rfl

end CompCert4Lean.X86.Asmgen
