import CompCert4Lean.Backend.RTLgenSigsNA

/-!
# Selection keeps signatures free of `Xany32`

Selection keeps the signature of every call and tail call, keeps the external
function of every builtin it does not lower to an assignment or a no-op, and
turns a call of a builtin into the builtin only when the call's signature is
the builtin's (`sel_stmt`'s guard). If-conversion produces assignments. So a
Cminor function whose calls, tail calls and builtins have no `Xany32` in their
signatures (`cminorNA`) becomes a CminorSel function passing
`RTLgenSigsNA.stmtNA`, with the same signature.
-/

namespace CompCert4Lean.Backend.SelectionSigsNA

open CompCert4Lean.Common.AST
open CompCert4Lean.Backend
open CompCert4Lean.Backend.Selection
open CompCert4Lean.Backend.RTLSupportedOps (sigNA xtypeNA)
open CompCert4Lean.Backend.RTLtypingNoAny32 (builtinNA)
open CompCert4Lean.Backend.RTLgenSigsNA (stmtNA CminorSelNA)

/-- The calls, tail calls and builtins of a Cminor statement have signatures without
`Xany32` (builtins: their arguments). -/
def cminorNA : Cminor.stmt → Bool
  | .Scall _ sg _ _ | .Stailcall sg _ _ => sigNA sg
  | .Sbuiltin _ ef _ => builtinNA ef
  | .Sseq a b | .Sifthenelse _ a b => cminorNA a && cminorNA b
  | .Sloop a | .Sblock a | .Slabel _ a => cminorNA a
  | _ => true

/-- Every internal function of a Cminor program has its signature and statements free of
`Xany32`. -/
def CminorNA (p : Cminor.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → sigNA f.fn_sig = true ∧ cminorNA f.fn_body = true

theorem builtinNA_of_sig {ef : external_function} {sg : signature} (he : ef_sig ef = sg)
    (h : sigNA sg = true) : builtinNA ef = true := by
  simp only [sigNA, Bool.and_eq_true] at h
  unfold builtinNA
  split
  · rfl
  · rfl
  · rw [he]; exact h.1

section Sel

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [hf : CompCert4Lean.Backend.SplitLong.helper_functions]

theorem sel_builtin_na (cfg : CompCert4Lean.Config.CompilerConfig) (optid) (ef)
    (args : List Cminor.expr) (h : builtinNA ef = true) :
    stmtNA (sel_builtin cfg optid ef args) = true := by
  unfold sel_builtin
  repeat' split
  all_goals first | rfl | exact h

theorem if_conversion_na (cfg : CompCert4Lean.Config.CompilerConfig) (oracle) (ki) (env)
    (cond : Cminor.expr) (ifso ifnot : Cminor.stmt) (kont) (s)
    (h : if_conversion cfg oracle ki env cond ifso ifnot kont = some s) :
    stmtNA s = true := by
  unfold if_conversion at h
  repeat' split at h
  all_goals first
    | cases h
    | (unfold if_conversion_base at h
       dsimp only at h
       split at h
       · cases h; rfl
       · cases h)

theorem sel_stmt_na (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef) (ki) (env) :
    ∀ (s : Cminor.stmt) (k s' : CminorSel.stmt), cminorNA s = true →
      sel_stmt cfg oracle dm ki env s k = .OK s' → stmtNA s' = true
  | .Sskip, _, _, _, h | .Sassign .., _, _, _, h | .Sexit _, _, _, _, h | .Sgoto _, _, _, _, h
  | .Sreturn none, _, _, _, h | .Sreturn (some _), _, _, _, h => by
      simp [sel_stmt] at h; subst h; rfl
  | .Sstore chunk a v, _, _, _, h => by
      unfold sel_stmt at h
      split at h
      cases h; rfl
  | .Sswitch b e cases dfl, _, _, _, h => by
      cases b <;> simp only [sel_stmt] at h <;> split at h <;> cases h <;> rfl
  | .Scall optid sg fn args, _, _, hs, h => by
      simp only [cminorNA] at hs
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      split
      · exact hs
      · exact hs
      · split
        · exact sel_builtin_na cfg _ _ _ (builtinNA_of_sig ‹_› hs)
        · split <;> exact hs
  | .Stailcall sg fn args, _, _, hs, h => by
      simp only [cminorNA] at hs
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      split <;> exact hs
  | .Sbuiltin optid ef args, _, _, hs, h => by
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      exact sel_builtin_na cfg _ _ _ hs
  | .Sseq s1 s2, k, s', hs, h => by
      simp only [cminorNA, Bool.and_eq_true] at hs
      simp only [sel_stmt] at h
      split at h
      · cases h
      · rename_i s2' h2
        split at h
        · cases h
        · rename_i s1' h1
          cases h
          simp only [stmtNA, Bool.and_eq_true]
          exact ⟨sel_stmt_na cfg oracle dm ki env s1 _ _ hs.1 h1,
            sel_stmt_na cfg oracle dm ki env s2 _ _ hs.2 h2⟩
  | .Sifthenelse c s1 s2, k, s', hs, h => by
      simp only [cminorNA, Bool.and_eq_true] at hs
      simp only [sel_stmt] at h
      split at h
      · rename_i s0 hif
        cases h
        exact if_conversion_na cfg oracle ki env c s1 s2 k _ hif
      · split at h
        · rename_i s1' s2' h1 h2
          cases h
          simp only [stmtNA, Bool.and_eq_true]
          exact ⟨sel_stmt_na cfg oracle dm ki env s1 _ _ hs.1 h1,
            sel_stmt_na cfg oracle dm ki env s2 _ _ hs.2 h2⟩
        · cases h
        · cases h
  | .Sloop body, k, s', hs, h | .Sblock body, k, s', hs, h | .Slabel _ body, k, s', hs, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb
        cases h
        simp only [stmtNA]
        exact sel_stmt_na cfg oracle dm ki env body _ _ (by simpa [cminorNA] using hs) hb
      · cases h

end Sel

section Prog

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

theorem sel_function_na (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm) (hf : CompCert4Lean.Backend.SplitLong.helper_functions) (f : Cminor.function)
    (f' : CminorSel.function) (hs : sigNA f.fn_sig = true ∧ cminorNA f.fn_body = true)
    (h : sel_function cfg oracle dm hf f = .OK f') :
    sigNA f'.fn_sig = true ∧ stmtNA f'.fn_body = true := by
  unfold sel_function at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i body' hb
      cases h
      exact ⟨hs.1, sel_stmt_na (hf := hf) cfg oracle dm _ _ _ _ _ hs.2 hb⟩

theorem sel_program_na (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (p : Cminor.program) (p' : CminorSel.program) (hp : CminorNA p)
    (h : sel_program cfg oracle p = .OK p') : CminorSelNA p' := by
  unfold sel_program at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf _
    intro i f' hm
    obtain ⟨f, hin, hf'⟩ :=
      SelectionSupportedOps.transform_partial_program_internal _ p p' h i f' hm
    exact sel_function_na cfg oracle _ hf f f' (hp i f hin) hf'

end Prog

end CompCert4Lean.Backend.SelectionSigsNA
