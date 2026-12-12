import CompCert4Lean.Cfrontend.Cminorgen
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Selection premises established by Cminorgen

Csharpminor has no tail call, so no Cminor function produced by Cminorgen
contains `Stailcall`. This discharges the tail-call part of
`Selectiontyping.SelPrem` (§7 of the completeness plan).
-/

namespace CompCert4Lean.Cfrontend.CminorgenPremises

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Cminorgen

/-- `s` contains no `Stailcall`. -/
def NoTailcall : Backend.Cminor.stmt → Prop
  | .Stailcall _ _ _ => False
  | .Sseq s1 s2 => NoTailcall s1 ∧ NoTailcall s2
  | .Sifthenelse _ s1 s2 => NoTailcall s1 ∧ NoTailcall s2
  | .Sloop s => NoTailcall s
  | .Sblock s => NoTailcall s
  | .Slabel _ s => NoTailcall s
  | _ => True

mutual
  theorem transl_stmt_noTailcall (cenv : compilenv) :
      ∀ (xenv : exit_env) (s : Csharpminor.stmt) {s' : Backend.Cminor.stmt},
        transl_stmt cenv xenv s = .OK s' → NoTailcall s'
    | _, .Sskip, _, h => by simp only [transl_stmt] at h; cases h; trivial
    | _, .Sset _ _, _, h => by
        simp only [transl_stmt] at h; split at h <;> cases h; trivial
    | _, .Sstore _ _ _, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h <;> cases h; trivial
    | _, .Scall _ _ _ _, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h <;> cases h; trivial
    | _, .Sbuiltin _ _ _, _, h => by
        simp only [transl_stmt] at h; split at h <;> cases h; trivial
    | xenv, .Sseq s1 s2, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2
            cases h
            exact ⟨transl_stmt_noTailcall cenv xenv s1 h1, transl_stmt_noTailcall cenv xenv s2 h2⟩
    | xenv, .Sifthenelse _ s1 s2, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2
              cases h
              exact ⟨transl_stmt_noTailcall cenv xenv s1 h1,
                transl_stmt_noTailcall cenv xenv s2 h2⟩
    | xenv, .Sloop s, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t h1; cases h; have := transl_stmt_noTailcall cenv xenv s h1; exact this
    | xenv, .Sblock s, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t h1; cases h; have := transl_stmt_noTailcall cenv (true :: xenv) s h1; exact this
    | _, .Sexit _, _, h => by simp only [transl_stmt] at h; cases h; trivial
    | xenv, .Sswitch _ _ cases, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · exact transl_lblstmt_noTailcall cenv _ cases _ (by simp [NoTailcall]) h
    | _, .Sreturn none, _, h => by simp only [transl_stmt] at h; cases h; trivial
    | _, .Sreturn (some _), _, h => by
        simp only [transl_stmt] at h; split at h <;> cases h; trivial
    | xenv, .Slabel _ s, _, h => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t h1; cases h; have := transl_stmt_noTailcall cenv xenv s h1; exact this
    | _, .Sgoto _, _, h => by simp only [transl_stmt] at h; cases h; trivial

  theorem transl_lblstmt_noTailcall (cenv : compilenv) :
      ∀ (xenv : exit_env) (ls : Csharpminor.lbl_stmt) (body : Backend.Cminor.stmt)
        {s' : Backend.Cminor.stmt}, NoTailcall body →
        transl_lblstmt cenv xenv ls body = .OK s' → NoTailcall s'
    | _, .LSnil, _, _, hb, h => by
        simp only [transl_lblstmt] at h; cases h; exact ⟨hb, trivial⟩
    | xenv, .LScons _ s rest, body, _, hb, h => by
        simp only [transl_lblstmt] at h
        split at h
        · cases h
        · rename_i t h1
          have ht : NoTailcall t := transl_stmt_noTailcall cenv xenv s h1
          exact transl_lblstmt_noTailcall cenv xenv.tail rest (.Sseq (.Sblock body) t)
            ⟨hb, ht⟩ h
end

theorem transl_function_noTailcall {f : Csharpminor.function} {f' : Backend.Cminor.function}
    (h : transl_function f = .OK f') : NoTailcall f'.fn_body := by
  unfold transl_function at h
  dsimp only at h
  split at h
  · unfold transl_funbody at h
    split at h
    · cases h
    · rename_i body hb
      cases h
      exact transl_stmt_noTailcall _ _ _ hb
  · cases h

/-- Every function of a Cminorgen output is free of tail calls. -/
theorem transl_program_noTailcall {p : Csharpminor.program} {p' : Backend.Cminor.program}
    (h : transl_program p = .OK p') :
    ∀ i f, (i, Gfun (Internal f)) ∈ p'.prog_defs → NoTailcall f.fn_body := by
  unfold transl_program transform_partial_program transform_partial_program2 at h
  cases hd : transf_globdefs (fun _ f => transl_fundef f)
      (fun _ v => (OK v : res Unit)) p.prog_defs with
  | Error _ => simp [hd] at h
  | OK defs =>
      simp [hd] at h
      cases h
      intro i f hm
      obtain ⟨fd, _, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
      cases fd with
      | External ef =>
          simp only [transl_fundef, transf_partial_fundef] at hfd
          cases hfd
      | Internal g =>
          simp only [transl_fundef, transf_partial_fundef] at hfd
          split at hfd
          · cases hfd
          · rename_i g' hg
            cases hfd
            exact transl_function_noTailcall hg

end CompCert4Lean.Cfrontend.CminorgenPremises
