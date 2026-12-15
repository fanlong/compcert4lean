import CompCert4Lean.Cfrontend.Cminorgen
import CompCert4Lean.Cfrontend.Cop
import CompCert4Lean.Backend.SelectionSupportedOps

/-!
# Cminorgen emits no `Many32`/`Many64` chunk of its own

Cminorgen copies the memory chunks of Csharpminor loads and stores and adds
none, so a Csharpminor program without `Many32`/`Many64` chunks becomes a
Cminor program satisfying `SelectionSupportedOps.CminorProgramOK`.
-/

namespace CompCert4Lean.Cfrontend.CminorgenSupportedOps

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Cminorgen
open CompCert4Lean.Backend.RTLSupportedOps (chunkOK)
open CompCert4Lean.Backend.SelectionSupportedOps (cminorExprOK cminorStmtOK CminorProgramOK)

abbrev CSExpr := CompCert4Lean.Cfrontend.Csharpminor.expr
abbrev CSStmt := CompCert4Lean.Cfrontend.Csharpminor.stmt
abbrev CSLbl := CompCert4Lean.Cfrontend.Csharpminor.lbl_stmt

/-- A Csharpminor expression with no `Many32`/`Many64` load. -/
def csExprOK : CSExpr → Bool
  | .Eload chunk a => chunkOK chunk && csExprOK a
  | .Eunop _ a => csExprOK a
  | .Ebinop _ a b => csExprOK a && csExprOK b
  | _ => true

mutual
/-- A Csharpminor statement with no `Many32`/`Many64` load or store. -/
def csStmtOK : CSStmt → Bool
  | .Sset _ a => csExprOK a
  | .Sstore chunk a v => chunkOK chunk && csExprOK a && csExprOK v
  | .Scall _ _ fn args => csExprOK fn && args.all csExprOK
  | .Sbuiltin _ _ args => args.all csExprOK
  | .Sseq a b => csStmtOK a && csStmtOK b
  | .Sifthenelse c a b => csExprOK c && csStmtOK a && csStmtOK b
  | .Sloop a | .Sblock a | .Slabel _ a => csStmtOK a
  | .Sswitch _ e cases => csExprOK e && csLblOK cases
  | .Sreturn (some e) => csExprOK e
  | _ => true

def csLblOK : CSLbl → Bool
  | .LSnil => true
  | .LScons _ s rest => csStmtOK s && csLblOK rest
end

def CsharpminorProgramOK (p : CompCert4Lean.Cfrontend.Csharpminor.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs → csStmtOK f.fn_body = true

theorem transl_expr_ok (cenv) : ∀ (e : CSExpr) te, transl_expr cenv e = .OK te →
    csExprOK e = true → cminorExprOK te = true
  | .Evar _, te, h, _ => by simp only [transl_expr] at h; cases h; rfl
  | .Eaddrof _, te, h, _ => by
      simp only [transl_expr] at h; cases h
      unfold var_addr; split <;> rfl
  | .Econst _, te, h, _ => by simp only [transl_expr] at h; cases h; rfl
  | .Eunop _ a, te, h, ha => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i ta hta
        cases h
        exact transl_expr_ok cenv a ta hta ha
  | .Ebinop _ a b, te, h, hab => by
      simp only [csExprOK, Bool.and_eq_true] at hab
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i ta hta
        split at h
        · cases h
        · rename_i tb htb
          cases h
          simp only [cminorExprOK, Bool.and_eq_true]
          exact ⟨transl_expr_ok cenv a ta hta hab.1, transl_expr_ok cenv b tb htb hab.2⟩
  | .Eload _ a, te, h, ha => by
      simp only [csExprOK, Bool.and_eq_true] at ha
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i ta hta
        cases h
        simp only [cminorExprOK, Bool.and_eq_true]
        exact ⟨ha.1, transl_expr_ok cenv a ta hta ha.2⟩

theorem transl_exprlist_ok (cenv) : ∀ (l : List CSExpr) tl, transl_exprlist cenv l = .OK tl →
    l.all csExprOK = true → tl.all cminorExprOK = true
  | [], tl, h, _ => by simp only [transl_exprlist] at h; cases h; rfl
  | a :: rest, tl, h, hl => by
      simp only [List.all_cons, Bool.and_eq_true] at hl
      simp only [transl_exprlist] at h
      split at h
      · cases h
      · rename_i ta hta
        split at h
        · cases h
        · rename_i trest htrest
          cases h
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨transl_expr_ok cenv a ta hta hl.1, transl_exprlist_ok cenv rest trest htrest hl.2⟩

/-- Peel one `match` on a translation result. -/
macro "peel" h:ident : tactic => `(tactic| (split at $h:ident; · cases $h:ident))

mutual
theorem transl_stmt_ok (cenv) : ∀ (xenv) (s : CSStmt) ts, transl_stmt cenv xenv s = .OK ts →
    csStmtOK s = true → cminorStmtOK ts = true
  | xenv, s, ts, h, hs => by
      cases s with
      | Sskip => simp only [transl_stmt] at h; cases h; rfl
      | Sexit _ => simp only [transl_stmt] at h; cases h; rfl
      | Sgoto _ => simp only [transl_stmt] at h; cases h; rfl
      | Sset id a =>
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_expr_ok cenv a ta hta hs
      | Sstore chunk a v =>
          simp only [csStmtOK, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta
          peel h
          rename_i tv htv; cases h
          simp only [cminorStmtOK, Bool.and_eq_true]
          exact ⟨⟨hs.1.1, transl_expr_ok cenv a ta hta hs.1.2⟩, transl_expr_ok cenv v tv htv hs.2⟩
      | Scall _ _ fn args =>
          simp only [csStmtOK, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i tf htf
          peel h
          rename_i targs htargs; cases h
          simp only [cminorStmtOK, Bool.and_eq_true]
          exact ⟨transl_expr_ok cenv fn tf htf hs.1, transl_exprlist_ok cenv args targs htargs hs.2⟩
      | Sbuiltin _ _ args =>
          simp only [csStmtOK] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i targs htargs; cases h
          exact transl_exprlist_ok cenv args targs htargs hs
      | Sseq a b =>
          simp only [csStmtOK, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta
          peel h
          rename_i tb htb; cases h
          simp only [cminorStmtOK, Bool.and_eq_true]
          exact ⟨transl_stmt_ok cenv xenv a ta hta hs.1, transl_stmt_ok cenv xenv b tb htb hs.2⟩
      | Sifthenelse c a b =>
          simp only [csStmtOK, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i tc htc
          peel h
          rename_i ta hta
          peel h
          rename_i tb htb; cases h
          simp only [cminorStmtOK, Bool.and_eq_true]
          exact ⟨⟨transl_expr_ok cenv c tc htc hs.1.1, transl_stmt_ok cenv xenv a ta hta hs.1.2⟩,
            transl_stmt_ok cenv xenv b tb htb hs.2⟩
      | Sloop a =>
          simp only [csStmtOK] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ok cenv xenv a ta hta hs
      | Sblock a =>
          simp only [csStmtOK] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ok cenv _ a ta hta hs
      | Slabel _ a =>
          simp only [csStmtOK] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ok cenv xenv a ta hta hs
      | Sreturn r =>
          cases r with
          | none => simp only [transl_stmt] at h; cases h; rfl
          | some e =>
              simp only [csStmtOK] at hs
              simp only [transl_stmt] at h
              peel h
              rename_i te hte; cases h
              exact transl_expr_ok cenv e te hte hs
      | Sswitch isLong e cases =>
          simp only [csStmtOK, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i te hte
          exact transl_lblstmt_ok cenv _ cases _ ts h hs.2
            (transl_expr_ok cenv e te hte hs.1)

theorem transl_lblstmt_ok (cenv) : ∀ (xenv) (ls : CSLbl) body ts,
    transl_lblstmt cenv xenv ls body = .OK ts → csLblOK ls = true →
    cminorStmtOK body = true → cminorStmtOK ts = true
  | xenv, ls, body, ts, h, hls, hb => by
      cases ls with
      | LSnil =>
          simp only [transl_lblstmt] at h; cases h
          simp [cminorStmtOK, hb]
      | LScons _ s rest =>
          simp only [csLblOK, Bool.and_eq_true] at hls
          simp only [transl_lblstmt] at h
          peel h
          rename_i t ht
          refine transl_lblstmt_ok cenv _ rest _ ts h hls.2 ?_
          simp only [cminorStmtOK, Bool.and_eq_true]
          exact ⟨hb, transl_stmt_ok cenv xenv s t ht hls.1⟩
end

theorem transl_function_ok (f : CompCert4Lean.Cfrontend.Csharpminor.function) tf
    (h : transl_function f = .OK tf) (hf : csStmtOK f.fn_body = true) :
    cminorStmtOK tf.fn_body = true := by
  unfold transl_function at h
  dsimp only at h
  split at h
  · unfold transl_funbody at h
    split at h
    · cases h
    · rename_i body hbody
      cases h
      exact transl_stmt_ok _ [] _ body hbody hf
  · cases h

/-- Cminorgen keeps a program free of `Many32`/`Many64` chunks. -/
theorem transl_program_ok (p : CompCert4Lean.Cfrontend.Csharpminor.program) tp
    (h : transl_program p = .OK tp) (hp : CsharpminorProgramOK p) : CminorProgramOK tp := by
  intro i f hm
  obtain ⟨g, hin, hg⟩ :=
    CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ p tp h i f hm
  exact transl_function_ok g f hg (hp i g hin)

/-! ## The chunks Cshmgen chooses

Cshmgen's loads and stores use `access_mode` chunks and `chunk_for_carrier`
(bitfields); neither is ever `Many32`/`Many64`. -/

theorem access_mode_chunkOK (ty : CompCert4Lean.Cfrontend.Ctypes.type) (chunk : memory_chunk)
    (h : CompCert4Lean.Cfrontend.Ctypes.access_mode ty = .By_value chunk) : chunkOK chunk = true := by
  unfold CompCert4Lean.Cfrontend.Ctypes.access_mode at h
  split at h <;> cases h <;> first | rfl | (unfold Mptr; split <;> rfl)

theorem chunk_for_carrier_chunkOK (sz) :
    chunkOK (CompCert4Lean.Cfrontend.Cop.chunk_for_carrier sz) = true := by
  cases sz <;> rfl

end CompCert4Lean.Cfrontend.CminorgenSupportedOps
