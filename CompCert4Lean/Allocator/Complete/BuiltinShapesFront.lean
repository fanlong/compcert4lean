import CompCert4Lean.Allocator.Complete.BuiltinShapesSelection
import CompCert4Lean.Cfrontend.Cminorgen

/-!
# The builtin frontend premise before Cminor

`BuiltinShapesSelection.CminorReadyProgram` asks every Cminor builtin, and every
call Selection turns into a builtin, to be `FrontReady`.  This file states the
same premise on Csharpminor and shows Cminorgen carries it to Cminor.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinShapesFront

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.Allocator.Complete.BuiltinShapesSelection (FrontReady cmReady CminorReadyProgram)

/-! ## Definition maps along `transf_globdefs` -/

private abbrev setDef {F V : Type} (m : PTree.t (globdef F V)) (idg : ident × globdef F V) :
    PTree.t (globdef F V) :=
  PTree.set idg.1 idg.2 m

theorem globdefs_defmap {A B V W : Type} (tf : ident → A → res B) (tv : ident → V → res W) :
    ∀ (l : List (ident × globdef A V)) (l' : List (ident × globdef B W))
      (m : PTree.t (globdef A V)) (m' : PTree.t (globdef B W)),
      transf_globdefs tf tv l = .OK l' →
      (∀ id g', PTree.get id m' = some (Gfun g') → ∃ g, PTree.get id m = some (Gfun g) ∧ tf id g = .OK g') →
      ∀ id g', PTree.get id (l'.foldl setDef m') = some (Gfun g') →
        ∃ g, PTree.get id (l.foldl setDef m) = some (Gfun g) ∧ tf id g = .OK g'
  | [], l', m, m', h, hm => by
      simp only [transf_globdefs] at h; cases h; exact hm
  | (i, .Gfun f) :: rest, l', m, m', h, hm => by
      simp only [transf_globdefs] at h
      split at h
      · cases h
      · rename_i tf' htf
        split at h
        · cases h
        · rename_i tail htail
          cases h
          refine globdefs_defmap tf tv rest tail _ _ htail ?_
          intro id g' hg
          by_cases hid : id = i
          · subst hid
            simp only [setDef] at hg ⊢
            erw [PTree.gss] at hg; erw [PTree.gss]
            cases hg
            exact ⟨f, rfl, htf⟩
          · simp only [setDef] at hg ⊢
            erw [PTree.gso _ _ hid] at hg; erw [PTree.gso _ _ hid]
            exact hm id g' hg
  | (i, .Gvar v) :: rest, l', m, m', h, hm => by
      simp only [transf_globdefs] at h
      split at h
      · cases h
      · rename_i tv' _
        split at h
        · cases h
        · rename_i tail htail
          cases h
          refine globdefs_defmap tf tv rest tail _ _ htail ?_
          intro id g' hg
          by_cases hid : id = i
          · subst hid
            simp only [setDef] at hg
            erw [PTree.gss] at hg
            cases hg
          · simp only [setDef] at hg ⊢
            erw [PTree.gso _ _ hid] at hg; erw [PTree.gso _ _ hid]
            exact hm id g' hg

/-- A function definition in the output's definition map comes from one in the input's. -/
theorem transform_partial_program2_defmap {A B V W : Type} (tf : ident → A → res B)
    (tv : ident → V → res W) (p : program A V) (p' : program B W)
    (h : transform_partial_program2 tf tv p = .OK p') :
    ∀ id g', PTree.get id (prog_defmap p') = some (Gfun g') →
      ∃ g, PTree.get id (prog_defmap p) = some (Gfun g) ∧ tf id g = .OK g' := by
  unfold transform_partial_program2 at h
  split at h
  · cases h
  · rename_i defs hdefs
    cases h
    refine globdefs_defmap tf tv p.prog_defs defs _ _ hdefs ?_
    intro id g' hg
    erw [PTree.gempty] at hg
    cases hg

/-! ## Csharpminor -/

abbrev CSExpr := CompCert4Lean.Cfrontend.Csharpminor.expr
abbrev CSStmt := CompCert4Lean.Cfrontend.Csharpminor.stmt
abbrev CSLbl := CompCert4Lean.Cfrontend.Csharpminor.lbl_stmt
abbrev CSDefmap := PTree.t (globdef CompCert4Lean.Cfrontend.Csharpminor.fundef Unit)

/-- A call to the address of an inlined external function is a builtin. -/
def callReady (v : Bool) (dm : PTree.t (globdef (fundef F) V)) (callee : Option ident)
    (n : Nat) (optid : Option ident) : Bool :=
  match callee with
  | some id =>
      match PTree.get id dm with
      | some (Gfun (External ef)) => !ef_inline ef || FrontReady v ef n optid
      | _ => true
  | none => true

def csCallee : CSExpr → Option ident
  | .Eaddrof id => some id
  | _ => none

mutual
/-- Every builtin of a Csharpminor statement is `FrontReady`. -/
def csReady (v : Bool) (dm : CSDefmap) : CSStmt → Bool
  | .Sbuiltin optid ef args => FrontReady v ef args.length optid
  | .Scall optid _ fn args => callReady v dm (csCallee fn) args.length optid
  | .Sseq a b | .Sifthenelse _ a b => csReady v dm a && csReady v dm b
  | .Sloop a | .Sblock a | .Slabel _ a => csReady v dm a
  | .Sswitch _ _ cases => csLblReady v dm cases
  | _ => true

def csLblReady (v : Bool) (dm : CSDefmap) : CSLbl → Bool
  | .LSnil => true
  | .LScons _ s rest => csReady v dm s && csLblReady v dm rest
end

def CsharpminorReadyProgram (p : CompCert4Lean.Cfrontend.Csharpminor.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs →
    csReady f.fn_sig.sig_cc.cc_vararg.isSome (prog_defmap p) f.fn_body = true

/-! ## Cminorgen -/

section Cminorgen

open CompCert4Lean.Cfrontend.Cminorgen

theorem transl_expr_addrsymbol (cenv) (e : CSExpr) (id ofs)
    (h : transl_expr cenv e = .OK (.Econst (.Oaddrsymbol id ofs))) : csCallee e = some id := by
  cases e with
  | Evar _ => simp [transl_expr] at h
  | Eaddrof i =>
      simp only [transl_expr, var_addr] at h
      split at h <;> cases h
      rfl
  | Econst c => cases c <;> simp [transl_expr, transl_constant] at h
  | Eunop _ _ => simp only [transl_expr] at h; split at h <;> cases h
  | Ebinop _ _ _ =>
      simp only [transl_expr] at h; split at h
      · cases h
      · split at h <;> cases h
  | Eload _ _ => simp only [transl_expr] at h; split at h <;> cases h

theorem transl_exprlist_length (cenv) : ∀ (l : List CSExpr) tl,
    transl_exprlist cenv l = .OK tl → tl.length = l.length
  | [], tl, h => by simp only [transl_exprlist] at h; cases h; rfl
  | a :: rest, tl, h => by
      simp only [transl_exprlist] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i trest htrest
          cases h
          simp [transl_exprlist_length cenv rest trest htrest]

variable (dm : CSDefmap) (dm' : PTree.t Selection.globdef)
  (hdm : ∀ id ef, PTree.get id dm' = some (Gfun (External ef)) →
    PTree.get id dm = some (Gfun (External ef)))

/-- Peel one `match` on a translation result. -/
local macro "peel" h:ident : tactic => `(tactic| (split at $h:ident; · cases $h:ident))

theorem addrof_ident_of (e : Cminor.expr) (id) (h : Selection.expr_is_addrof_ident e = some id) :
    ∃ ofs, e = .Econst (.Oaddrsymbol id ofs) := by
  unfold Selection.expr_is_addrof_ident at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

include hdm in
theorem call_ready (v : Bool) (cenv) (fn : CSExpr) (tf : Cminor.expr) (htf : transl_expr cenv fn = .OK tf)
    (n : Nat) (optid) (h : callReady v dm (csCallee fn) n optid = true) :
    (match Selection.classify_call dm' tf with
      | .Call_builtin ef => FrontReady v ef n optid
      | _ => true) = true := by
  unfold Selection.classify_call
  cases hx : Selection.expr_is_addrof_ident tf with
  | none => rfl
  | some id =>
      obtain ⟨ofs, rfl⟩ := addrof_ident_of tf id hx
      have hfn := transl_expr_addrsymbol cenv fn id ofs htf
      rw [hfn] at h
      simp only
      cases hget : PTree.get id dm' with
      | none => rfl
      | some g =>
          rcases g with (_ | ef) | _
          · rfl
          · unfold callReady at h
            dsimp only at h
            erw [hdm _ _ hget] at h
            by_cases hi : ef_inline ef = true
            · simp only [hi, Bool.not_true, Bool.false_or] at h
              simp only [hi, ↓reduceIte]
              exact h
            · simp only [hi, Bool.false_eq_true, ↓reduceIte]
          · rfl

include hdm in
mutual
theorem transl_stmt_ready (v : Bool) (cenv) : ∀ (xenv) (s : CSStmt) ts, transl_stmt cenv xenv s = .OK ts →
    csReady v dm s = true → cmReady v dm' ts = true
  | xenv, s, ts, h, hs => by
      cases s with
      | Sskip => simp only [transl_stmt] at h; cases h; rfl
      | Sexit _ => simp only [transl_stmt] at h; cases h; rfl
      | Sgoto _ => simp only [transl_stmt] at h; cases h; rfl
      | Sset _ _ => simp only [transl_stmt] at h; peel h; cases h; rfl
      | Sstore _ _ _ =>
          simp only [transl_stmt] at h; peel h; peel h; cases h; rfl
      | Scall optid _ fn args =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i tf htf
          peel h
          rename_i targs htargs; cases h
          simp only [cmReady]
          rw [transl_exprlist_length cenv args targs htargs]
          exact call_ready dm dm' hdm v cenv fn tf htf _ _ hs
      | Sbuiltin optid ef args =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i targs htargs; cases h
          simp only [cmReady]
          rw [transl_exprlist_length cenv args targs htargs]
          exact hs
      | Sseq a b =>
          simp only [csReady, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta
          peel h
          rename_i tb htb; cases h
          simp only [cmReady, Bool.and_eq_true]
          exact ⟨transl_stmt_ready v cenv xenv a ta hta hs.1, transl_stmt_ready v cenv xenv b tb htb hs.2⟩
      | Sifthenelse c a b =>
          simp only [csReady, Bool.and_eq_true] at hs
          simp only [transl_stmt] at h
          peel h
          peel h
          rename_i ta hta
          peel h
          rename_i tb htb; cases h
          simp only [cmReady, Bool.and_eq_true]
          exact ⟨transl_stmt_ready v cenv xenv a ta hta hs.1, transl_stmt_ready v cenv xenv b tb htb hs.2⟩
      | Sloop a =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ready v cenv xenv a ta hta hs
      | Sblock a =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ready v cenv _ a ta hta hs
      | Slabel _ a =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          rename_i ta hta; cases h
          exact transl_stmt_ready v cenv xenv a ta hta hs
      | Sreturn r =>
          cases r with
          | none => simp only [transl_stmt] at h; cases h; rfl
          | some e => simp only [transl_stmt] at h; peel h; cases h; rfl
      | Sswitch isLong e cases =>
          simp only [csReady] at hs
          simp only [transl_stmt] at h
          peel h
          exact transl_lblstmt_ready v cenv _ cases _ ts h hs rfl

theorem transl_lblstmt_ready (v : Bool) (cenv) : ∀ (xenv) (ls : CSLbl) body ts,
    transl_lblstmt cenv xenv ls body = .OK ts → csLblReady v dm ls = true →
    cmReady v dm' body = true → cmReady v dm' ts = true
  | xenv, ls, body, ts, h, hls, hb => by
      cases ls with
      | LSnil =>
          simp only [transl_lblstmt] at h; cases h
          simp [cmReady, hb]
      | LScons _ s rest =>
          simp only [csLblReady, Bool.and_eq_true] at hls
          simp only [transl_lblstmt] at h
          peel h
          rename_i t ht
          refine transl_lblstmt_ready v cenv _ rest _ ts h hls.2 ?_
          simp only [cmReady, Bool.and_eq_true]
          exact ⟨hb, transl_stmt_ready v cenv xenv s t ht hls.1⟩
end

end Cminorgen

/-- Cminorgen carries the builtin frontend premise from Csharpminor to Cminor. -/
theorem cminorgen_ready (p : CompCert4Lean.Cfrontend.Csharpminor.program) (tp : Cminor.program)
    (h : CompCert4Lean.Cfrontend.Cminorgen.transl_program p = .OK tp)
    (hp : CsharpminorReadyProgram p) : CminorReadyProgram tp := by
  have hdm : ∀ id ef, PTree.get id (prog_defmap tp) = some (Gfun (External ef)) →
      PTree.get id (prog_defmap p) = some (Gfun (External ef)) := by
    intro id ef hg
    obtain ⟨g, hg', hf⟩ := transform_partial_program2_defmap _ _ p tp h id _ hg
    cases g with
    | Internal f =>
        simp only [CompCert4Lean.Cfrontend.Cminorgen.transl_fundef, transf_partial_fundef] at hf
        split at hf <;> cases hf
    | External ef' =>
        simp only [CompCert4Lean.Cfrontend.Cminorgen.transl_fundef, transf_partial_fundef] at hf
        cases hf
        exact hg'
  intro i f hm
  obtain ⟨g, hin, hg⟩ :=
    CompCert4Lean.Backend.SelectionSupportedOps.transform_partial_program_internal _ p tp h i f hm
  have hr := hp i g hin
  unfold CompCert4Lean.Cfrontend.Cminorgen.transl_function at hg
  dsimp only at hg
  split at hg
  · unfold CompCert4Lean.Cfrontend.Cminorgen.transl_funbody at hg
    split at hg
    · cases hg
    · rename_i body hbody
      cases hg
      exact transl_stmt_ready _ _ hdm _ _ _ _ _ hbody hr
  · cases hg

end CompCert4Lean.Allocator.Complete.BuiltinShapesFront
