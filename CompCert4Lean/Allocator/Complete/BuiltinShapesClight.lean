import CompCert4Lean.Allocator.Complete.BuiltinShapesFront
import CompCert4Lean.Cfrontend.Cshmgen
import CompCert4Lean.Cfrontend.CshmgenSupportedOps

/-!
# The builtin frontend premise on Clight

`ClightReadyProgram` states the builtin premise on Clight: every `Sbuiltin`,
and every call whose callee names an inlined external function, is
`FrontReady`.  Cshmgen carries it to `CsharpminorReadyProgram`.  The
`EF_memcpy` builtins Cshmgen adds for structure assignments are always ready,
since type sizes are nonnegative.

A callee "names" `id` (`clHead`) when it is `id` under dereferences, address-of
and casts: these are the only Clight expressions Cshmgen turns into `&id`.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinShapesClight

open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Cfrontend.Cshmgen
open CompCert4Lean.Allocator.Complete.BuiltinShapesSelection (FrontReady)
open CompCert4Lean.Allocator.Complete.BuiltinShapesFront

abbrev LExpr := CompCert4Lean.Cfrontend.Clight.expr
abbrev LStmt := CompCert4Lean.Cfrontend.Clight.statement
abbrev LLbl := CompCert4Lean.Cfrontend.Clight.labeled_statements
abbrev CExpr := CompCert4Lean.Cfrontend.Csharpminor.expr
abbrev LDefmap := PTree.t (globdef CompCert4Lean.Cfrontend.Clight.fundef CompCert4Lean.Cfrontend.Ctypes.type)

/-! ## Callees Cshmgen turns into `&id` -/

def clHead : LExpr → Option ident
  | .Evar id _ => some id
  | .Ederef b _ | .Eaddrof b _ | .Ecast b _ => clHead b
  | _ => none

theorem cast_addr (t1 t2) (e : CExpr) (id) (h : make_cast t1 t2 e = .OK (.Eaddrof id)) :
    e = .Eaddrof id := by
  unfold make_cast at h
  split at h <;>
    (try simp only [make_singleoffloat, make_floatofsingle, make_floatofint, make_singleofint,
      make_intoffloat, make_intofsingle, make_longofint, make_floatoflong, make_singleoflong,
      make_longoffloat, make_longofsingle, make_cast_int, make_cmpu_ne_zero] at h) <;>
    (repeat' split at h) <;> first | (cases h; done) | simp_all

theorem binop_addr (ce op a ta b tb) (id) (h : transl_binop ce op a ta b tb = .OK (.Eaddrof id)) :
    False := by
  unfold transl_binop at h
  split at h <;>
    (try simp only [make_add, make_sub, make_mul, make_div, make_mod, make_and, make_or, make_xor,
       make_shl, make_shr, make_cmp, make_binarith, make_binarith_int, make_add_ptr_int,
       make_add_ptr_long, make_cmp_ptr] at h) <;>
    (repeat' split at h) <;> first | (cases h; done) | simp_all

theorem unop_addr (op a ta) (id) (h : transl_unop op a ta = .OK (.Eaddrof id)) : False := by
  unfold transl_unop at h
  split at h <;>
    (try simp only [make_notbool, make_notint, make_neg, make_absfloat] at h) <;>
    (repeat' split at h) <;> first | (cases h; done) | simp_all

theorem load_addr (addr : CExpr) (ty bf) (id) (h : make_load addr ty bf = .OK (.Eaddrof id)) :
    addr = .Eaddrof id := by
  unfold make_load at h
  split at h
  · split at h <;> first | (cases h; done) | simp_all
  · unfold make_extract_bitfield at h
    split at h <;> cases h

theorem field_addr (ce ty i a) (id) (bf) (h : make_field_access ce ty i a = .OK (.Eaddrof id, bf)) :
    False := by
  unfold make_field_access at h
  dsimp only at h
  split at h
  · cases h
  · split at h <;> cases h

mutual
theorem transl_expr_head (ce) : ∀ (a : LExpr) id, transl_expr ce a = .OK (.Eaddrof id) →
    clHead a = some id
  | .Econst_int _ _, id, h | .Econst_float _ _, id, h | .Econst_single _ _, id, h
  | .Econst_long _ _, id, h => by
      simp [transl_expr, make_intconst, make_floatconst, make_singleconst, make_longconst] at h
  | .Evar i ty, id, h => by
      simp only [transl_expr] at h
      cases load_addr _ _ _ _ h
      rfl
  | .Etempvar _ _, id, h => by simp [transl_expr] at h
  | .Ederef b ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        cases load_addr _ _ _ _ h
        exact transl_expr_head ce b id htb
  | .Eaddrof b ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i htb
        cases h
        exact transl_lvalue_head ce b id _ htb
      · cases h
  | .Eunop op b ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · exact (unop_addr _ _ _ _ h).elim
  | .Ebinop op b c ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · split at h
        · cases h
        · exact (binop_addr _ _ _ _ _ _ _ h).elim
  | .Ecast b ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · rename_i tb htb
        cases cast_addr _ _ _ _ h
        exact transl_expr_head ce b id htb
  | .Efield b i ty, id, h => by
      simp only [transl_expr] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i addr bf hf
          cases load_addr _ _ _ _ h
          exact (field_addr _ _ _ _ _ _ hf).elim
  | .Esizeof _ _, id, h => by
      simp only [transl_expr] at h
      split at h <;> simp [make_ptrofsconst] at h
      split at h <;> cases h
  | .Ealignof _ _, id, h => by
      simp only [transl_expr] at h
      split at h <;> simp [make_ptrofsconst] at h
      split at h <;> cases h

theorem transl_lvalue_head (ce) : ∀ (a : LExpr) id bf, transl_lvalue ce a = .OK (.Eaddrof id, bf) →
    clHead a = some id
  | .Evar i ty, id, bf, h => by simp only [transl_lvalue] at h; cases h; rfl
  | .Ederef b ty, id, bf, h => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · rename_i tb htb
        cases h
        exact transl_expr_head ce b id htb
  | .Efield b i ty, id, bf, h => by
      simp only [transl_lvalue] at h
      split at h
      · cases h
      · exact (field_addr _ _ _ _ _ _ h).elim
  | .Econst_int _ _, _, _, h | .Econst_float _ _, _, _, h | .Econst_single _ _, _, _, h
  | .Econst_long _ _, _, _, h | .Etempvar _ _, _, _, h | .Eaddrof _ _, _, _, h
  | .Eunop _ _ _, _, _, h | .Ebinop _ _ _ _, _, _, h | .Ecast _ _, _, _, h
  | .Esizeof _ _, _, _, h | .Ealignof _ _, _, _, h => by
      simp only [transl_lvalue] at h; cases h
end

theorem transl_arglist_length (ce) : ∀ (l : List LExpr) tys tl,
    transl_arglist ce l tys = .OK tl → tl.length = l.length
  | [], [], tl, h => by simp only [transl_arglist] at h; cases h; rfl
  | [], _ :: _, tl, h => by simp only [transl_arglist] at h; cases h
  | a :: rest, _ :: tys, tl, h => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i trest htrest
            cases h
            simp [transl_arglist_length ce rest tys trest htrest]
  | a :: rest, [], tl, h => by
      simp only [transl_arglist] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i trest htrest
            cases h
            simp [transl_arglist_length ce rest [] trest htrest]

/-! ## Builtins Cshmgen adds -/

theorem memcpy_ready (v : Bool) (sz al : CompCert4Lean.Foundation.Numbers.Rocq.Coq.Z)
    (hsz : 0 ≤ CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ sz) :
    FrontReady v (.EF_memcpy sz al) 2 none = true := by
  simp [FrontReady, BuiltinShapesSelection.lowered, BuiltinShapesSelection.DefaultReady,
    BuiltinReadiness.ShapeReady, BuiltinReadiness.SigReady, BuiltinReadiness.SigClassReady,
    CompCert4Lean.Backend.RTLSupportedOps.xtypeNA, xtype_of_chunk, hsz,
    BuiltinShapesRTLgen.resShape, ef_sig, CompCert4Lean.X86.Machregs.builtin_constraints,
    BuiltinReadiness.shapesOK, BuiltinReadiness.shapeOK, BuiltinReadiness.addrShape0,
    BuiltinReadiness.needsShapes, BuiltinReadiness.isNone, BridgeAllocation.simpleRes,
    CompCert4Lean.Backend.Selection.sel_builtin_res]

variable (dm : CSDefmap) (dm0 : LDefmap)

/-- A call whose callee names an inlined external function is a ready builtin. -/
def clCallReady (v : Bool) (callee : Option ident) (n : Nat) (optid : Option ident) : Bool :=
  match callee with
  | some id =>
      match PTree.get id dm0 with
      | some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef _ _ _)) =>
          !ef_inline ef || FrontReady v ef n optid
      | _ => true
  | none => true

mutual
/-- Every builtin of a Clight statement is `FrontReady`. -/
def clReady (v : Bool) : LStmt → Bool
  | .Sbuiltin optid ef _ args => FrontReady v ef args.length optid
  | .Scall optid fn args => clCallReady dm0 v (clHead fn) args.length optid
  | .Ssequence a b | .Sifthenelse _ a b | .Sloop a b => clReady v a && clReady v b
  | .Slabel _ a => clReady v a
  | .Sswitch _ cases => clLblReady v cases
  | _ => true

def clLblReady (v : Bool) : LLbl → Bool
  | .LSnil => true
  | .LScons _ s rest => clReady v s && clLblReady v rest
end

def ClightReadyProgram (p : CompCert4Lean.Cfrontend.Clight.program) : Prop :=
  ∀ i f, (i, Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    clReady (prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p))
      f.fn_callconv.cc_vararg.isSome f.fn_body = true

set_option hygiene false in
/-- Peel one `match … with | .Error => … | .OK x => …` off `h`. -/
local macro "peel " x:ident hx:ident : tactic => `(tactic| (
  split at h
  · cases h
  rename_i $x:ident $hx:ident))

section Stmt

variable (hdm : ∀ id ef, PTree.get id dm = some (Gfun (External ef)) →
    ∃ args res cc, PTree.get id dm0 =
      some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef args res cc)))

include hdm in
theorem call_ready (v : Bool) (ce) (b : LExpr) (tb : CExpr) (htb : transl_expr ce b = .OK tb)
    (n : Nat) (optid) (h : clCallReady dm0 v (clHead b) n optid = true) :
    callReady v dm (csCallee tb) n optid = true := by
  cases tb with
  | Eaddrof id =>
      have hh := transl_expr_head ce b id htb
      rw [hh] at h
      simp only [csCallee, callReady]
      cases hg : PTree.get id dm with
      | none => erw [hg]
      | some g =>
          rcases g with (_ | ef) | _
          · erw [hg]
          · obtain ⟨args, res, cc, h0⟩ := hdm id ef hg
            simp only [clCallReady] at h
            erw [h0] at h
            erw [hg]
            exact h
          · erw [hg]
  | _ => rfl

theorem store_ready (v : Bool) (ce addr ty bf rhs) (ts) (h : make_store ce addr ty bf rhs = .OK ts) :
    csReady v dm ts = true := by
  unfold make_store at h
  split at h
  · split at h
    · cases h; rfl
    · unfold make_memcpy at h
      split at h
      · cases h
      · rename_i sz hsz
        cases h
        simp only [csReady, List.length_cons, List.length_nil]
        unfold CompCert4Lean.Cfrontend.Cshmgen.sizeof at hsz
        split at hsz
        · cases hsz
          exact memcpy_ready v _ _ (CompCert4Lean.Cfrontend.Ctypes.sizeof_pos _ _)
        · cases hsz
    · cases h
  · unfold make_store_bitfield at h
    split at h
    · cases h; rfl
    · cases h

theorem funcall_ready (v : Bool) (x tres sg fn args) (h : callReady v dm (csCallee fn) args.length x = true) :
    csReady v dm (make_funcall x tres sg fn args) = true := by
  unfold make_funcall
  split
  · simp [csReady, h]
  · exact h

include hdm in
mutual
theorem transl_statement_ready (v : Bool) (ce tyret) : ∀ (nbrk ncnt : Nat) (s : LStmt) ts,
    transl_statement ce tyret nbrk ncnt s = .OK ts → clReady dm0 v s = true → csReady v dm ts = true
  | _, _, .Sskip, ts, h, _ | _, _, .Sbreak, ts, h, _ | _, _, .Scontinue, ts, h, _
  | _, _, .Sgoto _, ts, h, _ | _, _, .Sreturn none, ts, h, _ => by
      simp only [transl_statement] at h; cases h; rfl
  | _, _, .Sassign b c, ts, h, _ => by
      simp only [transl_statement] at h
      peel tb htb
      peel tc htc
      peel tc' htc'
      exact store_ready dm v _ _ _ _ _ ts h
  | _, _, .Sset x b, ts, h, _ => by
      simp only [transl_statement] at h
      peel tb htb
      cases h; rfl
  | _, _, .Scall x b cl, ts, h, hs => by
      simp only [clReady] at hs
      simp only [transl_statement] at h
      split at h
      all_goals first
        | (cases h; done)
        | skip
      all_goals
        peel tb htb
        peel tcl htcl
        cases h
        refine funcall_ready dm v _ _ _ _ _ ?_
        rw [transl_arglist_length ce _ _ tcl htcl]
        exact call_ready dm dm0 hdm v ce b tb htb _ _ hs
  | _, _, .Sbuiltin x ef tyargs bl, ts, h, hs => by
      simp only [clReady] at hs
      simp only [transl_statement] at h
      peel tbl htbl
      cases h
      simp only [csReady]
      rw [transl_arglist_length ce bl tyargs tbl htbl]
      exact hs
  | nbrk, ncnt, .Ssequence s1 s2, ts, h, hs => by
      simp only [clReady, Bool.and_eq_true] at hs
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      simp [csReady, transl_statement_ready v ce tyret nbrk ncnt s1 t1 h1 hs.1,
        transl_statement_ready v ce tyret nbrk ncnt s2 t2 h2 hs.2]
  | nbrk, ncnt, .Sifthenelse e s1 s2, ts, h, hs => by
      simp only [clReady, Bool.and_eq_true] at hs
      simp only [transl_statement] at h
      peel te hte
      peel t1 h1
      peel t2 h2
      cases h
      simp [csReady, transl_statement_ready v ce tyret nbrk ncnt s1 t1 h1 hs.1,
        transl_statement_ready v ce tyret nbrk ncnt s2 t2 h2 hs.2]
  | nbrk, ncnt, .Sloop s1 s2, ts, h, hs => by
      simp only [clReady, Bool.and_eq_true] at hs
      simp only [transl_statement] at h
      peel t1 h1
      peel t2 h2
      cases h
      simp [csReady, transl_statement_ready v ce tyret 1 0 s1 t1 h1 hs.1,
        transl_statement_ready v ce tyret 0 (ncnt + 1) s2 t2 h2 hs.2]
  | _, _, .Sreturn (some e), ts, h, _ => by
      simp only [transl_statement] at h
      peel te hte
      peel te' hte'
      cases h; rfl
  | nbrk, ncnt, .Sswitch a sl, ts, h, hs => by
      simp only [clReady] at hs
      simp only [transl_statement] at h
      peel ta hta
      peel tsl htsl
      have k := transl_lbl_stmt_ready v ce tyret 0 (ncnt + 1) sl tsl htsl hs
      split at h
      · cases h; simp [csReady, k]
      · cases h; simp [csReady, k]
      · cases h
  | nbrk, ncnt, .Slabel lbl s, ts, h, hs => by
      simp only [clReady] at hs
      simp only [transl_statement] at h
      peel t ht
      cases h
      simp [csReady, transl_statement_ready v ce tyret nbrk ncnt s t ht hs]

theorem transl_lbl_stmt_ready (v : Bool) (ce tyret) : ∀ (nbrk ncnt : Nat) (sl : LLbl) tsl,
    transl_lbl_stmt ce tyret nbrk ncnt sl = .OK tsl → clLblReady dm0 v sl = true →
    csLblReady v dm tsl = true
  | _, _, .LSnil, tsl, h, _ => by simp only [transl_lbl_stmt] at h; cases h; rfl
  | nbrk, ncnt, .LScons n s sl, tsl, h, hs => by
      simp only [clLblReady, Bool.and_eq_true] at hs
      simp only [transl_lbl_stmt] at h
      peel t ht
      peel t2 ht2
      cases h
      simp [csLblReady, transl_statement_ready v ce tyret nbrk ncnt s t ht hs.1,
        transl_lbl_stmt_ready v ce tyret nbrk ncnt sl t2 ht2 hs.2]
end

end Stmt

/-- Cshmgen carries the builtin frontend premise from Clight to Csharpminor. -/
theorem cshmgen_ready (p : CompCert4Lean.Cfrontend.Clight.program)
    (tp : CompCert4Lean.Cfrontend.Csharpminor.program)
    (h : transl_program p = .OK tp) (hp : ClightReadyProgram p) : CsharpminorReadyProgram tp := by
  have hdm : ∀ id ef, PTree.get id (prog_defmap tp) = some (Gfun (External ef)) →
      ∃ args res cc, PTree.get id (prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p)) =
        some (Gfun (CompCert4Lean.Cfrontend.Ctypes.fundef.External ef args res cc)) := by
    intro id ef hg
    obtain ⟨g, hg', hf⟩ := transform_partial_program2_defmap _ _ _ tp h id _ hg
    unfold transl_fundef at hf
    split at hf
    · split at hf <;> cases hf
    · split at hf
      · cases hf; exact ⟨_, _, _, hg'⟩
      · cases hf
  intro i f hm
  unfold transl_program transform_partial_program2 at h
  split at h
  · cases h
  rename_i defs hd
  cases h
  obtain ⟨fd, hin, hfd⟩ :=
    CompCert4Lean.Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hd i _ hm
  unfold transl_fundef at hfd
  split at hfd
  · rename_i g
    split at hfd
    · cases hfd
    · rename_i tg htg
      cases hfd
      have hr := hp i g hin
      unfold transl_function at htg
      split at htg
      · cases htg
      · rename_i tbody htbody
        split at htg
        · cases htg
        · cases htg
          exact transl_statement_ready _ _ hdm _ _ _ _ _ _ _ htbody hr
  · split at hfd <;> cases hfd

/-- **Clight to Cminor.** The builtin premise on Clight gives `CminorReadyProgram`;
`CminorProgramOK` holds with no premise. -/
theorem clight_cminor_ready (p : CompCert4Lean.Cfrontend.Clight.program)
    (p1 : CompCert4Lean.Cfrontend.Csharpminor.program) (p2 : CompCert4Lean.Backend.Cminor.program)
    (h1 : transl_program p = .OK p1) (h2 : CompCert4Lean.Cfrontend.Cminorgen.transl_program p1 = .OK p2)
    (hp : ClightReadyProgram p) :
    BuiltinShapesSelection.CminorReadyProgram p2 ∧
      CompCert4Lean.Backend.SelectionSupportedOps.CminorProgramOK p2 :=
  ⟨cminorgen_ready p1 p2 h2 (cshmgen_ready p p1 h1 hp),
    CompCert4Lean.Cfrontend.CminorgenSupportedOps.transl_program_ok p1 p2 h2
      (CompCert4Lean.Cfrontend.CshmgenSupportedOps.transl_program_ok p p1 h1)⟩

/-! ## Executable check -/

def clightReadyB (p : CompCert4Lean.Cfrontend.Clight.program) : Bool :=
  let dm := prog_defmap (CompCert4Lean.Cfrontend.Ctypes.program_of_program p)
  p.prog_defs.all fun
    | (_, .Gfun (.Internal f)) => clReady dm f.fn_callconv.cc_vararg.isSome f.fn_body
    | _ => true

theorem clightReady_of_check (p : CompCert4Lean.Cfrontend.Clight.program)
    (h : clightReadyB p = true) : ClightReadyProgram p := by
  intro i f hin
  exact List.all_eq_true.mp h _ hin

end CompCert4Lean.Allocator.Complete.BuiltinShapesClight
