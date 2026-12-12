import CompCert4Lean.Cfrontend.ClightTy
import CompCert4Lean.Backend.SelectionSigsNA

/-!
# Cminor signatures from C types avoid `Xany32`

Cshmgen builds the signature of every call and of every function from C types
(`argtype_of_type`, `rettype_of_type`), which never give `Xany32`, and emits
builtins only for the Clight builtins it translates and for `memcpy`. The
Clight check `ClightTy.programTy` asks that a builtin's declared argument types
project to the Cminor types of its C argument types (`argTys`), which are not
`Tany32` either. Cminorgen keeps every call, builtin and signature. So the
Cminor program Cshmgen and Cminorgen produce from a checked Clight program
passes `SelectionSigsNA.CminorNA` (`cminor_na`).
-/

namespace CompCert4Lean.Cfrontend.CminorSigsNA

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.Ctypes
open CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Cfrontend.ClightTy
open CompCert4Lean.Backend.RTLSupportedOps (sigNA xtypeNA)
open CompCert4Lean.Backend.RTLtypingNoAny32 (builtinNA)
open CompCert4Lean.Backend.SelectionSigsNA (cminorNA CminorNA)

/-! ## Types from C types -/

theorem xtypeNA_iff (x : xtype) : xtypeNA x = true ↔ proj_xtype x ≠ .Tany32 := by
  cases x <;> simp [xtypeNA, proj_xtype, Tptr, CompCert4Lean.X86_64.Archi.ptr64]

theorem T_ne (t : type) : T t ≠ .Tany32 := by
  cases t with
  | Tfloat fs _ => cases fs <;> simp [T, typ_of_type]
  | _ => simp [T, typ_of_type, Tptr, CompCert4Lean.X86_64.Archi.ptr64]

theorem argtype_na (t : type) : xtypeNA (argtype_of_type t) = true := by
  rw [xtypeNA_iff, argtype_ty]; exact T_ne t

theorem rettype_na (t : type) : xtypeNA (rettype_of_type t) = true := by
  cases t with
  | Tint sz sg _ => cases sz <;> cases sg <;> rfl
  | Tfloat fs _ => cases fs <;> rfl
  | _ => rfl

theorem typlist_na : ∀ (al : List expr) (tl : List type),
    (Cshmgen.typlist_of_arglist al tl).all xtypeNA = true
  | [], _ => rfl
  | _ :: al, t :: tl => by
      simp only [Cshmgen.typlist_of_arglist, List.all_cons, Bool.and_eq_true]
      exact ⟨argtype_na t, typlist_na al tl⟩
  | a :: al, [] => by
      simp only [Cshmgen.typlist_of_arglist, List.all_cons, Bool.and_eq_true]
      exact ⟨argtype_na _, typlist_na al []⟩

theorem argTys_ne : ∀ (al : List expr) (tl : List type), ∀ t ∈ argTys al tl, t ≠ .Tany32
  | [], _, t, ht => by simp [argTys] at ht
  | _ :: al, u :: tl, t, ht => by
      simp only [argTys, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact T_ne u
      · exact argTys_ne al tl t ht
  | a :: al, [], t, ht => by
      simp only [argTys, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact T_ne _
      · exact argTys_ne al [] t ht

theorem builtinNA_of_argTys {ef : external_function} {al : List expr} {tl : List type}
    (h : (ef_sig ef).sig_args.map proj_xtype = argTys al tl) : builtinNA ef = true := by
  have hall : (ef_sig ef).sig_args.all xtypeNA = true := by
    refine List.all_eq_true.mpr fun x hx => (xtypeNA_iff x).mpr ?_
    exact argTys_ne al tl _ (h ▸ List.mem_map_of_mem hx)
  unfold builtinNA
  split
  · rfl
  · rfl
  · exact hall

theorem signature_of_function_na (f : function) :
    sigNA (Cshmgen.signature_of_function f) = true := by
  simp only [sigNA, Cshmgen.signature_of_function, Bool.and_eq_true, List.all_map]
  exact ⟨List.all_eq_true.mpr fun p _ => argtype_na p.2, rettype_na _⟩

/-! ## Csharpminor -/

mutual
  /-- The calls and builtins of a Csharpminor statement have signatures without `Xany32`
  (builtins: their arguments). -/
  def csNA : Csharpminor.stmt → Bool
    | .Scall _ sg _ _ => sigNA sg
    | .Sbuiltin _ ef _ => builtinNA ef
    | .Sseq a b | .Sifthenelse _ a b => csNA a && csNA b
    | .Sloop a | .Sblock a | .Slabel _ a => csNA a
    | .Sswitch _ _ cases => lsNA cases
    | _ => true

  def lsNA : Csharpminor.lbl_stmt → Bool
    | .LSnil => true
    | .LScons _ s rest => csNA s && lsNA rest
end

/-! ## Cminorgen keeps calls and builtins -/

section Cminorgen

open CompCert4Lean.Cfrontend.Cminorgen

mutual
  theorem transl_stmt_na (cenv : compilenv) :
      ∀ (xenv : exit_env) (s : Csharpminor.stmt) {s' : Backend.Cminor.stmt},
        transl_stmt cenv xenv s = .OK s' → csNA s = true → cminorNA s' = true
    | xenv, .Sskip, s', h, _ => by simp only [transl_stmt] at h; cases h; rfl
    | xenv, .Sset id e, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; rfl
    | xenv, .Sstore chunk a v, s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl
    | xenv, .Scall optid sg f args, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; exact hs
    | xenv, .Sbuiltin optid ef args, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; exact hs
    | xenv, .Sseq s1 s2, s', h, hs => by
        simp only [csNA, Bool.and_eq_true] at hs
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            simp only [cminorNA, Bool.and_eq_true]
            exact ⟨transl_stmt_na cenv xenv s1 h1 hs.1, transl_stmt_na cenv xenv s2 h2 hs.2⟩
    | xenv, .Sifthenelse e s1 s2, s', h, hs => by
        simp only [csNA, Bool.and_eq_true] at hs
        simp only [transl_stmt] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              simp only [cminorNA, Bool.and_eq_true]
              exact ⟨transl_stmt_na cenv xenv s1 h1 hs.1, transl_stmt_na cenv xenv s2 h2 hs.2⟩
    | xenv, .Sloop s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_na (s' := t1) cenv xenv s h1 (by simpa [csNA] using hs)
    | xenv, .Sblock s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_na (s' := t1) cenv (true :: xenv) s h1 (by simpa [csNA] using hs)
    | xenv, .Sexit n, s', h, _ => by simp only [transl_stmt] at h; cases h; rfl
    | xenv, .Sswitch isLong e cases, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · exact transl_lblstmt_na cenv _ cases _ h rfl (by simpa [csNA] using hs)
    | xenv, .Sreturn none, s', h, _ => by
        simp only [transl_stmt] at h; cases h; rfl
    | xenv, .Sreturn (some e), s', h, _ => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · cases h; rfl
    | xenv, .Slabel l s, s', h, hs => by
        simp only [transl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          exact transl_stmt_na (s' := t1) cenv xenv s h1 (by simpa [csNA] using hs)
    | xenv, .Sgoto l, s', h, _ => by simp only [transl_stmt] at h; cases h; rfl

  theorem transl_lblstmt_na (cenv : compilenv) :
      ∀ (xenv : exit_env) (ls : Csharpminor.lbl_stmt) (body : Backend.Cminor.stmt)
        {s' : Backend.Cminor.stmt},
        transl_lblstmt cenv xenv ls body = .OK s' → cminorNA body = true → lsNA ls = true →
          cminorNA s' = true
    | xenv, .LSnil, body, s', h, hb, _ => by
        simp only [transl_lblstmt] at h; cases h
        simp [cminorNA, hb]
    | xenv, .LScons _ s rest, body, s', h, hb, hl => by
        simp only [lsNA, Bool.and_eq_true] at hl
        simp only [transl_lblstmt] at h
        split at h
        · cases h
        · rename_i t ht
          exact transl_lblstmt_na cenv xenv.tail rest _ h
            (by simp [cminorNA, hb, transl_stmt_na cenv xenv s ht hl.1]) hl.2
end

end Cminorgen

/-! ## Cshmgen builds signatures from C types -/

section Cshmgen

open CompCert4Lean.Cfrontend.Cshmgen

variable {ce : composite_env} {te : ident → typ}

theorem make_store_na {addr ty bf rhs st} (h : make_store ce addr ty bf rhs = .OK st) :
    csNA st = true := by
  unfold make_store at h
  split at h
  · split at h
    · cases h; rfl
    · unfold make_memcpy at h
      split at h
      · cases h
      · cases h; rfl
    all_goals cases h
  · unfold make_store_bitfield at h
    split at h
    · cases h; rfl
    · cases h

theorem make_funcall_na {x tres sg fn args} (h : sigNA sg = true) :
    csNA (make_funcall x tres sg fn args) = true := by
  unfold make_funcall
  split <;> simp [csNA, h]

mutual
  theorem transl_statement_na {tyret} :
      ∀ (s : statement) nbrk ncnt {s'}, transl_statement ce tyret nbrk ncnt s = .OK s' →
        stmtTy ce te tyret s = true → csNA s' = true
    | .Sskip, _, _, s', h, _ | .Sbreak, _, _, s', h, _ | .Scontinue, _, _, s', h, _
    | .Sgoto _, _, _, s', h, _ | .Sreturn none, _, _, s', h, _ => by
        simp only [transl_statement] at h; cases h <;> rfl
    | .Sassign b c, _, _, s', h, _ => by
        simp only [transl_statement] at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact make_store_na h
    | .Sset x b, _, _, s', h, _ => by
        simp only [transl_statement] at h
        split at h
        · cases h
        · cases h; rfl
    | .Scall x b cl, _, _, s', h, _ => by
        simp only [transl_statement] at h
        split at h
        all_goals first
          | cases h
          | (split at h
             · cases h
             · split at h
               · cases h
               · cases h
                 exact make_funcall_na (by
                   simp only [sigNA, Bool.and_eq_true]
                   exact ⟨typlist_na _ _, rettype_na _⟩))
    | .Sbuiltin x ef tys bl, _, _, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true, beq_iff_eq] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · cases h
          exact builtinNA_of_argTys hy.1.2
    | .Ssequence s1 s2, nbrk, ncnt, s', h, hy | .Sloop s1 s2, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            simp only [csNA, Bool.and_eq_true]
            exact ⟨transl_statement_na (s' := t1) s1 _ _ h1 hy.1,
              transl_statement_na (s' := t2) s2 _ _ h2 hy.2⟩
    | .Sifthenelse e s1 s2, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i t1 h1
            split at h
            · cases h
            · rename_i t2 h2; cases h
              simp only [csNA, Bool.and_eq_true]
              exact ⟨transl_statement_na s1 _ _ h1 hy.1.2, transl_statement_na s2 _ _ h2 hy.2⟩
    | .Sreturn (some e), _, _, s', h, _ => by
        simp only [transl_statement] at h
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl
    | .Sswitch a sl, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy, Bool.and_eq_true] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i tsl htsl
            have kl := transl_lbl_stmt_na sl _ _ htsl hy.1.2
            split at h
            · cases h; simpa [csNA] using kl
            · cases h; simpa [csNA] using kl
            · cases h
    | .Slabel l s, nbrk, ncnt, s', h, hy => by
        simp only [stmtTy] at hy
        simp only [transl_statement] at h
        split at h
        · cases h
        · rename_i t1 h1; cases h
          simpa [csNA] using transl_statement_na (s' := t1) s _ _ h1 hy

  theorem transl_lbl_stmt_na {tyret} :
      ∀ (sl : labeled_statements) nbrk ncnt {sl'},
        transl_lbl_stmt ce tyret nbrk ncnt sl = .OK sl' →
        lblTy ce te tyret sl = true → lsNA sl' = true
    | .LSnil, _, _, sl', h, _ => by simp only [transl_lbl_stmt] at h; cases h; rfl
    | .LScons _ s sl, nbrk, ncnt, sl', h, hy => by
        simp only [lblTy, Bool.and_eq_true] at hy
        simp only [transl_lbl_stmt] at h
        split at h
        · cases h
        · rename_i t1 h1
          split at h
          · cases h
          · rename_i t2 h2; cases h
            simp only [lsNA, Bool.and_eq_true]
            exact ⟨transl_statement_na s _ _ h1 hy.1, transl_lbl_stmt_na sl _ _ h2 hy.2⟩
end

end Cshmgen

/-! ## Functions and programs -/

theorem function_na {ce : composite_env} {f : function} {f' : Csharpminor.function}
    {g : Backend.Cminor.function} (hty : functionTy ce f = true)
    (h1 : Cshmgen.transl_function ce f = .OK f') (h2 : Cminorgen.transl_function f' = .OK g) :
    sigNA g.fn_sig = true ∧ cminorNA g.fn_body = true := by
  simp only [functionTy, Bool.and_eq_true] at hty
  unfold Cshmgen.transl_function at h1
  split at h1
  · cases h1
  · rename_i body hbody
    split at h1
    · cases h1
    · cases h1
      have hs := transl_statement_na _ _ _ hbody hty.1
      unfold Cminorgen.transl_function at h2
      dsimp only at h2
      split at h2
      · unfold Cminorgen.transl_funbody at h2
        split at h2
        · cases h2
        · rename_i body' hbody'
          cases h2
          exact ⟨signature_of_function_na f, transl_stmt_na _ _ _ hbody' hs⟩
      · cases h2

/-- The Cminor program Cshmgen and Cminorgen produce from a checked Clight program has
no `Xany32` in the signatures of its functions, calls and builtin arguments. -/
theorem cminor_na {p : program} {q : Csharpminor.program} {r : Backend.Cminor.program}
    (hty : programTy p = true) (h1 : Cshmgen.transl_program p = .OK q)
    (h2 : Cminorgen.transl_program q = .OK r) : CminorNA r := by
  intro i g hm
  obtain ⟨f, f', hm1, hf, hg⟩ := cminor_source h1 h2 i g hm
  simp only [programTy, List.all_eq_true] at hty
  exact function_na (hty _ hm1) hf hg

end CompCert4Lean.Cfrontend.CminorSigsNA
