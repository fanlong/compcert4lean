import CompCert4Lean.Allocator.BuiltinShapesRTLgen

/-!
# Selection produces ready builtins from ready Cminor builtins

Selection turns a Cminor builtin (an `Sbuiltin`, or a call to an external
function Selection inlines, `classify_call … = Call_builtin ef`) into an
assignment, a no-op, or a CminorSel `Sbuiltin` whose operands are
`sel_builtin_arg e c` for Selection's constraint `c`. An operand is either
`BA e'` or a `builtin_arg e'` that meets `c` (`builtin_arg_ok`); since `e'` is
supported, it is not a `BA_splitlong` (that needs `Omakelong`), and every
other operand meeting `c` has the shape `c` asks for. So the CminorSel builtin
is ready (`selReady`) when the Cminor builtin's operand count, result and
signature are (`FrontReady`, the frontend premises P1–P4).
-/

namespace CompCert4Lean.Allocator.BuiltinShapesSelection

open CompCert4Lean.Backend
open CompCert4Lean.Backend.CminorSel
open CompCert4Lean.Backend.Selection
open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Op
open CompCert4Lean.Backend.SelectionSupportedOps
open CompCert4Lean.Allocator.BridgeAllocation
open CompCert4Lean.Allocator.BuiltinReadiness
open CompCert4Lean.Allocator.BuiltinShapesRTLgen

/-! ## The frontend premise -/

/-- (P1–P4) A Cminor builtin `ef` with `n` operands and result `optid` that
Selection keeps is ready once its operands are registers: the operand count,
result form, variadic use and signature are those the bridge accepts. -/
def DefaultReady (v : Bool) (ef : external_function) (n : Nat) (optid : Option ident) : Bool :=
  ShapeReady v ef (List.replicate n (.BA ())) (resShape (ef_sig ef).sig_res (sel_builtin_res optid)) &&
    SigReady ef

/-- Arities at which `sel_known_builtin` turns a known builtin into an expression. -/
def knownArity : CompCert4Lean.Common.Builtins.builtin_function → Nat → Bool
  | .BI_platform .BI_fmax, n | .BI_platform .BI_fmin, n => n == 2
  | .BI_standard (.BI_select _), n => n == 3
  | .BI_standard .BI_fabs, n | .BI_standard .BI_fabsf, n => n == 1
  | _, _ => false

/-- Selection replaces the builtin by an assignment or a no-op. -/
def lowered (ef : external_function) (n : Nat) (optid : Option ident) : Bool :=
  match ef with
  | .EF_builtin name sg =>
      match CompCert4Lean.Common.Builtins.lookup_builtin_function name sg with
      | some bf => optid.isNone || knownArity bf n
      | none => false
  | _ => false

/-- (P1–P4) The frontend premise on one Cminor builtin. -/
def FrontReady (v : Bool) (ef : external_function) (n : Nat) (optid : Option ident) : Bool :=
  lowered ef n optid || DefaultReady v ef n optid

/-- Every builtin of a Cminor statement is `FrontReady`. -/
def cmReady (v : Bool) (dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef) :
    Cminor.stmt → Bool
  | .Sbuiltin optid ef args => FrontReady v ef args.length optid
  | .Scall optid _ fn args =>
      match classify_call dm fn with
      | .Call_builtin ef => FrontReady v ef args.length optid
      | _ => true
  | .Sseq a b | .Sifthenelse _ a b => cmReady v dm a && cmReady v dm b
  | .Sloop a | .Sblock a | .Slabel _ a => cmReady v dm a
  | _ => true

/-- Every builtin of every internal function of a Cminor program is `FrontReady`. -/
def CminorReadyProgram (p : Cminor.program) : Prop :=
  ∀ i f, (i, Gfun (Internal f)) ∈ p.prog_defs →
    cmReady f.fn_sig.sig_cc.cc_vararg.isSome (prog_defmap p) f.fn_body = true

/-! ## Operand shapes -/

theorem shapeOK_BA {A : Type} (c : builtin_arg_constraint) (x : A) : shapeOK c (.BA x) = true := by
  cases c <;> rfl

theorem shapeOK_of_ok {A : Type} (c : builtin_arg_constraint) (ba : builtin_arg A)
    (hs : ∀ h l, ba ≠ .BA_splitlong h l) (hok : X86.Op.builtin_arg_ok ba c = true) : shapeOK c ba = true := by
  cases ba with
  | BA x => exact shapeOK_BA c x
  | BA_splitlong x y => exact absurd rfl (hs x y)
  | BA_addptr a1 a2 =>
      cases c <;> try rfl
      all_goals cases a1 <;> cases a2 <;> simp_all [X86.Op.builtin_arg_ok, builtin_arg_ok_1, shapeOK, addrShape0]
  | _ => cases c <;> simp_all [X86.Op.builtin_arg_ok, builtin_arg_ok_1, shapeOK, addrShape0, isBA]

theorem builtin_arg_nosplit (e : CminorSel.expr) (he : exprOK e = true) :
    ∀ h l, CompCert4Lean.X86.SelectOp.builtin_arg e ≠ .BA_splitlong h l := by
  intro h l
  unfold CompCert4Lean.X86.SelectOp.builtin_arg CompCert4Lean.X86.SelectOp.builtin_arg_match
  repeat' split
  all_goals first
    | (intro hc; cases hc; done)
    | (simp [exprOK, RTLSupportedOps.opOK] at he; done)
    | (unfold CompCert4Lean.X86.SelectOp.builtin_arg_addr
         CompCert4Lean.X86.SelectOp.builtin_arg_addr_match
       repeat' split
       all_goals (intro hc; cases hc))
    | skip

theorem shapesOK_nil {A : Type} : ∀ (al : List (builtin_arg A)), shapesOK [] al = true →
    al.all isBA = true
  | [], _ => rfl
  | a :: al, h => by
      simp only [shapesOK, List.headD, List.tail, Bool.and_eq_true, shapeOK] at h
      simp [h.1, shapesOK_nil al h.2]

theorem shapesOK_replicate {A : Type} (x : A) : ∀ (n : Nat) (cl : List builtin_arg_constraint),
    shapesOK cl (List.replicate n (.BA x)) = true
  | 0, _ => rfl
  | n + 1, cl => by simp [List.replicate_succ, shapesOK, shapeOK_BA, shapesOK_replicate x n]

/-- Ready operand shapes, a ready count and result give a ready builtin. -/
theorem shape_of_front {A : Type} (v : Bool) (ef : external_function) (al : List (builtin_arg A))
    (r : builtin_res Reg) (hf : ShapeReady v ef (List.replicate al.length (.BA ())) r = true)
    (hs : shapesOK (CompCert4Lean.X86.Machregs.builtin_constraints ef) al = true) :
    ShapeReady v ef al r = true := by
  have hrep := shapesOK_replicate () al.length
  cases ef with
  | EF_builtin name sg =>
      have hb := shapesOK_nil al hs
      simp only [ShapeReady, inlineShape, hrep, hs, hb, List.length_replicate,
        List.all_replicate, isBA] at hf ⊢
      simpa [List.isEmpty_replicate, List.isEmpty_iff] using hf
  | EF_annot_val _ _ _ =>
      have hb := shapesOK_nil al hs
      simp only [ShapeReady, hrep, hs, hb, List.length_replicate, List.all_replicate, isBA] at hf ⊢
      simpa using hf
  | _ => simpa [ShapeReady, hrep, hs, List.length_replicate] using hf

section Sel

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [hf : CompCert4Lean.Backend.SplitLong.helper_functions]

-- The lemmas share Selection's certificate and helper instances; not all use every one.
set_option linter.unusedSectionVars false

theorem sel_builtin_arg_shape (cfg : CompCert4Lean.Config.CompilerConfig) (e : Cminor.expr)
    (c : builtin_arg_constraint) (h : cminorExprOK e = true) :
    shapeOK c (sel_builtin_arg cfg e c) = true := by
  unfold sel_builtin_arg
  dsimp only
  split
  · rename_i hok
    exact shapeOK_of_ok c _ (builtin_arg_nosplit _ (sel_expr_ok cfg e h)) hok
  · exact shapeOK_BA c _

theorem sel_builtin_args_shape (cfg : CompCert4Lean.Config.CompilerConfig) :
    ∀ (l : List Cminor.expr) (cs : List builtin_arg_constraint), l.all cminorExprOK = true →
      shapesOK cs (sel_builtin_args cfg l cs) = true ∧ (sel_builtin_args cfg l cs).length = l.length
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: rest, cs, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have ih := sel_builtin_args_shape cfg rest cs.tail h.2
      simp only [sel_builtin_args, shapesOK, List.length_cons, Bool.and_eq_true, ih.2]
      refine ⟨⟨sel_builtin_arg_shape cfg a _ h.1, ih.1⟩, ?_⟩
      trivial

theorem sel_builtin_default_ready (cfg : CompCert4Lean.Config.CompilerConfig) (v : Bool) (optid)
    (ef) (args : List Cminor.expr) (h : args.all cminorExprOK = true)
    (hr : DefaultReady v ef args.length optid = true) :
    selStmtReady v (sel_builtin_default cfg optid ef args) = true := by
  simp only [sel_builtin_default, selStmtReady, selReady, Bool.and_eq_true]
  simp only [DefaultReady, Bool.and_eq_true] at hr
  obtain ⟨hs, hl⟩ := sel_builtin_args_shape cfg args (CompCert4Lean.X86.Machregs.builtin_constraints ef) h
  refine ⟨shape_of_front v ef _ _ (by rw [hl]; exact hr.1) hs, hr.2⟩

theorem known_none (cfg : CompCert4Lean.Config.CompilerConfig) (bf) (args : List Cminor.expr)
    (h : sel_known_builtin bf (sel_exprlist cfg args) = none) : knownArity bf args.length = false := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
    rcases bf with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _) <;>
    simp_all [sel_known_builtin, sel_exprlist, X86.SelectOp.platform_builtin, knownArity]

theorem sel_builtin_ready (cfg : CompCert4Lean.Config.CompilerConfig) (v : Bool) (optid)
    (ef) (args : List Cminor.expr) (h : args.all cminorExprOK = true)
    (hr : FrontReady v ef args.length optid = true) :
    selStmtReady v (sel_builtin cfg optid ef args) = true := by
  unfold sel_builtin
  unfold FrontReady lowered at hr
  split
  · rename_i name sg
    split
    · rename_i bf hbf
      simp only [hbf] at hr
      split
      · split
        · rfl
        · rename_i hk
          simp only [Option.isNone_some, known_none cfg bf args hk, Bool.or_false,
            Bool.false_or] at hr
          exact sel_builtin_default_ready cfg v _ _ _ h hr
      · rfl
    · rename_i hbf
      simp only [hbf, Bool.false_or] at hr
      exact sel_builtin_default_ready cfg v _ _ _ h hr
  · simp only [Bool.false_or] at hr
    exact sel_builtin_default_ready cfg v _ _ _ h hr

theorem if_conversion_ready (cfg : CompCert4Lean.Config.CompilerConfig) (v : Bool) (oracle) (ki)
    (env) (cond : Cminor.expr) (ifso ifnot : Cminor.stmt) (kont) (s)
    (h : if_conversion cfg oracle ki env cond ifso ifnot kont = some s) :
    selStmtReady v s = true := by
  unfold if_conversion at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (unfold if_conversion_base at h
       dsimp only at h
       split at h
       · cases h; rfl
       · cases h)

theorem sel_stmt_ready (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm : CompCert4Lean.Lib.Maps.PTree.t Selection.globdef) (ki) (env) (v : Bool) :
    ∀ (s : Cminor.stmt) (k s' : CminorSel.stmt), cminorStmtOK s = true → cmReady v dm s = true →
      sel_stmt cfg oracle dm ki env s k = .OK s' → selStmtReady v s' = true
  | .Scall optid sg fn args, _, _, hs, hr, h => by
      simp only [cminorStmtOK, Bool.and_eq_true] at hs
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      simp only [cmReady] at hr
      split
      · rfl
      · rfl
      · rename_i ef hc
        rw [hc] at hr
        split
        · exact sel_builtin_ready cfg v _ _ _ hs.2 hr
        · split <;> rfl
  | .Sbuiltin optid ef args, _, _, hs, hr, h => by
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      exact sel_builtin_ready cfg v _ _ _ (by simpa [cminorStmtOK] using hs) hr
  | .Sseq s1 s2, k, s', hs, hr, h => by
      simp only [cminorStmtOK, cmReady, Bool.and_eq_true] at hs hr
      simp only [sel_stmt] at h
      split at h
      · cases h
      · rename_i s2' h2
        split at h
        · cases h
        · rename_i s1' h1
          cases h
          simp only [selStmtReady, Bool.and_eq_true]
          exact ⟨sel_stmt_ready cfg oracle dm ki env v s1 _ _ hs.1 hr.1 h1,
            sel_stmt_ready cfg oracle dm ki env v s2 _ _ hs.2 hr.2 h2⟩
  | .Sifthenelse c s1 s2, k, s', hs, hr, h => by
      simp only [cminorStmtOK, cmReady, Bool.and_eq_true] at hs hr
      simp only [sel_stmt] at h
      split at h
      · rename_i s0 hif
        cases h
        exact if_conversion_ready cfg v oracle ki env c s1 s2 k _ hif
      · split at h
        · rename_i s1' s2' h1 h2
          cases h
          simp only [selStmtReady, Bool.and_eq_true]
          exact ⟨sel_stmt_ready cfg oracle dm ki env v s1 _ _ hs.1.2 hr.1 h1,
            sel_stmt_ready cfg oracle dm ki env v s2 _ _ hs.2 hr.2 h2⟩
        · cases h
        · cases h
  | .Sloop body, k, s', hs, hr, h | .Sblock body, k, s', hs, hr, h
  | .Slabel _ body, k, s', hs, hr, h => by
      simp only [sel_stmt] at h
      split at h
      · rename_i b hb
        cases h
        simp only [selStmtReady]
        exact sel_stmt_ready cfg oracle dm ki env v body _ _ (by simpa [cminorStmtOK] using hs)
          (by simpa [cmReady] using hr) hb
      · cases h
  | .Sskip, _, _, _, _, h | .Sexit _, _, _, _, _, h | .Sgoto _, _, _, _, _, h
  | .Sreturn none, _, _, _, _, h | .Sassign _ _, _, _, _, _, h | .Sreturn (some _), _, _, _, _, h => by
      simp [sel_stmt] at h; subst h; rfl
  | .Stailcall _ _ _, _, _, _, _, h => by
      simp only [sel_stmt, CompCert4Lean.Common.Errors.res.OK.injEq] at h; subst h
      split <;> rfl
  | .Sstore chunk a v', _, _, _, _, h => by
      unfold sel_stmt at h
      split at h
      simp at h; subst h; rfl
  | .Sswitch b e cases dfl, _, _, _, _, h => by
      cases b <;> simp only [sel_stmt] at h <;> split at h <;> cases h <;> rfl

theorem sel_function_ready (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (dm) (hf : CompCert4Lean.Backend.SplitLong.helper_functions) (f : Cminor.function)
    (f' : CminorSel.function) (hs : cminorStmtOK f.fn_body = true)
    (hr : cmReady f.fn_sig.sig_cc.cc_vararg.isSome dm f.fn_body = true)
    (h : sel_function cfg oracle dm hf f = .OK f') :
    selStmtReady f'.fn_sig.sig_cc.cc_vararg.isSome f'.fn_body = true := by
  unfold sel_function at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i body' hb
      cases h
      exact sel_stmt_ready (hf := hf) cfg oracle dm _ _ _ _ _ _ hs hr hb

end Sel

section Prog

variable [binary64_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_certificate : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]
variable [binary64_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 53) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 1024)]
variable [binary32_inverse_certificate : CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 24) (CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat 128)]

/-- Selection keeps every builtin ready. -/
theorem sel_program_ready (cfg : CompCert4Lean.Config.CompilerConfig) (oracle : SelectionOracle)
    (p : Cminor.program) (p' : CminorSel.program) (hp : CminorProgramOK p)
    (hr : CminorReadyProgram p) (h : sel_program cfg oracle p = .OK p') : SelReadyProgram p' := by
  unfold sel_program at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hf _
    intro i f' hm
    obtain ⟨f, hin, hf'⟩ := transform_partial_program_internal _ p p' h i f' hm
    exact sel_function_ready cfg oracle _ hf f f' (hp i f hin) (hr i f hin) hf'

/-- Selection followed by RTL generation: ready Cminor builtins become RTL
builtins with ready shapes. -/
theorem sel_transl_program_ready (cfg : CompCert4Lean.Config.CompilerConfig)
    (oracle : SelectionOracle) (p : Cminor.program) (p1 : CminorSel.program)
    (p2 : CompCert4Lean.Backend.RTL.program) (hp : CminorProgramOK p) (hr : CminorReadyProgram p)
    (h1 : sel_program cfg oracle p = .OK p1)
    (h2 : CompCert4Lean.Backend.RTLgen.transl_program p1 = .OK p2) :
    BuiltinShapesPasses.ShapesReadyProgram p2 :=
  transl_program_ready p1 p2 (sel_program_ok cfg oracle p p1 hp h1)
    (sel_program_ready cfg oracle p p1 hp hr h1) h2

end Prog

end CompCert4Lean.Allocator.BuiltinShapesSelection