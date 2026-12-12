import CompCert4Lean.Cfrontend.FrontendFresh
import CompCert4Lean.Cfrontend.Cshmgen
import CompCert4Lean.Cfrontend.Cminorgen

/-!
# Source-form premises of SimplExpr (§7.3)

`SourceForm p`: no function body contains the run-time-only forms `Eloc`,
`Eparen` or a non-numeric `Eval`. Under it, every error SimplExpr reports is
one of `is_bitfield_access` (the bitfield row of the census, discharged by
well-typedness in §7.1): `simplExpr_error_bitfield`.
-/

namespace CompCert4Lean.Cfrontend.FrontendForms

open CompCert4Lean.Foundation.Numbers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.SimplExpr
open CompCert4Lean.Cfrontend.FrontendFresh

private abbrev ident := CompCert4Lean.Common.AST.ident

/-! ## The predicate -/

mutual
  /-- `e` has no `Eloc`, `Eparen` or non-numeric `Eval`. -/
  def SrcE : Csyntax.expr → Prop
    | .Eval v _ =>
        match v with
        | .Vint _ | .Vlong _ | .Vfloat _ | .Vsingle _ => True
        | _ => False
    | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ => True
    | .Eloc _ _ _ _ | .Eparen _ _ _ => False
    | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _ | .Ecast l _
    | .Epostincr _ l _ => SrcE l
    | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
    | .Eassignop _ a b _ _ | .Ecomma a b _ => SrcE a ∧ SrcE b
    | .Econdition a b c _ => SrcE a ∧ SrcE b ∧ SrcE c
    | .Ecall a al _ => SrcE a ∧ SrcL al
    | .Ebuiltin _ _ al _ => SrcL al

  def SrcL : Csyntax.exprlist → Prop
    | .Enil => True
    | .Econs a al => SrcE a ∧ SrcL al
end

mutual
  /-- Executable check of `SrcE`. -/
  def srcEB : Csyntax.expr → Bool
    | .Eval v _ =>
        match v with
        | .Vint _ | .Vlong _ | .Vfloat _ | .Vsingle _ => true
        | _ => false
    | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ => true
    | .Eloc _ _ _ _ | .Eparen _ _ _ => false
    | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _ | .Ecast l _
    | .Epostincr _ l _ => srcEB l
    | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
    | .Eassignop _ a b _ _ | .Ecomma a b _ => srcEB a && srcEB b
    | .Econdition a b c _ => srcEB a && srcEB b && srcEB c
    | .Ecall a al _ => srcEB a && srcLB al
    | .Ebuiltin _ _ al _ => srcLB al

  def srcLB : Csyntax.exprlist → Bool
    | .Enil => true
    | .Econs a al => srcEB a && srcLB al
end

mutual
  theorem srcEB_iff : ∀ e : Csyntax.expr, srcEB e = true ↔ SrcE e
    | .Eval v _ => by cases v <;> simp [srcEB, SrcE]
    | .Evar _ _ | .Esizeof _ _ | .Ealignof _ _ | .Eloc _ _ _ _ | .Eparen _ _ _ => by
        simp [srcEB, SrcE]
    | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _ | .Ecast l _
    | .Epostincr _ l _ => by simp only [srcEB, SrcE]; exact srcEB_iff l
    | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
    | .Eassignop _ a b _ _ | .Ecomma a b _ => by
        simp only [srcEB, SrcE, Bool.and_eq_true, srcEB_iff a, srcEB_iff b]
    | .Econdition a b c _ => by
        simp only [srcEB, SrcE, Bool.and_eq_true, srcEB_iff a, srcEB_iff b, srcEB_iff c, and_assoc]
    | .Ecall a al _ => by simp only [srcEB, SrcE, Bool.and_eq_true, srcEB_iff a, srcLB_iff al]
    | .Ebuiltin _ _ al _ => by simp only [srcEB, SrcE]; exact srcLB_iff al

  theorem srcLB_iff : ∀ al : Csyntax.exprlist, srcLB al = true ↔ SrcL al
    | .Enil => by simp [srcLB, SrcL]
    | .Econs a al => by simp only [srcLB, SrcL, Bool.and_eq_true, srcEB_iff a, srcLB_iff al]
end

mutual
  /-- Every expression of `s` satisfies `SrcE`. -/
  def SrcS : Csyntax.statement → Prop
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => True
    | .Sdo e | .Sreturn (some e) => SrcE e
    | .Ssequence s1 s2 => SrcS s1 ∧ SrcS s2
    | .Sifthenelse e s1 s2 => SrcE e ∧ SrcS s1 ∧ SrcS s2
    | .Swhile e s | .Sdowhile e s => SrcE e ∧ SrcS s
    | .Sfor s1 e s2 s3 => SrcS s1 ∧ SrcE e ∧ SrcS s2 ∧ SrcS s3
    | .Sswitch e ls => SrcE e ∧ SrcLS ls
    | .Slabel _ s => SrcS s

  def SrcLS : Csyntax.labeled_statements → Prop
    | .LSnil => True
    | .LScons _ s rest => SrcS s ∧ SrcLS rest
end

mutual
  def srcSB : Csyntax.statement → Bool
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => true
    | .Sdo e | .Sreturn (some e) => srcEB e
    | .Ssequence s1 s2 => srcSB s1 && srcSB s2
    | .Sifthenelse e s1 s2 => srcEB e && srcSB s1 && srcSB s2
    | .Swhile e s | .Sdowhile e s => srcEB e && srcSB s
    | .Sfor s1 e s2 s3 => srcSB s1 && srcEB e && srcSB s2 && srcSB s3
    | .Sswitch e ls => srcEB e && srcLSB ls
    | .Slabel _ s => srcSB s

  def srcLSB : Csyntax.labeled_statements → Bool
    | .LSnil => true
    | .LScons _ s rest => srcSB s && srcLSB rest
end

mutual
  theorem srcSB_iff : ∀ s : Csyntax.statement, srcSB s = true ↔ SrcS s
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => by simp [srcSB, SrcS]
    | .Sdo e | .Sreturn (some e) => by simp only [srcSB, SrcS]; exact srcEB_iff e
    | .Ssequence s1 s2 => by simp only [srcSB, SrcS, Bool.and_eq_true, srcSB_iff s1, srcSB_iff s2]
    | .Sifthenelse e s1 s2 => by
        simp only [srcSB, SrcS, Bool.and_eq_true, srcEB_iff e, srcSB_iff s1, srcSB_iff s2, and_assoc]
    | .Swhile e s | .Sdowhile e s => by
        simp only [srcSB, SrcS, Bool.and_eq_true, srcEB_iff e, srcSB_iff s]
    | .Sfor s1 e s2 s3 => by
        simp only [srcSB, SrcS, Bool.and_eq_true, srcSB_iff s1, srcEB_iff e, srcSB_iff s2,
          srcSB_iff s3, and_assoc]
    | .Sswitch e ls => by simp only [srcSB, SrcS, Bool.and_eq_true, srcEB_iff e, srcLSB_iff ls]
    | .Slabel _ s => by simp only [srcSB, SrcS]; exact srcSB_iff s

  theorem srcLSB_iff : ∀ ls : Csyntax.labeled_statements, srcLSB ls = true ↔ SrcLS ls
    | .LSnil => by simp [srcLSB, SrcLS]
    | .LScons _ s rest => by
        simp only [srcLSB, SrcLS, Bool.and_eq_true, srcSB_iff s, srcLSB_iff rest]
end

/-- No function body of `p` contains `Eloc`, `Eparen` or a non-numeric
`Eval` (syntactic; stated on Csyntax). -/
def SourceForm (p : Csyntax.program) : Prop :=
  ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs → SrcS f.fn_body

/-- Executable check of `SourceForm`. -/
def sourceFormB (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | Gfun (Ctypes.fundef.Internal f) => srcSB f.fn_body
    | _ => true

theorem sourceFormB_iff (p : Csyntax.program) : sourceFormB p = true ↔ SourceForm p := by
  unfold sourceFormB SourceForm
  simp only [List.all_eq_true]
  constructor
  · intro h i f hm
    exact (srcSB_iff _).mp (h _ hm)
  · rintro h ⟨i, g⟩ hm
    match g, hm with
    | Gfun (Ctypes.fundef.Internal f), hm => exact (srcSB_iff _).mpr (h i f hm)
    | Gfun (Ctypes.fundef.External _ _ _ _), _ => rfl
    | Gvar _, _ => rfl

theorem sourceFormB_sound {p : Csyntax.program} (h : sourceFormB p = true) : SourceForm p :=
  (sourceFormB_iff p).mp h

instance (p : Csyntax.program) : Decidable (SourceForm p) :=
  decidable_of_iff _ (sourceFormB_iff p)

/-! ## Errors of SimplExpr under `SourceForm` -/

/-- `m` is an error of `is_bitfield_access`. -/
def BfErr (ce : Ctypes.composite_env) (m : errmsg) : Prop :=
  ∃ (a : Clight.expr) (g : generator), is_bitfield_access ce a g = .Err m

theorem bind_err {A B : Type} {x : mon A} {f : A → mon B} {g : generator} {m : errmsg}
    (H : SimplExpr.bind x f g = .Err m) :
    x g = .Err m ∨ ∃ (a : A) (g' : generator) (h : _), x g = .Res a g' h ∧ f a g' = .Err m := by
  cases h1 : x g with
  | Err m' => simp only [SimplExpr.bind, h1] at H; cases H; exact .inl rfl
  | Res a g' p1 =>
      cases h2 : f a g' with
      | Err m' => simp only [SimplExpr.bind, h1, h2] at H; cases H; exact .inr ⟨a, g', p1, rfl, h2⟩
      | Res b g3 p2 => simp [SimplExpr.bind, h1, h2] at H

theorem gensym_not_err {ty : Ctypes.type} {g : generator} {m : errmsg} :
    gensym ty g ≠ .Err m := by simp [gensym]

theorem transl_valof_err {ce : Ctypes.composite_env} {ty : Ctypes.type} {a : Clight.expr}
    {g : generator} {m : errmsg} (H : transl_valof ce ty a g = .Err m) : BfErr ce m := by
  unfold transl_valof at H
  split at H
  · rcases bind_err H with H | ⟨t, g1, _, _, H⟩
    · exact absurd H gensym_not_err
    · rcases bind_err H with H | ⟨bf, g2, _, _, H⟩
      · exact ⟨_, _, H⟩
      · cases H
  · cases H

theorem temp_for_sd_not_err {ty : Ctypes.type} {sd : set_destination} {g : generator}
    {m : errmsg} : temp_for_sd ty sd g ≠ .Err m := by
  unfold temp_for_sd; split
  · simp [ret]
  · exact gensym_not_err

/-- Splits a failing `bind` whose first step cannot fail. -/
macro "nofail" H:ident : tactic => `(tactic|
  (rcases bind_err $H:ident with $H:ident | ⟨_, _, _, _, $H:ident⟩
   · first | exact absurd $H:ident gensym_not_err | exact absurd $H:ident temp_for_sd_not_err))

section
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

mutual
theorem transl_expr_err (ce : Ctypes.composite_env) :
    ∀ (e : Csyntax.expr) (dst : destination) {g : generator} {m : errmsg}, SrcE e →
      transl_expr ce dst e g = .Err m → BfErr ce m
  | .Eloc _ _ _ _, _, _, _, hs, _ => hs.elim
  | .Eparen _ _ _, _, _, _, hs, _ => hs.elim
  | .Evar _ _, _, _, _, _, H => by cases H
  | .Esizeof _ _, _, _, _, _, H => by cases H
  | .Ealignof _ _, _, _, _, _, H => by cases H
  | .Eval v _, _, _, _, hs, H => by
      cases v <;> simp only [SrcE] at hs <;> cases H
  | .Ederef r _, dst, _, _, hs, H
  | .Efield r _ _, dst, _, _, hs, H
  | .Eaddrof r _, dst, _, _, hs, H
  | .Eunop _ r _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r _ hs H
      · cases H
  | .Evalof l _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce l _ hs H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_valof_err H
        · cases H
  | .Ebinop _ r1 r2 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r1 _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_err ce r2 _ hs.2 H
        · cases H
  | .Ecast r _, dst, _, _, hs, H => by
      cases dst with
      | For_effects => exact transl_expr_err ce r _ hs H
      | _ =>
          simp only [transl_expr] at H
          rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_expr_err ce r _ hs H
          · cases H
  | .Ecomma r1 r2 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r1 _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_err ce r2 _ hs.2 H
        · cases H
  | .Eseqand r1 r2 _, dst, _, _, hs, H
  | .Eseqor r1 r2 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r1 _ hs.1 H
      · cases dst with
        | For_effects =>
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_err ce r2 _ hs.2 H
            · cases H
        | _ =>
            nofail H
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_err ce r2 _ hs.2 H
            · cases H
  | .Econdition r1 r2 r3 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r1 _ hs.1 H
      · cases dst with
        | For_effects =>
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_err ce r2 _ hs.2.1 H
            · rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_expr_err ce r3 _ hs.2.2 H
              · cases H
        | _ =>
            nofail H
            rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_expr_err ce r2 _ hs.2.1 H
            · rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_expr_err ce r3 _ hs.2.2 H
              · cases H
  | .Eassign l1 r2 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce l1 _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_err ce r2 _ hs.2 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact ⟨_, _, H⟩
          · cases dst with
            | For_effects => cases H
            | _ => nofail H; cases H
  | .Eassignop _ l1 r2 _ _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce l1 _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_expr_err ce r2 _ hs.2 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_valof_err H
          · rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact ⟨_, _, H⟩
            · cases dst with
              | For_effects => cases H
              | _ => nofail H; cases H
  | .Epostincr _ l1 _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce l1 _ hs H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact ⟨_, _, H⟩
        · cases dst with
          | For_effects =>
              rcases bind_err H with H | ⟨_, _, _, _, H⟩
              · exact transl_valof_err H
              · cases H
          | _ => nofail H; cases H
  | .Ecall r1 rl _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r1 _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_exprlist_err ce rl hs.2 H
        · cases dst with
          | For_effects => cases H
          | _ => nofail H; cases H
  | .Ebuiltin _ _ rl _, dst, _, _, hs, H => by
      simp only [transl_expr] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_exprlist_err ce rl hs H
      · cases dst with
        | For_effects => cases H
        | _ => nofail H; cases H

theorem transl_exprlist_err (ce : Ctypes.composite_env) :
    ∀ (el : Csyntax.exprlist) {g : generator} {m : errmsg}, SrcL el →
      transl_exprlist ce el g = .Err m → BfErr ce m
  | .Enil, _, _, _, H => by cases H
  | .Econs r rl, _, _, hs, H => by
      simp only [transl_exprlist] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expr_err ce r _ hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_exprlist_err ce rl hs.2 H
        · cases H
end


theorem transl_expression_err {ce : Ctypes.composite_env} {e : Csyntax.expr} {g : generator}
    {m : errmsg} (hs : SrcE e) (H : transl_expression ce e g = .Err m) : BfErr ce m := by
  unfold transl_expression at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_err ce e _ hs H
  · cases H

theorem transl_expr_stmt_err {ce : Ctypes.composite_env} {e : Csyntax.expr} {g : generator}
    {m : errmsg} (hs : SrcE e) (H : transl_expr_stmt ce e g = .Err m) : BfErr ce m := by
  unfold transl_expr_stmt at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_err ce e _ hs H
  · cases H

theorem transl_if_err {ce : Ctypes.composite_env} {e : Csyntax.expr} {s1 s2 : Clight.statement}
    {g : generator} {m : errmsg} (hs : SrcE e) (H : transl_if ce e s1 s2 g = .Err m) :
    BfErr ce m := by
  unfold transl_if at H
  rcases bind_err H with H | ⟨_, _, _, _, H⟩
  · exact transl_expr_err ce e _ hs H
  · cases H

mutual
theorem transl_stmt_err (ce : Ctypes.composite_env) :
    ∀ (s : Csyntax.statement) {g : generator} {m : errmsg}, SrcS s →
      transl_stmt ce s g = .Err m → BfErr ce m
  | .Sskip, _, _, _, H | .Sbreak, _, _, _, H | .Scontinue, _, _, _, H | .Sgoto _, _, _, _, H
  | .Sreturn none, _, _, _, H => by cases H
  | .Sdo e, _, _, hs, H => transl_expr_stmt_err hs H
  | .Sreturn (some e), _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expression_err hs H
      · cases H
  | .Ssequence s1 s2, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_err ce s1 hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_err ce s2 hs.2 H
        · cases H
  | .Sifthenelse e s1 s2, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_err ce s1 hs.2.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_err ce s2 hs.2.2 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_expression_err hs.1 H
          · split at H <;> cases H
  | .Swhile e s1, _, _, hs, H | .Sdowhile e s1, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_if_err hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_stmt_err ce s1 hs.2 H
        · cases H
  | .Sfor s1 e s2 s3, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_err ce s1 hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_if_err hs.2.1 H
        · rcases bind_err H with H | ⟨_, _, _, _, H⟩
          · exact transl_stmt_err ce s2 hs.2.2.1 H
          · rcases bind_err H with H | ⟨_, _, _, _, H⟩
            · exact transl_stmt_err ce s3 hs.2.2.2 H
            · split at H <;> cases H
  | .Sswitch e ls, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_expression_err hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_lblstmt_err ce ls hs.2 H
        · cases H
  | .Slabel _ s1, _, _, hs, H => by
      simp only [transl_stmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_err ce s1 hs H
      · cases H

theorem transl_lblstmt_err (ce : Ctypes.composite_env) :
    ∀ (ls : Csyntax.labeled_statements) {g : generator} {m : errmsg}, SrcLS ls →
      transl_lblstmt ce ls g = .Err m → BfErr ce m
  | .LSnil, _, _, _, H => by cases H
  | .LScons _ s rest, _, _, hs, H => by
      simp only [transl_lblstmt] at H
      rcases bind_err H with H | ⟨_, _, _, _, H⟩
      · exact transl_stmt_err ce s hs.1 H
      · rcases bind_err H with H | ⟨_, _, _, _, H⟩
        · exact transl_lblstmt_err ce rest hs.2 H
        · cases H
end

omit c64 c32 in
/-- A failing `transf_globdefs` whose variable translation cannot fail has a
failing function. -/
theorem transf_globdefs_error {A B V W : Type} (tfun : ident → A → res B)
    (tvar : ident → V → res W) (hv : ∀ i v, ∃ tv, tvar i v = .OK tv) :
    ∀ (defs : List (ident × globdef A V)) (m : errmsg),
      transf_globdefs tfun tvar defs = .Error m →
      ∃ i f m', (i, Gfun f) ∈ defs ∧ tfun i f = .Error m'
  | [], _, h => by cases h
  | (i, .Gfun f) :: rest, m, h => by
      simp only [transf_globdefs] at h
      split at h
      · exact ⟨i, f, _, List.mem_cons_self, by assumption⟩
      · split at h
        · obtain ⟨j, g, m', hm, hj⟩ := transf_globdefs_error tfun tvar hv rest _ (by assumption)
          exact ⟨j, g, m', List.mem_cons_of_mem _ hm, hj⟩
        · cases h
  | (i, .Gvar v) :: rest, m, h => by
      obtain ⟨tv, htv⟩ := hv i v.gvar_info
      simp only [transf_globdefs, transf_globvar, htv] at h
      split at h
      · obtain ⟨j, g, m', hm, hj⟩ := transf_globdefs_error tfun tvar hv rest _ (by assumption)
        exact ⟨j, g, m', List.mem_cons_of_mem _ hm, hj⟩
      · cases h

/-- §7.3 (SimplExpr): under `SourceForm`, every SimplExpr error comes from a
function whose translation fails in `is_bitfield_access`; the `Eloc`,
`Eparen` and non-numeric `Eval` branches are unreachable. -/
theorem simplExpr_error_bitfield {ctx : FreshIdentContext} {p : Csyntax.program} {m : errmsg}
    (hs : SourceForm p) (H : SimplExpr.transl_program ctx p = .Error m) :
    ∃ i f m', (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs ∧
      transl_function ctx p.prog_comp_env f = .Error m' ∧ BfErr p.prog_comp_env m' := by
  unfold SimplExpr.transl_program at H
  split at H
  · rename_i m0 h0
    unfold transform_partial_program transform_partial_program2 at h0
    split at h0
    · rename_i m1 h1
      obtain ⟨i, fd, m', hm, hfd⟩ := transf_globdefs_error _ _ (fun _ v => ⟨v, rfl⟩) _ _ h1
      cases fd with
      | External _ _ _ _ => simp only [SimplExpr.transl_fundef] at hfd; cases hfd
      | Internal f =>
          simp only [SimplExpr.transl_fundef] at hfd
          split at hfd
          · cases hfd
          · rename_i m2 hf
            refine ⟨i, f, m2, hm, hf, ?_⟩
            unfold transl_function at hf
            split at hf
            · rename_i m3 hb
              cases hf
              exact transl_stmt_err _ f.fn_body (hs i f hm) hb
            · cases hf
    · cases h0
  · cases H

end

/-! ## External signatures (Cshmgen) -/

/-- SimplExpr's definitions are its source's, function by function. -/
theorem simplExpr_defs
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {ctx : FreshIdentContext} {p : Csyntax.program} {p1 : Clight.program}
    (H : SimplExpr.transl_program ctx p = .OK p1) :
    ∃ defs, transf_globdefs (fun _ f => transl_fundef ctx p.prog_comp_env f)
        (fun _ v => (.OK v : res Ctypes.type)) p.prog_defs = .OK defs ∧
      p1.prog_defs = defs ∧ p1.prog_comp_env = p.prog_comp_env := by
  unfold SimplExpr.transl_program at H
  split at H
  · cases H
  · rename_i q hq
    cases H
    unfold transform_partial_program transform_partial_program2 at hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq
      exact ⟨defs, hdefs, rfl, rfl⟩

theorem simplLocals_defs {cfg : CompCert4Lean.Config.CompilerConfig} {p1 p2 : Clight.program}
    (H : SimplLocals.transf_program cfg p1 = .OK p2) :
    ∃ defs, transf_globdefs (fun _ f => SimplLocals.transf_fundef cfg f)
        (fun _ v => (.OK v : res Ctypes.type)) p1.prog_defs = .OK defs ∧
      p2.prog_defs = defs ∧ p2.prog_comp_env = p1.prog_comp_env := by
  unfold SimplLocals.transf_program at H
  split at H
  · cases H
  · rename_i q hq
    cases H
    unfold transform_partial_program transform_partial_program2 at hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq
      exact ⟨defs, hdefs, rfl, rfl⟩

theorem simplExpr_external
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {ctx : FreshIdentContext} {p : Csyntax.program} {p1 : Clight.program}
    (H : SimplExpr.transl_program ctx p = .OK p1) {i ef args res cc}
    (hm : (i, Gfun (Ctypes.fundef.External ef args res cc)) ∈ p1.prog_defs) :
    (i, Gfun (Ctypes.fundef.External ef args res cc)) ∈ p.prog_defs := by
  obtain ⟨defs, hdefs, he, _⟩ := simplExpr_defs H
  rw [he] at hm
  obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
  cases fd with
  | External _ _ _ _ => simp only [SimplExpr.transl_fundef] at hfd; cases hfd; exact hin
  | Internal f =>
      simp only [SimplExpr.transl_fundef] at hfd
      split at hfd <;> cases hfd

theorem simplLocals_external {cfg : CompCert4Lean.Config.CompilerConfig} {p1 p2 : Clight.program}
    (H : SimplLocals.transf_program cfg p1 = .OK p2) {i ef args res cc}
    (hm : (i, Gfun (Ctypes.fundef.External ef args res cc)) ∈ p2.prog_defs) :
    (i, Gfun (Ctypes.fundef.External ef args res cc)) ∈ p1.prog_defs := by
  obtain ⟨defs, hdefs, he, _⟩ := simplLocals_defs H
  rw [he] at hm
  obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
  cases fd with
  | External _ _ _ _ => simp only [SimplLocals.transf_fundef] at hfd; cases hfd; exact hin
  | Internal f =>
      simp only [SimplLocals.transf_fundef] at hfd
      split at hfd <;> cases hfd

/-- Every external declaration's `ef_sig` is the signature of its C type
(decidable on Csyntax). -/
def ExtSigs (p : Csyntax.program) : Prop :=
  ∀ i ef args res cc, (i, Gfun (Ctypes.fundef.External ef args res cc)) ∈ p.prog_defs →
    ef_sig ef = Ctypes.signature_of_type args res cc

/-- Executable check of `ExtSigs`. -/
def extSigsB (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | Gfun (Ctypes.fundef.External ef args res cc) =>
        decide (ef_sig ef = Ctypes.signature_of_type args res cc)
    | _ => true

theorem extSigsB_iff (p : Csyntax.program) : extSigsB p = true ↔ ExtSigs p := by
  unfold extSigsB ExtSigs
  simp only [List.all_eq_true]
  constructor
  · intro h i ef args res cc hm
    simpa using h _ hm
  · rintro h ⟨i, g⟩ hm
    match g, hm with
    | Gfun (Ctypes.fundef.External ef args res cc), hm => simpa using h i ef args res cc hm
    | Gfun (Ctypes.fundef.Internal _), _ => rfl
    | Gvar _, _ => rfl

theorem extSigsB_sound {p : Csyntax.program} (h : extSigsB p = true) : ExtSigs p :=
  (extSigsB_iff p).mp h

instance (p : Csyntax.program) : Decidable (ExtSigs p) :=
  decidable_of_iff _ (extSigsB_iff p)

/-- §7.3 (Cshmgen): under `ExtSigs`, the "wrong external signature" branch
is unreachable, so Cshmgen succeeds as soon as every internal function
translates. -/
theorem cshmgen_succeeds_of_functions
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {cfg : CompCert4Lean.Config.CompilerConfig} {ctx : FreshIdentContext}
    {p : Csyntax.program} {p1 p2 : Clight.program} (hx : ExtSigs p)
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (hf : ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p2.prog_defs →
      ∃ tf, Cshmgen.transl_function p2.prog_comp_env f = .OK tf) :
    ∃ p3, Cshmgen.transl_program p2 = .OK p3 := by
  obtain ⟨defs, hdefs⟩ := transf_globdefs_succeeds (Cshmgen.transl_fundef p2.prog_comp_env)
    Cshmgen.transl_globvar p2.prog_defs
    (fun i fd hm => by
      cases fd with
      | Internal f =>
          obtain ⟨tf, htf⟩ := hf i f hm
          exact ⟨_, by simp only [Cshmgen.transl_fundef, htf]; rfl⟩
      | External ef args res cc =>
          have hsig := hx i ef args res cc (simplExpr_external h1 (simplLocals_external h2 hm))
          cases hs : signature_eq (ef_sig ef) (Ctypes.signature_of_type args res cc) with
          | left _ => exact ⟨_, by simp only [Cshmgen.transl_fundef, hs]; rfl⟩
          | right hn => exact absurd hsig hn)
    (fun _ _ _ => ⟨(), rfl⟩)
  unfold Cshmgen.transl_program transform_partial_program2
  simp only [Ctypes.program_of_program, hdefs]
  exact ⟨_, rfl⟩

/-! ## Stack size (Cminorgen) -/

/-- Cminorgen's expression translation never fails. -/
theorem cminorgen_expr_ok (cenv : Cminorgen.compilenv) :
    ∀ e : Csharpminor.expr, ∃ te, Cminorgen.transl_expr cenv e = .OK te
  | .Evar _ => ⟨_, rfl⟩
  | .Eaddrof _ => ⟨_, rfl⟩
  | .Econst _ => ⟨_, rfl⟩
  | .Eunop _ e => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      exact ⟨_, by simp only [Cminorgen.transl_expr, h]; rfl⟩
  | .Ebinop _ e1 e2 => by
      obtain ⟨t1, h1⟩ := cminorgen_expr_ok cenv e1
      obtain ⟨t2, h2⟩ := cminorgen_expr_ok cenv e2
      exact ⟨_, by simp only [Cminorgen.transl_expr, h1, h2]; rfl⟩
  | .Eload _ e => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      exact ⟨_, by simp only [Cminorgen.transl_expr, h]; rfl⟩

theorem cminorgen_exprlist_ok (cenv : Cminorgen.compilenv) :
    ∀ el : List Csharpminor.expr, ∃ tl, Cminorgen.transl_exprlist cenv el = .OK tl
  | [] => ⟨_, rfl⟩
  | e :: el => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      obtain ⟨tl, hl⟩ := cminorgen_exprlist_ok cenv el
      exact ⟨_, by simp only [Cminorgen.transl_exprlist, h, hl]; rfl⟩

mutual
/-- Cminorgen's statement translation never fails. -/
theorem cminorgen_stmt_ok (cenv : Cminorgen.compilenv) :
    ∀ (s : Csharpminor.stmt) (xenv : Cminorgen.exit_env), ∃ ts,
      Cminorgen.transl_stmt cenv xenv s = .OK ts
  | .Sskip, _ => ⟨_, rfl⟩
  | .Sexit _, _ => ⟨_, rfl⟩
  | .Sgoto _, _ => ⟨_, rfl⟩
  | .Sreturn none, _ => ⟨_, rfl⟩
  | .Sreturn (some e), _ => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h]; rfl⟩
  | .Sset _ e, _ => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h]; rfl⟩
  | .Sstore _ e1 e2, _ => by
      obtain ⟨t1, h1⟩ := cminorgen_expr_ok cenv e1
      obtain ⟨t2, h2⟩ := cminorgen_expr_ok cenv e2
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h1, h2]; rfl⟩
  | .Scall _ _ e el, _ => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      obtain ⟨tl, hl⟩ := cminorgen_exprlist_ok cenv el
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h, hl]; rfl⟩
  | .Sbuiltin _ _ el, _ => by
      obtain ⟨tl, hl⟩ := cminorgen_exprlist_ok cenv el
      exact ⟨_, by simp only [Cminorgen.transl_stmt, hl]; rfl⟩
  | .Sseq s1 s2, xenv => by
      obtain ⟨t1, h1⟩ := cminorgen_stmt_ok cenv s1 xenv
      obtain ⟨t2, h2⟩ := cminorgen_stmt_ok cenv s2 xenv
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h1, h2]; rfl⟩
  | .Sifthenelse e s1 s2, xenv => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      obtain ⟨t1, h1⟩ := cminorgen_stmt_ok cenv s1 xenv
      obtain ⟨t2, h2⟩ := cminorgen_stmt_ok cenv s2 xenv
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h, h1, h2]; rfl⟩
  | .Sloop s, xenv => by
      obtain ⟨t, h⟩ := cminorgen_stmt_ok cenv s xenv
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h]; rfl⟩
  | .Sblock s, xenv => by
      obtain ⟨t, h⟩ := cminorgen_stmt_ok cenv s (true :: xenv)
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h]; rfl⟩
  | .Slabel _ s, xenv => by
      obtain ⟨t, h⟩ := cminorgen_stmt_ok cenv s xenv
      exact ⟨_, by simp only [Cminorgen.transl_stmt, h]; rfl⟩
  | .Sswitch _ e ls, xenv => by
      obtain ⟨t, h⟩ := cminorgen_expr_ok cenv e
      obtain ⟨tl, hl⟩ := cminorgen_lblstmt_ok cenv ls (Cminorgen.switch_env ls xenv) _
      exact ⟨tl, by simp only [Cminorgen.transl_stmt, h]; exact hl⟩

theorem cminorgen_lblstmt_ok (cenv : Cminorgen.compilenv) :
    ∀ (ls : Csharpminor.lbl_stmt) (xenv : Cminorgen.exit_env) (body : Backend.Cminor.stmt),
      ∃ ts, Cminorgen.transl_lblstmt cenv xenv ls body = .OK ts
  | .LSnil, _, _ => ⟨_, rfl⟩
  | .LScons _ s rest, xenv, body => by
      obtain ⟨t, h⟩ := cminorgen_stmt_ok cenv s xenv
      obtain ⟨tl, hl⟩ := cminorgen_lblstmt_ok cenv rest xenv.tail (.Sseq (.Sblock body) t)
      exact ⟨tl, by simp only [Cminorgen.transl_lblstmt, h]; exact hl⟩
end

/-- The stack bytes a variable of size `sz` can take: its size and at most 7
bytes of alignment padding. -/
def slot (sz : Z) : Int := 7 + max 0 (intOfZ sz)

/-- Upper bound on Cminorgen's frame for the variables `l`. -/
def stackBound (l : List (ident × Z)) : Int := (l.map fun v => slot v.2).sum

private theorem intOfZ_add (a b : Z) : intOfZ (ZArith.BinInt.Z.add a b) = intOfZ a + intOfZ b := by
  simp [ZArith.BinInt.Z.add, intOfZ_zOfInt]

private theorem intOfZ_max0 (a : Z) : intOfZ (ZArith.BinInt.Z.max .Z0 a) = max 0 (intOfZ a) := by
  unfold ZArith.BinInt.Z.max
  have h0 : intOfZ .Z0 = 0 := rfl
  split <;> rename_i h <;> rw [h0] at h <;> omega

theorem align_upper (x y : Z) (hy : 0 < intOfZ y) :
    intOfZ (CompCert4Lean.Lib.Coqlib.align x y) ≤ intOfZ x + intOfZ y - 1 := by
  unfold CompCert4Lean.Lib.Coqlib.align
  let a : Z := ZArith.BinInt.Z.sub (ZArith.BinInt.Z.add x y) (Zpos xH)
  have hdiv := CompCert4Lean.Lib.Coqlib.Z_div_mod_eq a y hy
  have hmod := ZArith.Zdiv.Z_mod_lt a y hy
  change 0 ≤ intOfZ (ZArith.BinInt.Z.modulo a y) ∧
    intOfZ (ZArith.BinInt.Z.modulo a y) < intOfZ y at hmod
  have hdiv' := congrArg intOfZ hdiv
  simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.mul, intOfZ_zOfInt] at hdiv'
  have hbase : intOfZ a = intOfZ x + intOfZ y - 1 := by
    dsimp [a]
    unfold ZArith.BinInt.Z.sub ZArith.BinInt.Z.add
    simp only [intOfZ_zOfInt]
    rfl
  rw [hbase] at hdiv'
  change intOfZ (ZArith.BinInt.Z.mul (ZArith.BinInt.Z.div a y) y) ≤ _
  have hprod : intOfZ (ZArith.BinInt.Z.mul (ZArith.BinInt.Z.div a y) y) =
      intOfZ (ZArith.BinInt.Z.div a y) * intOfZ y := by
    change intOfZ (zOfInt (intOfZ (ZArith.BinInt.Z.div a y) * intOfZ y)) = _
    rw [intOfZ_zOfInt]
  rw [hprod, Int.mul_comm]
  omega

theorem block_alignment_range (sz : Z) :
    0 < intOfZ (Cminorgen.block_alignment sz) ∧ intOfZ (Cminorgen.block_alignment sz) ≤ 8 := by
  unfold Cminorgen.block_alignment
  repeat' split
  all_goals decide

theorem assign_variables_bound :
    ∀ (vars : List (ident × Z)) (c : Cminorgen.compilenv) (st : Z),
      intOfZ (Cminorgen.assign_variables (c, st) vars).2 ≤ intOfZ st + stackBound vars
  | [], c, st => by simp [Cminorgen.assign_variables, stackBound]
  | (id, sz) :: rest, c, st => by
      have ih := assign_variables_bound rest (CompCert4Lean.Lib.Maps.PTree.set id
        (CompCert4Lean.Lib.Coqlib.align st (Cminorgen.block_alignment sz)) c)
        (ZArith.BinInt.Z.add (CompCert4Lean.Lib.Coqlib.align st (Cminorgen.block_alignment sz))
          (ZArith.BinInt.Z.max .Z0 sz))
      have ha := align_upper st (Cminorgen.block_alignment sz) (block_alignment_range sz).1
      have hb := (block_alignment_range sz).2
      have hstep : Cminorgen.assign_variables (c, st) ((id, sz) :: rest) =
          Cminorgen.assign_variables (CompCert4Lean.Lib.Maps.PTree.set id
            (CompCert4Lean.Lib.Coqlib.align st (Cminorgen.block_alignment sz)) c,
            ZArith.BinInt.Z.add (CompCert4Lean.Lib.Coqlib.align st (Cminorgen.block_alignment sz))
              (ZArith.BinInt.Z.max .Z0 sz)) rest := rfl
      rw [hstep]
      rw [intOfZ_add, intOfZ_max0] at ih
      simp only [stackBound, List.map_cons, List.sum_cons, slot] at ih ⊢
      omega

open CompCert4Lean.Foundation.Ordered.Rocq.Coq.Sorting.Permutation in
theorem stackBound_perm {l l' : List (ident × Z)} (h : Permutation l l') :
    stackBound l = stackBound l' := by
  induction h with
  | perm_nil => rfl
  | perm_skip x _ ih => simp only [stackBound, List.map_cons, List.sum_cons] at ih ⊢; omega
  | perm_swap x y l => simp only [stackBound, List.map_cons, List.sum_cons]; omega
  | perm_trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Cminorgen accepts every function whose variables fit the bound. -/
theorem cminorgen_function_ok {f : Csharpminor.function}
    (h : stackBound f.fn_vars ≤ intOfZ CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned) :
    ∃ tf, Cminorgen.transl_function f = .OK tf := by
  have hb := assign_variables_bound (Cminorgen.VarSort.sort f.fn_vars)
    (CompCert4Lean.Lib.Maps.PTree.empty Z) .Z0
  rw [← stackBound_perm (Cminorgen.VarSort.Permuted_sort_proof f.fn_vars)] at hb
  have h0 : intOfZ .Z0 = 0 := rfl
  rw [h0] at hb
  unfold Cminorgen.transl_function Cminorgen.build_compilenv
  generalize Cminorgen.assign_variables (CompCert4Lean.Lib.Maps.PTree.empty Z, .Z0)
    (Cminorgen.VarSort.sort f.fn_vars) = r at hb ⊢
  obtain ⟨cenv, st⟩ := r
  dsimp only at hb ⊢
  cases hz : CompCert4Lean.Lib.Coqlib.zle st CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned with
  | left _ =>
      obtain ⟨tb, htb⟩ := cminorgen_stmt_ok cenv f.fn_body []
      exact ⟨_, by simp only [Cminorgen.transl_funbody, htb]; rfl⟩
  | right hgt =>
      change intOfZ _ < intOfZ st at hgt
      omega

/-- Upper bound on the frame of a C function with variables `l` (sizes from
the composite environment). -/
def stackBoundC (ce : Ctypes.composite_env) (l : List (ident × Ctypes.type)) : Int :=
  (l.map fun v => slot (Ctypes.sizeof ce v.2)).sum

/-- For every internal function, the padded sizes of all parameters and
locals fit in `Ptrofs.max_unsigned` (decidable on Csyntax). Sufficient:
SimplLocals only removes variables. -/
def StackFits (p : Csyntax.program) : Prop :=
  ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    stackBoundC p.prog_comp_env (f.fn_params ++ f.fn_vars) ≤
      intOfZ CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned

/-- Executable check of `StackFits`. -/
def stackFitsB (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | Gfun (Ctypes.fundef.Internal f) =>
        decide (stackBoundC p.prog_comp_env (f.fn_params ++ f.fn_vars) ≤
          intOfZ CompCert4Lean.Lib.Integers.Ptrofs.max_unsigned)
    | _ => true

theorem stackFitsB_iff (p : Csyntax.program) : stackFitsB p = true ↔ StackFits p := by
  unfold stackFitsB StackFits
  simp only [List.all_eq_true]
  constructor
  · intro h i f hm
    simpa using h _ hm
  · rintro h ⟨i, g⟩ hm
    match g, hm with
    | Gfun (Ctypes.fundef.Internal f), hm => simpa using h i f hm
    | Gfun (Ctypes.fundef.External _ _ _ _), _ => rfl
    | Gvar _, _ => rfl

theorem stackFitsB_sound {p : Csyntax.program} (h : stackFitsB p = true) : StackFits p :=
  (stackFitsB_iff p).mp h

instance (p : Csyntax.program) : Decidable (StackFits p) :=
  decidable_of_iff _ (stackFitsB_iff p)

theorem stackBoundC_filter (ce : Ctypes.composite_env) (q : ident × Ctypes.type → Bool) :
    ∀ l : List (ident × Ctypes.type), stackBoundC ce (l.filter q) ≤ stackBoundC ce l
  | [] => by simp [stackBoundC]
  | v :: l => by
      have ih := stackBoundC_filter ce q l
      have hv : 0 ≤ slot (Ctypes.sizeof ce v.2) := by unfold slot; omega
      simp only [stackBoundC, List.filter_cons] at ih ⊢
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem stackBound_mmap (ce : Ctypes.composite_env) :
    ∀ (l : List (ident × Ctypes.type)) (tl : List (ident × Z)),
      mmap (Cshmgen.transl_var ce) l = .OK tl → stackBound tl = stackBoundC ce l
  | [], tl, h => by cases h; rfl
  | v :: l, tl, h => by
      simp only [mmap] at h
      split at h
      · cases h
      · rename_i v' hv
        split at h
        · cases h
        · rename_i tl' htl
          cases h
          have ih := stackBound_mmap ce l tl' htl
          unfold Cshmgen.transl_var Cshmgen.sizeof at hv
          by_cases hc : Ctypes.complete_type ce v.2 = true
          · simp only [hc, ↓reduceIte] at hv
            cases hv
            simp only [stackBound, stackBoundC, List.map_cons, List.sum_cons] at ih ⊢
            omega
          · simp only [hc] at hv
            cases hv

/-- §7.3 (Cminorgen): under `StackFits`, the stack-size branch is
unreachable and Cminorgen succeeds on the frontend's output. -/
theorem cminorgen_succeeds
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {cfg : CompCert4Lean.Config.CompilerConfig} {ctx : FreshIdentContext}
    {p : Csyntax.program} {p1 p2 : Clight.program} {p3 : Csharpminor.program}
    (hs : StackFits p)
    (h1 : SimplExpr.transl_program ctx p = .OK p1) (h2 : SimplLocals.transf_program cfg p1 = .OK p2)
    (h3 : Cshmgen.transl_program p2 = .OK p3) :
    ∃ p4, Cminorgen.transl_program p3 = .OK p4 := by
  have hint1 := simplExpr_internal h1
  obtain ⟨defs2, hdefs2, he2, hce2⟩ := simplLocals_defs h2
  obtain ⟨_, _, _, hce1⟩ := simplExpr_defs h1
  have hfun : ∀ i f3, (i, Gfun (CompCert4Lean.Common.AST.fundef.Internal f3)) ∈ p3.prog_defs →
      ∃ tf, Cminorgen.transl_function f3 = .OK tf := by
    intro i f3 hm
    unfold Cshmgen.transl_program transform_partial_program2 at h3
    split at h3
    · cases h3
    · rename_i defs3 hdefs3
      cases h3
      obtain ⟨fd2, hin2, hfd2⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs3 i _ hm
      cases fd2 with
      | External ef args res cc =>
          simp only [Cshmgen.transl_fundef] at hfd2
          split at hfd2 <;> cases hfd2
      | Internal f2 =>
          simp only [Cshmgen.transl_fundef] at hfd2
          split at hfd2
          · cases hfd2
          · rename_i f3' hf3
            cases hfd2
            change (i, Gfun (Ctypes.fundef.Internal f2)) ∈ p2.prog_defs at hin2
            rw [he2] at hin2
            obtain ⟨fd1, hin1, hfd1⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs2 i _ hin2
            cases fd1 with
            | External _ _ _ _ => simp only [SimplLocals.transf_fundef] at hfd1; cases hfd1
            | Internal f1 =>
                simp only [SimplLocals.transf_fundef] at hfd1
                split at hfd1
                · cases hfd1
                · rename_i f2' hf2
                  cases hfd1
                  obtain ⟨f0, hin0, hf1⟩ := hint1 i f1 hin1
                  obtain ⟨_, _, hp1, hv1⟩ := transl_function_fresh hf1
                  have hb0 := hs i f0 hin0
                  apply cminorgen_function_ok
                  unfold Cshmgen.transl_function at hf3
                  split at hf3
                  · cases hf3
                  · split at hf3
                    · cases hf3
                    · rename_i tvars htv
                      cases hf3
                      dsimp only
                      rw [stackBound_mmap _ _ _ htv]
                      unfold SimplLocals.transf_function at hf2
                      split at hf2
                      · dsimp only at hf2
                        split at hf2
                        · cases hf2
                        · cases hf2
                          dsimp only
                          rw [hce2, hce1]
                          refine Int.le_trans (stackBoundC_filter _ _ _) ?_
                          rw [hp1, hv1]
                          exact hb0
                      · cases hf2
  obtain ⟨defs, hdefs⟩ := transf_globdefs_succeeds
    (fun _ fd => Cminorgen.transl_fundef fd) (fun _ v => (.OK v : res Unit)) p3.prog_defs
    (fun i fd hm => by
      cases fd with
      | Internal f3 =>
          obtain ⟨tf, htf⟩ := hfun i f3 hm
          exact ⟨_, by simp only [Cminorgen.transl_fundef, transf_partial_fundef, htf]; rfl⟩
      | External ef => exact ⟨_, rfl⟩)
    (fun _ _ _ => ⟨_, rfl⟩)
  unfold Cminorgen.transl_program transform_partial_program transform_partial_program2
  simp only [hdefs]
  exact ⟨_, rfl⟩

end CompCert4Lean.Cfrontend.FrontendForms
