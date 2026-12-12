import CompCert4Lean.Cfrontend.SimplLocalsReady
import CompCert4Lean.Cfrontend.CsyntaxTy

/-!
# SimplExpr establishes `ClFunReady`

`cxFunReady` is an executable check on CompCert C functions: `break` only
occurs inside a loop or switch and `continue` only inside a loop, `return e`
only occurs in functions with a result, and labels are distinct and defined.

SimplExpr assigns only temporaries it generates (`gensym`), which end up in
the function's temporaries, and the statements it builds for expressions
have no exits, returns, labels or gotos. Loops become `Sloop` and the exit
test `break`s out of it. It copies labels and gotos.
`transl_program_ready` proves that every function of the output is
`ClFunReady` when every function of the input passes `cxFunReady`.
-/

namespace CompCert4Lean.Cfrontend.SimplExprReady

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.SimplExpr
open CompCert4Lean.Cfrontend.CsyntaxOk (cexpr cexprlist bind_inv pure_inv ret_inv finish_inv)
open CompCert4Lean.Cfrontend.CsyntaxTy (Sub Sub.refl gensym_inv temp_for_sd_cases bfa_sub)
open CompCert4Lean.Cfrontend.CshmgenReady (TV ClReady ClLReady clLabels clLGotos clLLabels
  clGotos ClFunReady)

abbrev CStmt := Clight.statement

/-! ## The CompCert C check -/

mutual
  /-- `break` only when `b`, `continue` only when `c`, `return e` only when `r`. -/
  def cxReady (r : Bool) : Bool → Bool → Csyntax.statement → Bool
    | _, _, .Sskip | _, _, .Sdo _ | _, _, .Sreturn none | _, _, .Sgoto _ => true
    | b, c, .Ssequence s1 s2 | b, c, .Sifthenelse _ s1 s2 => cxReady r b c s1 && cxReady r b c s2
    | _, _, .Swhile _ s | _, _, .Sdowhile _ s => cxReady r true true s
    | b, c, .Sfor s1 _ s3 s4 => cxReady r b c s1 && cxReady r true c s3 && cxReady r true true s4
    | b, _, .Sbreak => b
    | _, c, .Scontinue => c
    | _, _, .Sreturn (some _) => r
    | _, c, .Sswitch _ ls => cxLReady r c ls
    | b, c, .Slabel _ s => cxReady r b c s

  def cxLReady (r : Bool) : Bool → Csyntax.labeled_statements → Bool
    | _, .LSnil => true
    | c, .LScons _ s ls => cxReady r true c s && cxLReady r c ls
end

mutual
  def cxLabels : Csyntax.statement → List ident
    | .Ssequence s1 s2 | .Sifthenelse _ s1 s2 => cxLabels s1 ++ cxLabels s2
    | .Swhile _ s | .Sdowhile _ s => cxLabels s
    | .Sfor s1 _ s3 s4 => cxLabels s1 ++ (cxLabels s4 ++ cxLabels s3)
    | .Sswitch _ ls => cxLLabels ls
    | .Slabel l s => l :: cxLabels s
    | _ => []

  def cxLLabels : Csyntax.labeled_statements → List ident
    | .LSnil => []
    | .LScons _ s ls => cxLabels s ++ cxLLabels ls
end

mutual
  def cxGotos : Csyntax.statement → List ident
    | .Ssequence s1 s2 | .Sifthenelse _ s1 s2 => cxGotos s1 ++ cxGotos s2
    | .Swhile _ s | .Sdowhile _ s | .Slabel _ s => cxGotos s
    | .Sfor s1 _ s3 s4 => cxGotos s1 ++ (cxGotos s4 ++ cxGotos s3)
    | .Sswitch _ ls => cxLGotos ls
    | .Sgoto l => [l]
    | _ => []

  def cxLGotos : Csyntax.labeled_statements → List ident
    | .LSnil => []
    | .LScons _ s ls => cxGotos s ++ cxLGotos ls
end

/-- The check on a CompCert C function. -/
def cxFunReady (f : Csyntax.function) : Bool :=
  cxReady (decide (Ctypes.rettype_of_type f.fn_return ≠ Xvoid)) false false f.fn_body &&
    decide (cxLabels f.fn_body).Nodup &&
    (cxGotos f.fn_body).all (fun l => decide (l ∈ cxLabels f.fn_body))

/-- The check on a CompCert C program. -/
def cxProgramReady (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => cxFunReady f
    | _ => true

theorem cxProgramReady_sound {p : Csyntax.program} (h : cxProgramReady p = true) :
    ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs → cxFunReady f = true :=
  fun _ _ hm => List.all_eq_true.mp h _ hm

/-! ## Statements without control -/

section Flat

variable {W : ident → Bool} {R : Prop} {b c : Bool}

/-- `s` has temporaries passing `W` and no exits, returns, labels or gotos
beyond what `b` and `c` allow. -/
def Q (W : ident → Bool) (R : Prop) (b c : Bool) (s : CStmt) : Prop :=
  ClReady W R b c s ∧ clLabels s = [] ∧ clGotos s = []

def FlatS (W : ident → Bool) (s : CStmt) : Prop := ∀ R b c, Q W R b c s

def FlatL (W : ident → Bool) (sl : List CStmt) : Prop := ∀ s ∈ sl, FlatS W s

theorem FlatL_nil : FlatL W [] := fun _ h => nomatch h

theorem FlatL_append {sl1 sl2} (h1 : FlatL W sl1) (h2 : FlatL W sl2) : FlatL W (sl1 ++ sl2) :=
  fun s hs => (List.mem_append.mp hs).elim (h1 s) (h2 s)

theorem FlatL_cons {s sl} (h : FlatS W s) (hl : FlatL W sl) : FlatL W (s :: sl) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun e => e ▸ h) (hl x)

theorem FlatL_single {s} (h : FlatS W s) : FlatL W [s] := FlatL_cons h FlatL_nil

theorem skip_flat : FlatS W .Sskip := fun _ _ _ => ⟨trivial, rfl, rfl⟩

theorem sset_flat {x a} (hx : W x = true) (ha : TV W a) : FlatS W (.Sset x a) :=
  fun _ _ _ => ⟨⟨hx, ha⟩, rfl, rfl⟩

theorem sassign_flat {l a} (hl : TV W l) (ha : TV W a) : FlatS W (.Sassign l a) :=
  fun _ _ _ => ⟨⟨hl, ha⟩, rfl, rfl⟩

theorem scall_flat {o a al} (ho : ∀ id, o = some id → W id = true) (ha : TV W a)
    (hal : ∀ e ∈ al, TV W e) : FlatS W (.Scall o a al) := by
  refine fun _ _ _ => ⟨?_, rfl, rfl⟩
  simp only [ClReady]
  exact ⟨ho, ha, hal⟩

theorem sbuiltin_flat {o ef tys al} (ho : ∀ id, o = some id → W id = true)
    (hal : ∀ e ∈ al, TV W e) : FlatS W (.Sbuiltin o ef tys al) := by
  refine fun _ _ _ => ⟨?_, rfl, rfl⟩
  simp only [ClReady]
  exact ⟨ho, hal⟩

theorem seq_Q {s1 s2} (h1 : Q W R b c s1) (h2 : Q W R b c s2) : Q W R b c (.Ssequence s1 s2) :=
  ⟨⟨h1.1, h2.1⟩, by simp [clLabels, h1.2.1, h2.2.1], by simp [clGotos, h1.2.2, h2.2.2]⟩

theorem makeseq_rec_Q : ∀ (s : CStmt) (sl : List CStmt), Q W R b c s →
    (∀ x ∈ sl, Q W R b c x) → Q W R b c (makeseq_rec s sl)
  | _, [], h, _ => h
  | _, x :: rest, h, hl =>
      makeseq_rec_Q _ rest (seq_Q h (hl x List.mem_cons_self))
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem makeseq_Q {sl : List CStmt} (h : ∀ x ∈ sl, Q W R b c x) : Q W R b c (makeseq sl) :=
  makeseq_rec_Q _ _ (skip_flat R b c) h

theorem makeseq_flat {sl : List CStmt} (h : FlatL W sl) : FlatS W (makeseq sl) :=
  fun R b c => makeseq_Q fun x hx => h x hx R b c

section
variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem makeif_Q {a s1 s2} (ha : TV W a) (h1 : Q W R b c s1) (h2 : Q W R b c s2) :
    Q W R b c (makeif a s1 s2) := by
  unfold makeif
  repeat' split
  all_goals first
    | exact h1
    | exact h2
    | exact ⟨⟨ha, h1.1, h2.1⟩, by simp [clLabels, h1.2.1, h2.2.1],
        by simp [clGotos, h1.2.2, h2.2.2]⟩

theorem makeif_flat {a s1 s2} (ha : TV W a) (h1 : FlatS W s1) (h2 : FlatS W s2) :
    FlatS W (makeif a s1 s2) := fun R b c => makeif_Q ha (h1 R b c) (h2 R b c)

end

end Flat

/-! ## Expressions -/

/-- Every temporary of the trail passes `W`. -/
def TrailIn (W : ident → Bool) (g : generator) : Prop := ∀ p ∈ g.gen_trail, W p.1 = true

theorem TrailIn.mono {W g g'} (h : TrailIn W g') (s : Sub g g') : TrailIn W g :=
  fun p hp => h p (s.1 p hp)

def SdIn (W : ident → Bool) : set_destination → Prop
  | .SDbase _ _ t => W t = true
  | .SDcons _ _ t sd => W t = true ∧ SdIn W sd

def DstIn (W : ident → Bool) : destination → Prop
  | .For_set sd => SdIn W sd
  | _ => True

section Exprs

variable {W : ident → Bool}

open SimplLocalsTy (exprVars)

theorem sd_temp_in {sd} (h : SdIn W sd) : W (sd_temp sd) = true := by
  cases sd with
  | SDbase => exact h
  | SDcons => exact h.1

theorem do_set_flat : ∀ (sd : set_destination) (a : Clight.expr), SdIn W sd → TV W a →
    FlatL W (do_set sd a)
  | .SDbase _ _ _, _, h, ha => FlatL_single (sset_flat h ha)
  | .SDcons _ ty t sd, _, h, ha =>
      FlatL_cons (sset_flat h.1 ha) (do_set_flat sd (.Etempvar t ty) h.2 h.1)

theorem finish_flat {dst sl a} (hs : FlatL W sl) (ha : TV W a) (hd : DstIn W dst) :
    FlatL W (finish dst sl a).1 := by
  cases dst with
  | For_val | For_effects => exact hs
  | For_set sd => exact FlatL_append hs (do_set_flat sd a hd ha)

theorem deref'_tv {a ty} (h : TV W a) : TV W (Ederef' a ty) := by
  unfold Ederef'; split
  · split
    · exact h
    · exact h
  · exact h

theorem addrof'_tv {a ty} (h : TV W a) : TV W (Eaddrof' a ty) := by
  unfold Eaddrof'; split
  · split
    · exact h
    · exact h
  · exact h

theorem incr_tv {id a ty} (h : TV W a) : TV W (transl_incrdecr id a ty) := by
  unfold transl_incrdecr; split <;> simpa [TV, exprVars] using h

theorem assign_value_tv {bf r} (h : TV W r) : TV W (make_assign_value bf r) := by
  unfold make_assign_value; split
  · exact h
  · unfold make_normalize; dsimp only; split <;> simpa [TV, exprVars] using h

theorem make_set_flat {bf id l} (hid : W id = true) (hl : TV W l) :
    FlatS W (make_set bf id l) := by
  unfold make_set; split
  · exact sset_flat hid hl
  · exact sbuiltin_flat (fun _ h => by cases h; exact hid) (by simpa [TV, exprVars] using hl)

theorem make_assign_flat {bf l r} (hl : TV W l) (hr : TV W r) :
    FlatS W (make_assign bf l r) := by
  unfold make_assign; split
  · exact sassign_flat hl hr
  · refine sbuiltin_flat (fun _ h => nomatch h) ?_
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa [TV, exprVars] using hl
    · exact hr

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  {ce : Ctypes.composite_env}

theorem temp_ready {ty sd g g' t hb} (h : temp_for_sd ty sd g = .Res t g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → SdIn W sd → W t = true := by
  rcases temp_for_sd_cases ty sd with ⟨hc, _⟩ | hc <;> rw [hc] at h
  · obtain ⟨rfl, rfl⟩ := ret_inv h
    exact ⟨Sub.refl _, fun _ _ hs => sd_temp_in hs⟩
  · obtain ⟨h1, h2⟩ := gensym_inv h
    exact ⟨h1, fun _ hw _ => hw _ h2⟩

theorem valof_ready {ty a sl a' g g' hb} (h : transl_valof ce ty a g = .Res (sl, a') g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → TV W a → FlatL W sl ∧ TV W a' := by
  unfold transl_valof at h
  split at h
  · obtain ⟨t, g1, _, _, hg, h⟩ := bind_inv h
    obtain ⟨bf, g2, _, _, hbfa, h⟩ := bind_inv h
    obtain ⟨hv, rfl⟩ := pure_inv h
    cases hv
    obtain ⟨sg, hm⟩ := gensym_inv hg
    have sb := bfa_sub hbfa
    exact ⟨sg.trans sb, fun W hw ha =>
      ⟨FlatL_single (make_set_flat (hw _ (sb.1 _ hm)) ha), hw _ (sb.1 _ hm)⟩⟩
  · obtain ⟨hv, rfl⟩ := ret_inv h
    cases hv
    exact ⟨Sub.refl _, fun _ _ ha => ⟨FlatL_nil, ha⟩⟩

set_option hygiene false in
/-- A leaf: no statements, a result without temporaries. -/
local macro "leaf" : tactic => `(tactic| (
  obtain ⟨hv, rfl⟩ := ret_inv h
  obtain ⟨rfl, rfl⟩ := finish_inv hv
  exact ⟨Sub.refl _, fun W _ hd => ⟨finish_flat FlatL_nil rfl hd, rfl⟩⟩))

set_option maxHeartbeats 4000000 in
mutual
theorem expr_ready (e : cexpr) (dst : destination) {g g' : generator} {sl a hb}
    (h : transl_expr ce dst e g = .Res (sl, a) g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → DstIn W dst → FlatL W sl ∧ TV W a := by
  cases e with
  | Eloc => cases h
  | Eparen => cases h
  | Evar x ty => leaf
  | Esizeof => leaf
  | Ealignof => leaf
  | Eval v ty =>
      cases v <;> simp only [transl_expr] at h <;> try cases h
      all_goals leaf
  | Ederef r ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ready r .For_val h1
      refine ⟨ih.1, fun W hw hd => ?_⟩
      have p := ih.2 W hw trivial
      exact ⟨finish_flat p.1 (deref'_tv p.2) hd, deref'_tv p.2⟩
  | Efield r f ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ready r .For_val h1
      refine ⟨ih.1, fun W hw hd => ?_⟩
      have p := ih.2 W hw trivial
      exact ⟨finish_flat p.1 p.2 hd, p.2⟩
  | Evalof l ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ready l .For_val h1
      have v2 := valof_ready h2
      refine ⟨ih.1.trans v2.1, fun W hw hd => ?_⟩
      have p := ih.2 W (hw.mono v2.1) trivial
      have q := v2.2 W hw p.2
      exact ⟨finish_flat (FlatL_append p.1 q.1) q.2 hd, q.2⟩
  | Eaddrof l ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ready l .For_val h1
      refine ⟨ih.1, fun W hw hd => ?_⟩
      have p := ih.2 W hw trivial
      exact ⟨finish_flat p.1 (addrof'_tv p.2) hd, addrof'_tv p.2⟩
  | Eunop op r ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih := expr_ready r .For_val h1
      refine ⟨ih.1, fun W hw hd => ?_⟩
      have p := ih.2 W hw trivial
      exact ⟨finish_flat p.1 p.2 hd, p.2⟩
  | Ebinop op r1 r2 ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      obtain ⟨rfl, rfl⟩ := finish_inv hv
      have ih1 := expr_ready r1 .For_val h1
      have ih2 := expr_ready r2 .For_val h2
      refine ⟨ih1.1.trans ih2.1, fun W hw hd => ?_⟩
      have p1 := ih1.2 W (hw.mono ih2.1) trivial
      have p2 := ih2.2 W hw trivial
      have ha : TV W (.Ebinop op a1 a2 ty) := by simp [TV, exprVars, p1.2, p2.2]
      exact ⟨finish_flat (FlatL_append p1.1 p2.1) ha hd, ha⟩
  | Ecast r ty =>
      cases dst with
      | For_effects => exact expr_ready r .For_effects h
      | For_val | For_set sd =>
          simp only [transl_expr] at h
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          have ih := expr_ready r .For_val h1
          refine ⟨ih.1, fun W hw hd => ?_⟩
          have p := ih.2 W hw trivial
          exact ⟨finish_flat p.1 p.2 hd, p.2⟩
  | Eseqand r1 r2 ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ready r1 .For_val h1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun W hw _ => ?_⟩
          have ht : W t = true := hw _ (ih2.1.1 _ hm)
          have p1 := ih1.2 W (hw.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 W hw ht
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            (sset_flat ht rfl))), ht⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans ih2.1, fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono ih2.1) trivial
          have p2 := ih2.2 W hw trivial
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            skip_flat)), rfl⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have st := temp_ready hg
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans (st.1.trans ih2.1), fun W hw hd => ?_⟩
          have ht : W t = true := st.2 W (hw.mono ih2.1) hd
          have p1 := ih1.2 W (hw.mono (st.1.trans ih2.1)) trivial
          have p2 := ih2.2 W hw ⟨ht, hd⟩
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            (makeseq_flat (do_set_flat sd _ hd rfl)))), rfl⟩
  | Eseqor r1 r2 ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ready r1 .For_val h1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans (sg.trans ih2.1), fun W hw _ => ?_⟩
          have ht : W t = true := hw _ (ih2.1.1 _ hm)
          have p1 := ih1.2 W (hw.mono (sg.trans ih2.1)) trivial
          have p2 := ih2.2 W hw ht
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (sset_flat ht rfl)
            (makeseq_flat p2.1))), ht⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans ih2.1, fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono ih2.1) trivial
          have p2 := ih2.2 W hw trivial
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 skip_flat
            (makeseq_flat p2.1))), rfl⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have st := temp_ready hg
          have ih2 := expr_ready r2 _ h2
          refine ⟨ih1.1.trans (st.1.trans ih2.1), fun W hw hd => ?_⟩
          have ht : W t = true := st.2 W (hw.mono ih2.1) hd
          have p1 := ih1.2 W (hw.mono (st.1.trans ih2.1)) trivial
          have p2 := ih2.2 W hw ⟨ht, hd⟩
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2
            (makeseq_flat (do_set_flat sd _ hd rfl)) (makeseq_flat p2.1))), rfl⟩
  | Econdition r1 r2 r3 ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := expr_ready r1 .For_val h1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          have ih2 := expr_ready r2 _ h2
          have ih3 := expr_ready r3 _ h3
          refine ⟨ih1.1.trans (sg.trans (ih2.1.trans ih3.1)), fun W hw _ => ?_⟩
          have ht : W t = true := hw _ (ih3.1.1 _ (ih2.1.1 _ hm))
          have p1 := ih1.2 W (hw.mono (sg.trans (ih2.1.trans ih3.1))) trivial
          have p2 := ih2.2 W (hw.mono ih3.1) ht
          have p3 := ih3.2 W hw ht
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            (makeseq_flat p3.1))), ht⟩
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ih2 := expr_ready r2 _ h2
          have ih3 := expr_ready r3 _ h3
          refine ⟨ih1.1.trans (ih2.1.trans ih3.1), fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono (ih2.1.trans ih3.1)) trivial
          have p2 := ih2.2 W (hw.mono ih3.1) trivial
          have p3 := ih3.2 W hw trivial
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            (makeseq_flat p3.1))), rfl⟩
      | For_set sd =>
          obtain ⟨t, g2, _, _, hg, h⟩ := bind_inv h
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h3, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have st := temp_ready hg
          have ih2 := expr_ready r2 _ h2
          have ih3 := expr_ready r3 _ h3
          refine ⟨ih1.1.trans (st.1.trans (ih2.1.trans ih3.1)), fun W hw hd => ?_⟩
          have ht : W t = true := st.2 W (hw.mono (ih2.1.trans ih3.1)) hd
          have p1 := ih1.2 W (hw.mono (st.1.trans (ih2.1.trans ih3.1))) trivial
          have p2 := ih2.2 W (hw.mono ih3.1) ⟨ht, hd⟩
          have p3 := ih3.2 W hw ⟨ht, hd⟩
          exact ⟨FlatL_append p1.1 (FlatL_single (makeif_flat p1.2 (makeseq_flat p2.1)
            (makeseq_flat p3.1))), rfl⟩
  | Eassign l r ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨bf, g3, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ready l .For_val h1
      have ih2 := expr_ready r .For_val h2
      have sb := bfa_sub hbfa
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans (ih2.1.trans sb), fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono (ih2.1.trans sb)) trivial
          have p2 := ih2.2 W (hw.mono sb) trivial
          exact ⟨FlatL_append (FlatL_append p1.1 p2.1)
            (FlatL_single (make_assign_flat p1.2 p2.2)), rfl⟩
      | For_val | For_set sd =>
          obtain ⟨t, g4, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (ih2.1.trans (sb.trans sg)), fun W hw hd => ?_⟩
          have ht : W t = true := hw _ hm
          have p1 := ih1.2 W (hw.mono (ih2.1.trans (sb.trans sg))) trivial
          have p2 := ih2.2 W (hw.mono (sb.trans sg)) trivial
          have hv := assign_value_tv (bf := bf) (show TV W (.Etempvar t (Csyntax.typeof l)) from ht)
          exact ⟨finish_flat (FlatL_append (FlatL_append p1.1 p2.1)
            (FlatL_cons (sset_flat ht p2.2) (FlatL_single (make_assign_flat p1.2 ht)))) hv hd,
            hv⟩
  | Eassignop op l r tyres ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨bf, g4, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ready l .For_val h1
      have ih2 := expr_ready r .For_val h2
      have v3 := valof_ready h3
      have sb := bfa_sub hbfa
      have hsub : Sub g1 g4 := ih2.1.trans (v3.1.trans sb)
      have hcore : ∀ W, TrailIn W g4 → FlatL W (sl1 ++ sl2 ++ sl3) ∧ TV W a1 ∧
          TV W (.Ebinop op a3 a2 tyres) := by
        intro W hw
        have p1 := ih1.2 W (hw.mono hsub) trivial
        have p2 := ih2.2 W (hw.mono (v3.1.trans sb)) trivial
        have p3 := v3.2 W (hw.mono sb) p1.2
        exact ⟨FlatL_append (FlatL_append p1.1 p2.1) p3.1, p1.2,
          by simp [TV, exprVars, p3.2, p2.2]⟩
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans hsub, fun W hw _ => ?_⟩
          obtain ⟨hs, ha1, hb⟩ := hcore W hw
          exact ⟨FlatL_append hs (FlatL_single (make_assign_flat ha1 hb)), rfl⟩
      | For_val | For_set sd =>
          obtain ⟨t, g5, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (hsub.trans sg), fun W hw hd => ?_⟩
          have ht : W t = true := hw _ hm
          obtain ⟨hs, ha1, hb⟩ := hcore W (hw.mono sg)
          have hv := assign_value_tv (bf := bf) (show TV W (.Etempvar t (Csyntax.typeof l)) from ht)
          exact ⟨finish_flat (FlatL_append hs
            (FlatL_cons (sset_flat ht hb) (FlatL_single (make_assign_flat ha1 ht)))) hv hd, hv⟩
  | Epostincr id l ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨bf, g2, _, _, hbfa, h⟩ := bind_inv h
      have ih1 := expr_ready l .For_val h1
      have sb := bfa_sub hbfa
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h2, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have v2 := valof_ready h2
          refine ⟨ih1.1.trans (sb.trans v2.1), fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono (sb.trans v2.1)) trivial
          have q := v2.2 W hw p1.2
          exact ⟨FlatL_append (FlatL_append p1.1 q.1)
            (FlatL_single (make_assign_flat p1.2 (incr_tv q.2))), rfl⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (sb.trans sg), fun W hw hd => ?_⟩
          have ht : W t = true := hw _ hm
          have p1 := ih1.2 W (hw.mono (sb.trans sg)) trivial
          exact ⟨finish_flat (FlatL_append p1.1 (FlatL_cons (make_set_flat ht p1.2)
            (FlatL_single (make_assign_flat p1.2
              (incr_tv (show TV W (.Etempvar t (Csyntax.typeof l)) from ht)))))) ht hd, ht⟩
  | Ecomma r1 r2 ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := expr_ready r1 .For_effects h1
      have ih2 := expr_ready r2 dst h2
      refine ⟨ih1.1.trans ih2.1, fun W hw hd => ?_⟩
      have p1 := ih1.2 W (hw.mono ih2.1) trivial
      have p2 := ih2.2 W hw hd
      exact ⟨FlatL_append p1.1 p2.1, p2.2⟩
  | Ecall r1 rl ty =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      have ih1 := expr_ready r1 .For_val h1
      have ih2 := exprlist_ready rl h2
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1.trans ih2.1, fun W hw _ => ?_⟩
          have p1 := ih1.2 W (hw.mono ih2.1) trivial
          have p2 := ih2.2 W hw
          exact ⟨FlatL_append (FlatL_append p1.1 p2.1)
            (FlatL_single (scall_flat (fun _ h => nomatch h) p1.2 p2.2)), rfl⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans (ih2.1.trans sg), fun W hw hd => ?_⟩
          have ht : W t = true := hw _ hm
          have p1 := ih1.2 W (hw.mono (ih2.1.trans sg)) trivial
          have p2 := ih2.2 W (hw.mono sg)
          exact ⟨finish_flat (FlatL_append (FlatL_append p1.1 p2.1)
            (FlatL_single (scall_flat (fun _ h => by cases h; exact ht) p1.2 p2.2))) ht hd, ht⟩
  | Ebuiltin ef tyargs rl ty =>
      simp only [transl_expr] at h
      obtain ⟨⟨sl1, al1⟩, g1, _, _, h1, h⟩ := bind_inv h
      have ih1 := exprlist_ready rl h1
      cases dst with
      | For_effects =>
          obtain ⟨hv, rfl⟩ := ret_inv h
          cases hv
          refine ⟨ih1.1, fun W hw _ => ?_⟩
          have p1 := ih1.2 W hw
          exact ⟨FlatL_append p1.1 (FlatL_single (sbuiltin_flat (fun _ h => nomatch h) p1.2)),
            rfl⟩
      | For_val | For_set sd =>
          obtain ⟨t, g3, _, _, hg, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          obtain ⟨rfl, rfl⟩ := finish_inv hv
          obtain ⟨sg, hm⟩ := gensym_inv hg
          refine ⟨ih1.1.trans sg, fun W hw hd => ?_⟩
          have ht : W t = true := hw _ hm
          have p1 := ih1.2 W (hw.mono sg)
          exact ⟨finish_flat (FlatL_append p1.1
            (FlatL_single (sbuiltin_flat (fun _ h => by cases h; exact ht) p1.2))) ht hd, ht⟩
termination_by sizeOf e

theorem exprlist_ready (el : cexprlist) {g g' : generator} {sl al hb}
    (h : transl_exprlist ce el g = .Res (sl, al) g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → FlatL W sl ∧ ∀ x ∈ al, TV W x := by
  cases el with
  | Enil =>
      obtain ⟨hv, rfl⟩ := ret_inv h
      cases hv
      exact ⟨Sub.refl _, fun _ _ => ⟨FlatL_nil, fun _ h => nomatch h⟩⟩
  | Econs r rl =>
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨⟨sl2, al2⟩, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := expr_ready r .For_val h1
      have ih2 := exprlist_ready rl h2
      refine ⟨ih1.1.trans ih2.1, fun W hw => ?_⟩
      have p1 := ih1.2 W (hw.mono ih2.1) trivial
      have p2 := ih2.2 W hw
      refine ⟨FlatL_append p1.1 p2.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact p1.2
      · exact p2.2 x hx
termination_by sizeOf el
end

theorem expression_ready {e : cexpr} {g g' s a hb}
    (h : transl_expression ce e g = .Res (s, a) g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → FlatS W s ∧ TV W a := by
  unfold transl_expression at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  have ih := expr_ready e .For_val h1
  exact ⟨ih.1, fun W hw => let p := ih.2 W hw trivial; ⟨makeseq_flat p.1, p.2⟩⟩

theorem expr_stmt_ready {e : cexpr} {g g' s hb}
    (h : transl_expr_stmt ce e g = .Res s g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → FlatS W s := by
  unfold transl_expr_stmt at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  have ih := expr_ready e .For_effects h1
  exact ⟨ih.1, fun W hw => makeseq_flat (ih.2 W hw trivial).1⟩

theorem if_ready {e : cexpr} {s1 s2 g g' s hb}
    (h : transl_if ce e s1 s2 g = .Res s g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → ∀ R b c, Q W R b c s1 → Q W R b c s2 → Q W R b c s := by
  unfold transl_if at h
  obtain ⟨⟨sl1, a1⟩, g1, _, _, he, h⟩ := bind_inv h
  obtain ⟨hv, rfl⟩ := pure_inv h
  cases hv
  have ih := expr_ready e .For_val he
  refine ⟨ih.1, fun W hw R b c q1 q2 => ?_⟩
  have p := ih.2 W hw trivial
  refine makeseq_Q fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · exact p.1 x hx R b c
  · simp only [List.mem_singleton] at hx
    subst hx
    exact makeif_Q p.2 q1 q2

end Exprs

/-! ## Statements -/

theorem skip_eq : ∀ s : Csyntax.statement,
    (match is_Sskip s with | .left _ => true | .right _ => false) = true → s = .Sskip := by
  intro s h; cases s <;> first | rfl | simp [is_Sskip] at h

section Stmts

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
  {ce : Ctypes.composite_env} {r : Bool} {R : Prop}

/-- What a statement translation guarantees. -/
def SOut (r : Bool) (R : Prop) (W : ident → Bool) (s : Csyntax.statement) (ts : CStmt) : Prop :=
  ∀ b c, cxReady r b c s = true →
    ClReady W R b c ts ∧ clLabels ts = cxLabels s ∧ clGotos ts = cxGotos s

def LOut (r : Bool) (R : Prop) (W : ident → Bool) (ls : Csyntax.labeled_statements)
    (tls : Clight.labeled_statements) : Prop :=
  ∀ c, cxLReady r c ls = true →
    ClLReady W R c tls ∧ clLLabels tls = cxLLabels ls ∧ clLGotos tls = cxLGotos ls

mutual
theorem stmt_ready (hR : r = true → R) (s : Csyntax.statement) {g g' ts hb}
    (h : transl_stmt ce s g = .Res ts g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → SOut r R W s ts := by
  cases s with
  | Sskip => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ _ _ _ _ => ⟨trivial, rfl, rfl⟩⟩
  | Sgoto => obtain ⟨hv, rfl⟩ := ret_inv h; cases hv; exact ⟨Sub.refl _, fun _ _ _ _ _ => ⟨trivial, rfl, rfl⟩⟩
  | Sbreak =>
      obtain ⟨hv, rfl⟩ := ret_inv h; cases hv
      exact ⟨Sub.refl _, fun _ _ _ _ hc => ⟨hc, rfl, rfl⟩⟩
  | Scontinue =>
      obtain ⟨hv, rfl⟩ := ret_inv h; cases hv
      exact ⟨Sub.refl _, fun _ _ _ _ hc => ⟨hc, rfl, rfl⟩⟩
  | Sdo e =>
      simp only [transl_stmt] at h
      have ih := expr_stmt_ready h
      exact ⟨ih.1, fun W hw b c _ => ih.2 W hw R b c⟩
  | Ssequence s1 s2 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := stmt_ready hR s1 h1
      have ih2 := stmt_ready hR s2 h2
      refine ⟨ih1.1.trans ih2.1, fun W hw b c hc => ?_⟩
      simp only [cxReady, Bool.and_eq_true] at hc
      obtain ⟨a1, l1, g1⟩ := ih1.2 W (hw.mono ih2.1) b c hc.1
      obtain ⟨a2, l2, g2⟩ := ih2.2 W hw b c hc.2
      exact ⟨⟨a1, a2⟩, by simp [clLabels, cxLabels, l1, l2], by simp [clGotos, cxGotos, g1, g2]⟩
  | Sifthenelse e s1 s2 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨⟨s', a⟩, g3, _, _, h3, h⟩ := bind_inv h
      have ih1 := stmt_ready hR s1 h1
      have ih2 := stmt_ready hR s2 h2
      have ie := expression_ready h3
      split at h
      · rename_i hsk
        obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        rw [Bool.and_eq_true] at hsk
        obtain rfl := skip_eq s1 hsk.1
        obtain rfl := skip_eq s2 hsk.2
        refine ⟨ih1.1.trans (ih2.1.trans ie.1), fun W hw b c _ => ?_⟩
        obtain ⟨a, l, g⟩ := (ie.2 W hw).1 R b c
        exact ⟨⟨a, trivial⟩, by simp [clLabels, cxLabels, l], by simp [clGotos, cxGotos, g]⟩
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨ih1.1.trans (ih2.1.trans ie.1), fun W hw b c hc => ?_⟩
        simp only [cxReady, Bool.and_eq_true] at hc
        obtain ⟨a1, l1, g1⟩ := ih1.2 W (hw.mono (ih2.1.trans ie.1)) b c hc.1
        obtain ⟨a2, l2, g2⟩ := ih2.2 W (hw.mono ie.1) b c hc.2
        obtain ⟨a, l, g⟩ := (ie.2 W hw).1 R b c
        exact ⟨⟨a, (ie.2 W hw).2, a1, a2⟩, by simp [clLabels, cxLabels, l, l1, l2],
          by simp [clGotos, cxGotos, g, g1, g2]⟩
  | Swhile e s1 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have i0 := if_ready h1
      have ih := stmt_ready hR s1 h2
      refine ⟨i0.1.trans ih.1, fun W hw b c hc => ?_⟩
      simp only [cxReady] at hc
      obtain ⟨a, l, g⟩ := i0.2 W (hw.mono ih.1) R true true (skip_flat R true true)
        ⟨rfl, rfl, rfl⟩
      obtain ⟨a1, l1, g1⟩ := ih.2 W hw true true hc
      exact ⟨⟨⟨a, a1⟩, trivial⟩, by simp [clLabels, cxLabels, l, l1],
        by simp [clGotos, cxGotos, g, g1]⟩
  | Sdowhile e s1 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have i0 := if_ready h1
      have ih := stmt_ready hR s1 h2
      refine ⟨i0.1.trans ih.1, fun W hw b c hc => ?_⟩
      simp only [cxReady] at hc
      obtain ⟨a, l, g⟩ := i0.2 W (hw.mono ih.1) R true c (skip_flat R true c) ⟨rfl, rfl, rfl⟩
      obtain ⟨a1, l1, g1⟩ := ih.2 W hw true true hc
      exact ⟨⟨a1, a⟩, by simp [clLabels, cxLabels, l, l1], by simp [clGotos, cxGotos, g, g1]⟩
  | Sfor s1 e2 s3 s4 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t0, g2, _, _, h0, h⟩ := bind_inv h
      obtain ⟨t3, g3, _, _, h3, h⟩ := bind_inv h
      obtain ⟨t4, g4, _, _, h4, h⟩ := bind_inv h
      have ih1 := stmt_ready hR s1 h1
      have i0 := if_ready h0
      have ih3 := stmt_ready hR s3 h3
      have ih4 := stmt_ready hR s4 h4
      have hsub : Sub g g4 := ih1.1.trans (i0.1.trans (ih3.1.trans ih4.1))
      have core : ∀ W, TrailIn W g4 → ∀ c, cxReady r true c s3 = true →
          cxReady r true true s4 = true →
          ClReady W R true true (.Ssequence t0 t4) ∧ ClReady W R true c t3 ∧
            clLabels t0 = [] ∧ clGotos t0 = [] ∧ clLabels t3 = cxLabels s3 ∧
            clGotos t3 = cxGotos s3 ∧ clLabels t4 = cxLabels s4 ∧ clGotos t4 = cxGotos s4 := by
        intro W hw c h3' h4'
        obtain ⟨a0, l0, g0⟩ := i0.2 W (hw.mono (ih3.1.trans ih4.1)) R true true
          (skip_flat R true true) ⟨rfl, rfl, rfl⟩
        obtain ⟨a3, l3, g3⟩ := ih3.2 W (hw.mono ih4.1) true c h3'
        obtain ⟨a4, l4, g4⟩ := ih4.2 W hw true true h4'
        exact ⟨⟨a0, a4⟩, a3, l0, g0, l3, g3, l4, g4⟩
      split at h
      · rename_i hsk
        obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        obtain rfl := skip_eq s1 hsk
        refine ⟨hsub, fun W hw b c hc => ?_⟩
        simp only [cxReady, Bool.and_eq_true] at hc
        obtain ⟨a, a3, l0, g0, l3, g3, l4, g4⟩ := core W hw c hc.1.2 hc.2
        exact ⟨⟨a, a3⟩, by simp [clLabels, cxLabels, l0, l3, l4],
          by simp [clGotos, cxGotos, g0, g3, g4]⟩
      · obtain ⟨hv, rfl⟩ := pure_inv h
        cases hv
        refine ⟨hsub, fun W hw b c hc => ?_⟩
        simp only [cxReady, Bool.and_eq_true] at hc
        obtain ⟨a1, l1, g1⟩ := ih1.2 W (hw.mono (i0.1.trans (ih3.1.trans ih4.1))) b c hc.1.1
        obtain ⟨a, a3, l0, g0, l3, g3, l4, g4⟩ := core W hw c hc.1.2 hc.2
        exact ⟨⟨a1, a, a3⟩, by simp [clLabels, cxLabels, l0, l1, l3, l4],
          by simp [clGotos, cxGotos, g0, g1, g3, g4]⟩
  | Sreturn o =>
      cases o with
      | none =>
          obtain ⟨hv, rfl⟩ := ret_inv h; cases hv
          exact ⟨Sub.refl _, fun _ _ _ _ _ => ⟨trivial, rfl, rfl⟩⟩
      | some e =>
          simp only [transl_stmt] at h
          obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
          obtain ⟨hv, rfl⟩ := pure_inv h
          cases hv
          have ie := expression_ready h1
          refine ⟨ie.1, fun W hw b c hc => ?_⟩
          simp only [cxReady] at hc
          obtain ⟨a0, l0, g0⟩ := (ie.2 W hw).1 R b c
          exact ⟨⟨a0, hR hc, (ie.2 W hw).2⟩, by simp [clLabels, cxLabels, l0],
            by simp [clGotos, cxGotos, g0]⟩
  | Sswitch e ls =>
      simp only [transl_stmt] at h
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨tls, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ie := expression_ready h1
      have il := lblstmt_ready hR ls h2
      refine ⟨ie.1.trans il.1, fun W hw b c hc => ?_⟩
      simp only [cxReady] at hc
      obtain ⟨a0, l0, g0⟩ := (ie.2 W (hw.mono il.1)).1 R b c
      obtain ⟨al, ll, gl⟩ := il.2 W hw c hc
      exact ⟨⟨a0, (ie.2 W (hw.mono il.1)).2, al⟩, by simp [clLabels, cxLabels, l0, ll],
        by simp [clGotos, cxGotos, g0, gl]⟩
  | Slabel l s1 =>
      simp only [transl_stmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih := stmt_ready hR s1 h1
      refine ⟨ih.1, fun W hw b c hc => ?_⟩
      simp only [cxReady] at hc
      obtain ⟨a1, l1, g1⟩ := ih.2 W hw b c hc
      exact ⟨a1, by simp [clLabels, cxLabels, l1], by simp [clGotos, cxGotos, g1]⟩
termination_by sizeOf s

theorem lblstmt_ready (hR : r = true → R) (ls : Csyntax.labeled_statements) {g g' tls hb}
    (h : transl_lblstmt ce ls g = .Res tls g' hb) :
    Sub g g' ∧ ∀ W, TrailIn W g' → LOut r R W ls tls := by
  cases ls with
  | LSnil =>
      obtain ⟨hv, rfl⟩ := ret_inv h; cases hv
      exact ⟨Sub.refl _, fun _ _ _ _ => ⟨trivial, rfl, rfl⟩⟩
  | LScons n s rest =>
      simp only [transl_lblstmt] at h
      obtain ⟨t1, g1, _, _, h1, h⟩ := bind_inv h
      obtain ⟨t2, g2, _, _, h2, h⟩ := bind_inv h
      obtain ⟨hv, rfl⟩ := pure_inv h
      cases hv
      have ih1 := stmt_ready hR s h1
      have ih2 := lblstmt_ready hR rest h2
      refine ⟨ih1.1.trans ih2.1, fun W hw c hc => ?_⟩
      simp only [cxLReady, Bool.and_eq_true] at hc
      obtain ⟨a1, l1, g1⟩ := ih1.2 W (hw.mono ih2.1) true c hc.1
      obtain ⟨a2, l2, g2⟩ := ih2.2 W hw c hc.2
      exact ⟨⟨a1, a2⟩, by simp [clLLabels, cxLLabels, l1, l2], by simp [clLGotos, cxLGotos, g1, g2]⟩
termination_by sizeOf ls
end

end Stmts

/-! ## Functions and programs -/

section Fun

variable [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem transl_function_ready {ctx ce} {f : Csyntax.function} {f' : Clight.function}
    (hr : cxFunReady f = true) (e : transl_function ctx ce f = .OK f') : ClFunReady f' := by
  unfold transl_function at e
  split at e
  · cases e
  · rename_i tbody g _ hb
    cases e
    simp only [cxFunReady, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    obtain ⟨⟨hs, hnd⟩, hgo⟩ := hr
    have hw : TrailIn (fun x => decide (x ∈ f.fn_params.map Prod.fst ++ g.gen_trail.map Prod.fst))
        g := fun p hp => by
      simpa using Or.inr (List.mem_map_of_mem (f := Prod.fst) hp)
    obtain ⟨a, l, gl⟩ := (stmt_ready (R := Ctypes.rettype_of_type f.fn_return ≠ Xvoid)
      (fun h => of_decide_eq_true h) _ hb).2 _ hw false false hs
    refine ⟨a, ?_, ?_⟩
    · show (clLabels tbody).Nodup; rw [l]; exact hnd
    · intro x hx
      show x ∈ clLabels tbody
      rw [l]; rw [gl] at hx
      exact hgo x hx

/-- Every function of the SimplExpr output is `ClFunReady` when every
function of its input passes `cxFunReady`. -/
theorem transl_program_ready {ctx} {p : Csyntax.program} {p' : Clight.program}
    (hr : ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs → cxFunReady f = true)
    (e : transl_program ctx p = .OK p') :
    ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p'.prog_defs → ClFunReady f := by
  unfold transl_program transform_partial_program transform_partial_program2 at e
  split at e
  · cases e
  · rename_i q hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq; cases e
      intro i g' hm
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
      cases fd with
      | Internal g =>
          simp only [SimplExpr.transl_fundef] at hfd
          split at hfd
          · rename_i g'' hg
            cases hfd
            exact transl_function_ready (hr i g hin) hg
          · cases hfd
      | External => simp only [SimplExpr.transl_fundef] at hfd; cases hfd

end Fun

end CompCert4Lean.Cfrontend.SimplExprReady
