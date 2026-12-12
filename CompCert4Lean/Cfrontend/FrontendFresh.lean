import CompCert4Lean.Cfrontend.SimplExpr
import CompCert4Lean.Cfrontend.SimplLocalsproof
import CompCert4Lean.Backend.RTLtypingPreserve

/-!
# Fresh temporaries: SimplLocals' name checks pass (§7.2)

SimplExpr draws its temporaries from `gensym`, starting at
`first_unused_ident ctx`. If every parameter and local variable of the
source is below that identifier (`FreshIdents`), the temporaries are
distinct from them, so SimplLocals' two name checks pass: the
parameter/temporary disjointness assertion of `transf_function`, and
`check_temp` on every `Sset`, `Scall` and `Sbuiltin` result (the lifted
variables are parameters or locals).

Main results: `FreshIdents`, its executable check `freshIdentsB` with
`freshIdentsB_sound`, and `simplLocals_succeeds`.
-/

namespace CompCert4Lean.Cfrontend.FrontendFresh

open CompCert4Lean.Foundation.Numbers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Cfrontend.SimplExpr

private abbrev ident := CompCert4Lean.Common.AST.ident

/-! ## Generic facts about `transf_globdefs` -/

/-- `transf_globdefs` succeeds when every function and variable translates. -/
theorem transf_globdefs_succeeds {A B V W : Type} (tfun : ident → A → res B)
    (tvar : ident → V → res W) :
    ∀ (defs : List (ident × globdef A V)),
      (∀ i f, (i, Gfun f) ∈ defs → ∃ tf, tfun i f = .OK tf) →
      (∀ i v, (i, Gvar v) ∈ defs → ∃ tv, tvar i v.gvar_info = .OK tv) →
      ∃ defs', transf_globdefs tfun tvar defs = .OK defs'
  | [], _, _ => ⟨[], rfl⟩
  | (i, .Gfun f) :: rest, hf, hv => by
      obtain ⟨tf, htf⟩ := hf i f List.mem_cons_self
      obtain ⟨tail, ht⟩ := transf_globdefs_succeeds tfun tvar rest
        (fun i f h => hf i f (List.mem_cons_of_mem _ h))
        (fun i v h => hv i v (List.mem_cons_of_mem _ h))
      exact ⟨_, by simp only [transf_globdefs, htf, ht]; rfl⟩
  | (i, .Gvar v) :: rest, hf, hv => by
      obtain ⟨tv, htv⟩ := hv i v List.mem_cons_self
      obtain ⟨tail, ht⟩ := transf_globdefs_succeeds tfun tvar rest
        (fun i f h => hf i f (List.mem_cons_of_mem _ h))
        (fun i v h => hv i v (List.mem_cons_of_mem _ h))
      exact ⟨_, by simp only [transf_globdefs, transf_globvar, htv, ht]; rfl⟩

/-! ## Temporaries assigned by Clight statements -/

mutual
  /-- The identifiers a Clight statement assigns as temporaries. -/
  def dests : Clight.statement → List ident
    | .Sset id _ => [id]
    | .Scall (some id) _ _ => [id]
    | .Sbuiltin (some id) _ _ _ => [id]
    | .Ssequence s1 s2 => dests s1 ++ dests s2
    | .Sifthenelse _ s1 s2 => dests s1 ++ dests s2
    | .Sloop s1 s2 => dests s1 ++ dests s2
    | .Sswitch _ ls => destsLs ls
    | .Slabel _ s => dests s
    | _ => []

  def destsLs : Clight.labeled_statements → List ident
    | .LSnil => []
    | .LScons _ s rest => dests s ++ destsLs rest
end

/-- The temporaries of a list of statements. -/
def destsL (sl : List Clight.statement) : List ident := sl.flatMap dests

@[simp] theorem destsL_nil : destsL [] = [] := rfl
@[simp] theorem destsL_cons (s : Clight.statement) (sl) :
    destsL (s :: sl) = dests s ++ destsL sl := by simp [destsL]
@[simp] theorem destsL_append (sl1 sl2 : List Clight.statement) :
    destsL (sl1 ++ sl2) = destsL sl1 ++ destsL sl2 := by simp [destsL]

theorem dests_makeseq_rec : ∀ (s : Clight.statement) (sl : List Clight.statement),
    dests (makeseq_rec s sl) = dests s ++ destsL sl
  | s, [] => by simp [makeseq_rec]
  | s, s' :: rest => by
      simp only [makeseq_rec, dests_makeseq_rec _ rest, dests, destsL_cons, List.append_assoc]

@[simp] theorem dests_makeseq (sl : List Clight.statement) : dests (makeseq sl) = destsL sl := by
  simp [makeseq, dests_makeseq_rec, dests]

section
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

theorem dests_makeif (a : Clight.expr) (s1 s2 : Clight.statement) {x : ident}
    (h : x ∈ dests (makeif a s1 s2)) : x ∈ dests s1 ∨ x ∈ dests s2 := by
  unfold makeif at h
  repeat' split at h
  all_goals simp_all [dests]

end

@[simp] theorem dests_make_set (bf id l) : dests (make_set bf id l) = [id] := by
  unfold make_set; split <;> rfl

@[simp] theorem dests_make_assign (bf l r) : dests (make_assign bf l r) = [] := by
  unfold make_assign; split <;> rfl

/-- The temporaries of a set destination. -/
def sdTemps : set_destination → List ident
  | .SDbase _ _ t => [t]
  | .SDcons _ _ t sd => t :: sdTemps sd

/-- The temporaries a destination may assign. -/
def dstTemps : destination → List ident
  | .For_set sd => sdTemps sd
  | _ => []

theorem dests_do_set : ∀ (sd : set_destination) (a : Clight.expr) {x : ident},
    x ∈ destsL (do_set sd a) → x ∈ sdTemps sd
  | .SDbase _ _ t, a, x, h => by simpa [do_set, dests, sdTemps] using h
  | .SDcons _ _ t sd, a, x, h => by
      simp only [do_set, destsL_cons, dests, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · simp [sdTemps, h]
      · exact List.mem_cons_of_mem _ (dests_do_set sd _ h)

theorem dests_finish (dst : destination) (sl : List Clight.statement) (a : Clight.expr)
    {x : ident} (h : x ∈ destsL (finish dst sl a).1) : x ∈ destsL sl ∨ x ∈ dstTemps dst := by
  cases dst with
  | For_val => exact .inl h
  | For_effects => exact .inl h
  | For_set sd =>
      simp only [finish, destsL_append, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (dests_do_set sd a h)

theorem sd_temp_mem (sd : set_destination) : sd_temp sd ∈ sdTemps sd := by
  cases sd <;> simp [sd_temp, sdTemps]

/-! ## The generator invariant -/

/-- `g'` extends `g`: its counter is no smaller, and every new trail entry is
at or above `g`'s counter. -/
def Ext (g g' : generator) : Prop :=
  posToNat g.gen_next ≤ posToNat g'.gen_next ∧
    ∀ p ∈ g'.gen_trail, p ∈ g.gen_trail ∨ posToNat g.gen_next ≤ posToNat p.1

theorem Ext.refl (g : generator) : Ext g g := ⟨Nat.le_refl _, fun _ h => .inl h⟩

theorem Ext.trans {g1 g2 g3 : generator} (h1 : Ext g1 g2) (h2 : Ext g2 g3) : Ext g1 g3 := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun p hp => ?_⟩
  rcases h2.2 p hp with h | h
  · exact h1.2 p h
  · exact .inr (Nat.le_trans h1.1 h)

/-- What a translation step guarantees: the generator is extended and every
assigned temporary is a destination temporary or fresh. -/
def Spec (D : List ident) (g g' : generator) (sl : List Clight.statement) : Prop :=
  Ext g g' ∧ ∀ x ∈ destsL sl, x ∈ D ∨ posToNat g.gen_next ≤ posToNat x

theorem bind_res {A B : Type} {x : mon A} {f : A → mon B} {g g'' : generator} {b : B} {h}
    (H : SimplExpr.bind x f g = .Res b g'' h) :
    ∃ (a : A) (g' : generator) (h1 : _) (h2 : _),
      x g = .Res a g' h1 ∧ f a g' = .Res b g'' h2 := by
  cases h1 : x g with
  | Err m => simp [SimplExpr.bind, h1] at H
  | Res a g' p1 =>
      cases h2 : f a g' with
      | Err m => simp [SimplExpr.bind, h1, h2] at H
      | Res b' g3 p2 =>
          simp only [SimplExpr.bind, h1, h2] at H
          cases H
          exact ⟨a, g', p1, p2, rfl, h2⟩

theorem gensym_res {ty : Ctypes.type} {g g' : generator} {t : ident} {h}
    (H : gensym ty g = .Res t g' h) :
    t = g.gen_next ∧ posToNat g.gen_next < posToNat g'.gen_next ∧ Ext g g' := by
  cases H
  have := CompCert4Lean.Lib.Coqlib.Plt_succ g.gen_next
  refine ⟨rfl, this, Nat.le_of_lt this, ?_⟩
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact .inr (Nat.le_refl _)
  · exact .inl hp

theorem is_bitfield_access_res {ce : Ctypes.composite_env} {a : Clight.expr}
    {g g' : generator} {bf} {h} (H : is_bitfield_access ce a g = .Res bf g' h) : g' = g := by
  have aux : ∀ fn id fld, is_bitfield_access_aux ce fn id fld g = .Res bf g' h → g' = g := by
    intro fn id fld H
    unfold is_bitfield_access_aux at H
    cases h1 : CompCert4Lean.Lib.Maps.PTree.get id ce with
    | none => simp [h1, error] at H
    | some co =>
        cases h2 : fn ce fld co.co_members with
        | Error m => simp [h1, h2, error] at H
        | OK p => simp only [h1, h2, ret] at H; cases H; rfl
  cases a <;> simp only [is_bitfield_access, ret] at H <;> try (cases H; rfl)
  rename_i r f ty
  cases hty : Clight.typeof r <;> simp only [hty, error] at H <;>
    first | cases H | exact aux _ _ _ H

theorem transl_valof_res {ce : Ctypes.composite_env} {ty : Ctypes.type} {a : Clight.expr}
    {g g' : generator} {sl a'} {h} (H : transl_valof ce ty a g = .Res (sl, a') g' h) :
    Spec [] g g' sl := by
  unfold transl_valof at H
  split at H
  · obtain ⟨t, g1, _, _, h1, h2⟩ := bind_res H
    obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
    obtain ⟨rfl, hlt, hext⟩ := gensym_res h1
    cases is_bitfield_access_res h3
    cases h4
    refine ⟨hext, ?_⟩
    intro x hx
    simp at hx
    subst hx
    exact .inr (Nat.le_refl _)
  · cases H
    exact ⟨Ext.refl _, by simp⟩

theorem temp_for_sd_res {ty : Ctypes.type} {sd : set_destination} {g g' : generator} {t : ident}
    {h} (H : temp_for_sd ty sd g = .Res t g' h) :
    Ext g g' ∧ (t ∈ sdTemps sd ∨ posToNat g.gen_next ≤ posToNat t) := by
  unfold temp_for_sd at H
  split at H
  · cases H; exact ⟨Ext.refl _, .inl (sd_temp_mem sd)⟩
  · obtain ⟨rfl, _, hext⟩ := gensym_res H
    exact ⟨hext, .inr (Nat.le_refl _)⟩

theorem Spec.seq {D : List ident} {g g1 g2 : generator} {sl1 sl2 : List Clight.statement}
    (h1 : Spec D g g1 sl1) (h2 : Spec D g1 g2 sl2) : Spec D g g2 (sl1 ++ sl2) := by
  refine ⟨h1.1.trans h2.1, fun x hx => ?_⟩
  simp only [destsL_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1.2 x hx
  · rcases h2.2 x hx with h | h
    · exact .inl h
    · exact .inr (Nat.le_trans h1.1.1 h)

theorem Spec.weaken {D D' : List ident} {g g' : generator} {sl : List Clight.statement}
    (h : Spec D g g' sl) (hD : ∀ x ∈ D, x ∈ D' ∨ posToNat g.gen_next ≤ posToNat x) :
    Spec D' g g' sl := by
  refine ⟨h.1, fun x hx => ?_⟩
  rcases h.2 x hx with h | h
  · exact hD x h
  · exact .inr h

theorem Spec.finish {dst : destination} {g g' : generator} {sl : List Clight.statement}
    (h : Spec [] g g' sl) (a : Clight.expr) : Spec (dstTemps dst) g g' (finish dst sl a).1 := by
  refine ⟨h.1, fun x hx => ?_⟩
  rcases dests_finish dst sl a hx with hx | hx
  · rcases h.2 x hx with h | h
    · cases h
    · exact .inr h
  · exact .inl hx

/-- Every element of `xs` is in `D` or at least `lo`. -/
def Cov (D : List ident) (lo : Nat) (xs : List ident) : Prop :=
  ∀ x ∈ xs, x ∈ D ∨ lo ≤ posToNat x

theorem Cov.nil {D lo} : Cov D lo [] := by simp [Cov]

theorem Cov.append {D lo xs ys} (h1 : Cov D lo xs) (h2 : Cov D lo ys) : Cov D lo (xs ++ ys) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem Cov.single {D lo} {t : ident} (h : t ∈ D ∨ lo ≤ posToNat t) : Cov D lo [t] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx; exact h

theorem Cov.makeif [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {D lo} {a : Clight.expr} {s1 s2 : Clight.statement}
    (h1 : Cov D lo (dests s1)) (h2 : Cov D lo (dests s2)) :
    Cov D lo (dests (makeif a s1 s2)) := by
  intro x hx
  rcases dests_makeif a s1 s2 hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem Cov.do_set {D lo} {sd : set_destination} {a : Clight.expr}
    (h : ∀ y ∈ sdTemps sd, y ∈ D ∨ lo ≤ posToNat y) : Cov D lo (destsL (do_set sd a)) :=
  fun x hx => h x (dests_do_set sd a hx)

theorem Cov.of_spec {D D' : List ident} {g g' : generator} {sl : List Clight.statement} {lo : Nat}
    (hs : Spec D g g' sl) (hD : ∀ y ∈ D, y ∈ D' ∨ lo ≤ posToNat y)
    (hlo : lo ≤ posToNat g.gen_next) : Cov D' lo (destsL sl) := by
  intro x hx
  rcases hs.2 x hx with h | h
  · exact hD x h
  · exact .inr (Nat.le_trans hlo h)

theorem Cov.of_spec1 {D D' : List ident} {g g' : generator} {s : Clight.statement} {lo : Nat}
    (hs : Spec D g g' [s]) (hD : ∀ y ∈ D, y ∈ D' ∨ lo ≤ posToNat y)
    (hlo : lo ≤ posToNat g.gen_next) : Cov D' lo (dests s) := by
  have := Cov.of_spec hs hD hlo
  simpa using this

/-- Closes the temporaries part of a `Spec` goal from the `Spec` hypotheses. -/
macro "cov_side" : tactic => `(tactic| (
  try simp only [dstTemps, sdTemps, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.mem_singleton, false_imp_iff, implies_true, true_and,
    and_true, true_or, or_true]
  first
    | done
    | omega
    | (intro y hy; exact .inl hy)
    | (exact .inr (by omega))
    | (constructor
       · exact .inr (by omega)
       · intro y hy; exact .inl (List.mem_cons_of_mem _ hy))
    | grind))

macro "fin_dests" : tactic => `(tactic| (
  show Cov _ _ _
  try simp only [destsL_append, destsL_cons, destsL_nil, List.append_nil, dests_makeseq,
    dests_make_set, dests_make_assign, dests, dstTemps, sdTemps]
  repeat'
    first
    | simp only [destsL_append, destsL_cons, destsL_nil, List.append_nil, dests_makeseq,
        dests_make_set, dests_make_assign, dests, dstTemps, sdTemps]
    | with_reducible exact Cov.nil
    | with_reducible apply Cov.append
    | with_reducible apply Cov.single
    | with_reducible apply Cov.do_set
    | with_reducible apply Cov.makeif
  all_goals
    first
    | exact Cov.of_spec ‹_› (by cov_side) (by cov_side)
    | exact Cov.of_spec1 ‹_› (by cov_side) (by cov_side)
    | cov_side))


theorem Spec.nil (D : List ident) (g : generator) : Spec D g g [] := ⟨Ext.refl g, by simp⟩

section
variable [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
  [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
    (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]

mutual
theorem transl_expr_spec (ce : Ctypes.composite_env) :
    ∀ (e : Csyntax.expr) (dst : destination) {g g' : generator}
      {p : List Clight.statement × Clight.expr} {h},
      transl_expr ce dst e g = .Res p g' h → Spec (dstTemps dst) g g' p.1
  | .Eloc _ _ _ _, _, _, _, _, _, H => by cases H
  | .Eparen _ _ _, _, _, _, _, _, H => by cases H
  | .Evar _ _, dst, _, _, _, _, H => by
      simp only [transl_expr, ret] at H; cases H; exact (Spec.nil _ _).finish _
  | .Esizeof _ _, dst, _, _, _, _, H => by
      simp only [transl_expr, ret] at H; cases H; exact (Spec.nil _ _).finish _
  | .Ealignof _ _, dst, _, _, _, _, H => by
      simp only [transl_expr, ret] at H; cases H; exact (Spec.nil _ _).finish _
  | .Eval v _, dst, _, _, _, _, H => by
      cases v <;> simp only [transl_expr, ret, error] at H <;> cases H <;>
        exact (Spec.nil _ _).finish _
  | .Ederef r _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact (transl_expr_spec ce r .For_val h1).finish _
  | .Efield r _ _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact (transl_expr_spec ce r .For_val h1).finish _
  | .Eaddrof r _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact (transl_expr_spec ce r .For_val h1).finish _
  | .Eunop _ r _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      exact (transl_expr_spec ce r .For_val h1).finish _
  | .Ebinop _ r1 r2 _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      exact ((transl_expr_spec ce r1 .For_val h1).seq (transl_expr_spec ce r2 .For_val h3)).finish _
  | .Evalof l _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      exact ((transl_expr_spec ce l .For_val h1).seq (transl_valof_res h3)).finish _
  | .Ecast r ty, dst, _, _, _, _, H => by
      cases dst with
      | For_effects => exact transl_expr_spec ce r .For_effects H
      | _ =>
          simp only [transl_expr] at H
          obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
          cases h2
          exact (transl_expr_spec ce r .For_val h1).finish _
  | .Ecomma r1 r2 _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have s1 := transl_expr_spec ce r1 .For_effects h1
      exact (s1.weaken (by simp [dstTemps])).seq (transl_expr_spec ce r2 dst h3)
  | .Eseqand r1 r2 ty, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have s1 := transl_expr_spec ce r1 .For_val h1
      have e1 := s1.1.1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          refine ⟨s1.1.trans (hext.trans s2.1), ?_⟩
          fin_dests
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          refine ⟨s1.1.trans s2.1, ?_⟩
          fin_dests
      | For_set sd =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨hext, ht⟩ := temp_for_sd_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          have e2 := hext.1
          refine ⟨s1.1.trans (hext.trans s2.1), ?_⟩
          fin_dests
  | .Eseqor r1 r2 ty, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have s1 := transl_expr_spec ce r1 .For_val h1
      have e1 := s1.1.1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          refine ⟨s1.1.trans (hext.trans s2.1), ?_⟩
          fin_dests
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          refine ⟨s1.1.trans s2.1, ?_⟩
          fin_dests
      | For_set sd =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨hext, ht⟩ := temp_for_sd_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have s2 := transl_expr_spec ce r2 _ h5
          cases h6
          have e2 := hext.1
          refine ⟨s1.1.trans (hext.trans s2.1), ?_⟩
          fin_dests
  | .Econdition r1 r2 r3 ty, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have s1 := transl_expr_spec ce r1 .For_val h1
      have e1 := s1.1.1
      cases dst with
      | For_val =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          have s2 := transl_expr_spec ce r2 _ h5
          have s3 := transl_expr_spec ce r3 _ h7
          have e3 := s2.1.1
          cases h8
          refine ⟨s1.1.trans (hext.trans (s2.1.trans s3.1)), ?_⟩
          fin_dests
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h2
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          have s2 := transl_expr_spec ce r2 _ h5
          have s3 := transl_expr_spec ce r3 _ h7
          have e3 := s2.1.1
          cases h8
          refine ⟨s1.1.trans (s2.1.trans s3.1), ?_⟩
          fin_dests
      | For_set sd =>
          obtain ⟨t, g2, _, _, h3, h4⟩ := bind_res h2
          obtain ⟨hext, ht⟩ := temp_for_sd_res h3
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          obtain ⟨⟨sl3, a3⟩, g4, _, _, h7, h8⟩ := bind_res h6
          have s2 := transl_expr_spec ce r2 _ h5
          have s3 := transl_expr_spec ce r3 _ h7
          have e2 := hext.1
          have e3 := s2.1.1
          cases h8
          refine ⟨s1.1.trans (hext.trans (s2.1.trans s3.1)), ?_⟩
          fin_dests
  | .Eassign l1 r2 _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨bf, g3, _, _, h5, h6⟩ := bind_res h4
      cases is_bitfield_access_res h5
      have s1 := transl_expr_spec ce l1 .For_val h1
      have s2 := transl_expr_spec ce r2 .For_val h3
      have e1 := s1.1.1
      have e2 := s2.1.1
      have s12 := s1.seq s2
      cases dst with
      | For_effects =>
          cases h6
          refine ⟨s12.1, ?_⟩
          fin_dests
      | _ =>
          obtain ⟨t, g4, _, _, h7, h8⟩ := bind_res h6
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h7
          cases h8
          refine Spec.finish ⟨s12.1.trans hext, ?_⟩ _
          fin_dests
  | .Eassignop _ l1 r2 _ _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨sl3, a3⟩, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨bf, g4, _, _, h7, h8⟩ := bind_res h6
      cases is_bitfield_access_res h7
      have s1 := transl_expr_spec ce l1 .For_val h1
      have s2 := transl_expr_spec ce r2 .For_val h3
      have s3 := transl_valof_res h5
      have e1 := s1.1.1
      have e2 := s2.1.1
      have e3 := s3.1.1
      have s12 := (s1.seq s2).seq s3
      cases dst with
      | For_effects =>
          cases h8
          refine ⟨s12.1, ?_⟩
          fin_dests
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h8
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h9
          cases h10
          refine Spec.finish ⟨s12.1.trans hext, ?_⟩ _
          fin_dests
  | .Epostincr _ l1 _, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨bf, g2, _, _, h3, h4⟩ := bind_res h2
      cases is_bitfield_access_res h3
      have s1 := transl_expr_spec ce l1 .For_val h1
      have e1 := s1.1.1
      cases dst with
      | For_effects =>
          obtain ⟨⟨sl2, a2⟩, g3, _, _, h5, h6⟩ := bind_res h4
          have s2 := transl_valof_res h5
          have e2 := s2.1.1
          cases h6
          refine ⟨s1.1.trans s2.1, ?_⟩
          fin_dests
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h4
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h9
          cases h10
          refine Spec.finish ⟨s1.1.trans hext, ?_⟩ _
          fin_dests
  | .Ecall r1 rl2 ty, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      have s1 := transl_expr_spec ce r1 .For_val h1
      have s2 := transl_exprlist_spec ce rl2 h3
      have e1 := s1.1.1
      have e2 := s2.1.1
      have s12 := s1.seq s2
      cases dst with
      | For_effects =>
          cases h4
          refine ⟨s12.1, ?_⟩
          fin_dests
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h4
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h9
          cases h10
          refine Spec.finish ⟨s12.1.trans hext, ?_⟩ _
          fin_dests
  | .Ebuiltin _ _ rl ty, dst, _, _, _, _, H => by
      simp only [transl_expr] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      have s1 := transl_exprlist_spec ce rl h1
      have e1 := s1.1.1
      cases dst with
      | For_effects =>
          cases h2
          refine ⟨s1.1, ?_⟩
          fin_dests
      | _ =>
          obtain ⟨t, g5, _, _, h9, h10⟩ := bind_res h2
          obtain ⟨rfl, hlt, hext⟩ := gensym_res h9
          cases h10
          refine Spec.finish ⟨s1.1.trans hext, ?_⟩ _
          fin_dests

theorem transl_exprlist_spec (ce : Ctypes.composite_env) :
    ∀ (el : Csyntax.exprlist) {g g' : generator}
      {p : List Clight.statement × List Clight.expr} {h},
      transl_exprlist ce el g = .Res p g' h → Spec [] g g' p.1
  | .Enil, _, _, _, _, H => by cases H; exact Spec.nil _ _
  | .Econs r rl, _, _, _, _, H => by
      simp only [transl_exprlist] at H
      obtain ⟨⟨sl1, a1⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨⟨sl2, a2⟩, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      exact (transl_expr_spec ce r .For_val h1).seq (transl_exprlist_spec ce rl h3)
end


theorem transl_expression_spec {ce : Ctypes.composite_env} {e : Csyntax.expr} {g g' : generator}
    {p : Clight.statement × Clight.expr} {h}
    (H : transl_expression ce e g = .Res p g' h) : Spec [] g g' [p.1] := by
  unfold transl_expression at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  cases h2
  have s := transl_expr_spec ce e .For_val h1
  exact ⟨s.1, by simpa [dstTemps] using s.2⟩

theorem transl_expr_stmt_spec {ce : Ctypes.composite_env} {e : Csyntax.expr} {g g' : generator}
    {s : Clight.statement} {h}
    (H : transl_expr_stmt ce e g = .Res s g' h) : Spec [] g g' [s] := by
  unfold transl_expr_stmt at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  cases h2
  have s := transl_expr_spec ce e .For_effects h1
  exact ⟨s.1, by simpa [dstTemps] using s.2⟩

theorem transl_if_spec' {ce : Ctypes.composite_env} {e : Csyntax.expr}
    {g g' : generator} {s : Clight.statement} {h}
    (H : transl_if ce e .Sskip .Sbreak g = .Res s g' h) : Spec [] g g' [s] := by
  unfold transl_if at H
  obtain ⟨⟨sl, a⟩, g1, _, _, h1, h2⟩ := bind_res H
  cases h2
  have s1 := transl_expr_spec ce e .For_val h1
  have e1 := s1.1.1
  refine ⟨s1.1, ?_⟩
  fin_dests

mutual
theorem transl_stmt_spec (ce : Ctypes.composite_env) :
    ∀ (s : Csyntax.statement) {g g' : generator} {ts : Clight.statement} {h},
      transl_stmt ce s g = .Res ts g' h → Spec [] g g' [ts]
  | .Sskip, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [dests]⟩
  | .Sbreak, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [dests]⟩
  | .Scontinue, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [dests]⟩
  | .Sgoto _, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [dests]⟩
  | .Sreturn none, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [dests]⟩
  | .Sdo e, _, _, _, _, H => transl_expr_stmt_spec H
  | .Sreturn (some e), _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have sp1 := transl_expression_spec h1
      refine ⟨sp1.1, ?_⟩
      fin_dests
  | .Ssequence s1 s2, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have sp1 := transl_stmt_spec ce s1 h1
      have sp2 := transl_stmt_spec ce s2 h3
      have e1 := sp1.1.1
      refine ⟨sp1.1.trans sp2.1, ?_⟩
      fin_dests
  | .Sifthenelse e s1 s2, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨⟨s', a⟩, g3, _, _, h5, h6⟩ := bind_res h4
      have sp1 := transl_stmt_spec ce s1 h1
      have sp2 := transl_stmt_spec ce s2 h3
      have sp3 := transl_expression_spec h5
      have e1 := sp1.1.1
      have e2 := sp2.1.1
      split at h6 <;> cases h6 <;> refine ⟨sp1.1.trans (sp2.1.trans sp3.1), ?_⟩ <;> fin_dests
  | .Swhile e s1, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have sp1 := transl_if_spec' h1
      have sp2 := transl_stmt_spec ce s1 h3
      have e1 := sp1.1.1
      refine ⟨sp1.1.trans sp2.1, ?_⟩
      fin_dests
  | .Sdowhile e s1, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have sp1 := transl_if_spec' h1
      have sp2 := transl_stmt_spec ce s1 h3
      have e1 := sp1.1.1
      refine ⟨sp1.1.trans sp2.1, ?_⟩
      fin_dests
  | .Sfor s1 e2 s3 s4, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      obtain ⟨t3, g3, _, _, h5, h6⟩ := bind_res h4
      obtain ⟨t4, g4, _, _, h7, h8⟩ := bind_res h6
      have sp1 := transl_stmt_spec ce s1 h1
      have sp2 := transl_if_spec' h3
      have sp3 := transl_stmt_spec ce s3 h5
      have sp4 := transl_stmt_spec ce s4 h7
      have e1 := sp1.1.1
      have e2 := sp2.1.1
      have e3 := sp3.1.1
      split at h8 <;> cases h8 <;>
        refine ⟨sp1.1.trans (sp2.1.trans (sp3.1.trans sp4.1)), ?_⟩ <;> fin_dests
  | .Sswitch e ls, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨⟨s', a⟩, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have sp1 := transl_expression_spec h1
      have sp2 := transl_lblstmt_spec ce ls h3
      have e1 := sp1.1.1
      refine ⟨sp1.1.trans sp2.1, ?_⟩
      simp only [destsL_cons, destsL_nil, List.append_nil, dests]
      exact Cov.append (Cov.of_spec1 sp1 (by simp) (Nat.le_refl _))
        (fun x hx => sp2.2 x hx |>.imp id (Nat.le_trans e1))
  | .Slabel _ s1, _, _, _, _, H => by
      simp only [transl_stmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      cases h2
      have sp1 := transl_stmt_spec ce s1 h1
      refine ⟨sp1.1, ?_⟩
      fin_dests

theorem transl_lblstmt_spec (ce : Ctypes.composite_env) :
    ∀ (ls : Csyntax.labeled_statements) {g g' : generator} {tls : Clight.labeled_statements} {h},
      transl_lblstmt ce ls g = .Res tls g' h → Ext g g' ∧ Cov [] (posToNat g.gen_next) (destsLs tls)
  | .LSnil, _, _, _, _, H => by cases H; exact ⟨Ext.refl _, by simp [destsLs, Cov]⟩
  | .LScons _ s rest, _, _, _, _, H => by
      simp only [transl_lblstmt] at H
      obtain ⟨t1, g1, _, _, h1, h2⟩ := bind_res H
      obtain ⟨t2, g2, _, _, h3, h4⟩ := bind_res h2
      cases h4
      have s1 := transl_stmt_spec ce s h1
      have s2 := transl_lblstmt_spec ce rest h3
      have e1 := s1.1.1
      refine ⟨s1.1.trans s2.1, ?_⟩
      simp only [destsLs]
      exact Cov.append (Cov.of_spec1 s1 (by simp) (Nat.le_refl _))
        (fun x hx => s2.2 x hx |>.imp id (Nat.le_trans e1))
end

/-- SimplExpr's function translation: the body's temporaries and the
temporary list are at or above `first_unused_ident`; parameters and locals
are copied. -/
theorem transl_function_fresh {ctx : FreshIdentContext} {ce : Ctypes.composite_env}
    {f : Csyntax.function} {tf : Clight.function}
    (H : transl_function ctx ce f = .OK tf) :
    (∀ x ∈ dests tf.fn_body, posToNat (first_unused_ident ctx ()) ≤ posToNat x) ∧
    (∀ p ∈ tf.fn_temps, posToNat (first_unused_ident ctx ()) ≤ posToNat p.1) ∧
    tf.fn_params = f.fn_params ∧ tf.fn_vars = f.fn_vars := by
  unfold transl_function at H
  split at H
  · cases H
  · rename_i tbody g _ hs
    cases H
    have sp := transl_stmt_spec ce f.fn_body hs
    refine ⟨fun x hx => ?_, fun p hp => ?_, rfl, rfl⟩
    · rcases sp.2 x (by simpa using hx) with h | h
      · cases h
      · exact h
    · rcases sp.1.2 p hp with h | h
      · cases h
      · exact h

end

/-! ## SimplLocals succeeds on fresh temporaries -/

open CompCert4Lean.Cfrontend.SimplLocals in
mutual
theorem simpl_stmt_ok (cfg : CompCert4Lean.Config.CompilerConfig) (cenv : compilenv) :
    ∀ (s : Clight.statement), (∀ x ∈ dests s, VSet.mem x cenv = false) →
      ∃ s', simpl_stmt cfg cenv s = .OK s'
  | .Sskip, _ => ⟨_, rfl⟩
  | .Sbreak, _ => ⟨_, rfl⟩
  | .Scontinue, _ => ⟨_, rfl⟩
  | .Sgoto _, _ => ⟨_, rfl⟩
  | .Sreturn _, _ => ⟨_, rfl⟩
  | .Sassign a b, _ => by simp only [simpl_stmt]; split <;> exact ⟨_, rfl⟩
  | .Sset id a, h => by
      have := h id (by simp [dests])
      exact ⟨_, by simp [simpl_stmt, check_temp, this]; rfl⟩
  | .Scall none a al, _ => ⟨_, by simp [simpl_stmt, check_opttemp]; rfl⟩
  | .Scall (some id) a al, h => by
      have := h id (by simp [dests])
      exact ⟨_, by simp [simpl_stmt, check_opttemp, check_temp, this]; rfl⟩
  | .Sbuiltin none _ _ _, _ => ⟨_, by simp [simpl_stmt, check_opttemp]; rfl⟩
  | .Sbuiltin (some id) _ _ _, h => by
      have := h id (by simp [dests])
      exact ⟨_, by simp [simpl_stmt, check_opttemp, check_temp, this]; rfl⟩
  | .Ssequence s1 s2, h => by
      obtain ⟨t1, h1⟩ := simpl_stmt_ok cfg cenv s1 (fun x hx => h x (by simp [dests, hx]))
      obtain ⟨t2, h2⟩ := simpl_stmt_ok cfg cenv s2 (fun x hx => h x (by simp [dests, hx]))
      exact ⟨_, by simp only [simpl_stmt, h1, h2]; rfl⟩
  | .Sifthenelse a s1 s2, h => by
      obtain ⟨t1, h1⟩ := simpl_stmt_ok cfg cenv s1 (fun x hx => h x (by simp [dests, hx]))
      obtain ⟨t2, h2⟩ := simpl_stmt_ok cfg cenv s2 (fun x hx => h x (by simp [dests, hx]))
      exact ⟨_, by simp only [simpl_stmt, h1, h2]; rfl⟩
  | .Sloop s1 s2, h => by
      obtain ⟨t1, h1⟩ := simpl_stmt_ok cfg cenv s1 (fun x hx => h x (by simp [dests, hx]))
      obtain ⟨t2, h2⟩ := simpl_stmt_ok cfg cenv s2 (fun x hx => h x (by simp [dests, hx]))
      exact ⟨_, by simp only [simpl_stmt, h1, h2]; rfl⟩
  | .Slabel _ s1, h => by
      obtain ⟨t1, h1⟩ := simpl_stmt_ok cfg cenv s1 (fun x hx => h x (by simp [dests, hx]))
      exact ⟨_, by simp only [simpl_stmt, h1]; rfl⟩
  | .Sswitch a ls, h => by
      obtain ⟨t1, h1⟩ := simpl_lblstmt_ok cfg cenv ls (fun x hx => h x (by simp [dests, hx]))
      exact ⟨_, by simp only [simpl_stmt, h1]; rfl⟩

theorem simpl_lblstmt_ok (cfg : CompCert4Lean.Config.CompilerConfig) (cenv : compilenv) :
    ∀ (ls : Clight.labeled_statements), (∀ x ∈ destsLs ls, VSet.mem x cenv = false) →
      ∃ ls', simpl_lblstmt cfg cenv ls = .OK ls'
  | .LSnil, _ => ⟨_, rfl⟩
  | .LScons _ s rest, h => by
      obtain ⟨t1, h1⟩ := simpl_stmt_ok cfg cenv s (fun x hx => h x (by simp [destsLs, hx]))
      obtain ⟨t2, h2⟩ := simpl_lblstmt_ok cfg cenv rest (fun x hx => h x (by simp [destsLs, hx]))
      exact ⟨_, by simp only [simpl_lblstmt, h1, h2]; rfl⟩
end

/-- The variables SimplLocals lifts are parameters or locals. -/
theorem mem_cenv_for {f : Clight.function} {x : ident}
    (h : SimplLocals.VSet.mem x (SimplLocals.cenv_for f) = true) :
    x ∈ Clight.var_names (f.fn_params ++ f.fn_vars) :=
  SimplLocalsproof.cenv_for_gen_domain _ _ _ (SimplLocals.VSet.mem_2_proof _ _ h)

/-- SimplLocals accepts a function whose parameters and locals lie below `lo`
and whose temporaries (assigned or declared) lie at or above it. -/
theorem transf_function_ok (cfg : CompCert4Lean.Config.CompilerConfig) {f : Clight.function}
    {lo : Nat} (hv : ∀ x ∈ Clight.var_names (f.fn_params ++ f.fn_vars), posToNat x < lo)
    (hd : ∀ x ∈ dests f.fn_body, lo ≤ posToNat x)
    (ht : ∀ p ∈ f.fn_temps, lo ≤ posToNat p.1) :
    ∃ tf, SimplLocals.transf_function cfg f = .OK tf := by
  have hdisj : CompCert4Lean.Lib.Coqlib.list_disjoint (Clight.var_names f.fn_params)
      (Clight.var_names f.fn_temps) := by
    intro x y hx hy hxy
    subst hxy
    have h1 := hv x (by simp only [Clight.var_names, List.map_append, List.mem_append] at hx ⊢
                        exact .inl hx)
    simp only [Clight.var_names, List.mem_map] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have := ht p hp
    omega
  have hok := simpl_stmt_ok cfg (SimplLocals.cenv_for f) f.fn_body (fun x hx => by
    cases hm : SimplLocals.VSet.mem x (SimplLocals.cenv_for f) with
    | false => rfl
    | true =>
        have := hv x (mem_cenv_for hm)
        have := hd x hx
        omega)
  obtain ⟨body', hbody⟩ := hok
  unfold SimplLocals.transf_function
  split
  · simp only [hbody]; exact ⟨_, rfl⟩
  · rename_i hn
    exfalso; apply hn
    show CompCert4Lean.Lib.Coqlib.proj_sumbool (CompCert4Lean.Lib.Coqlib.list_disjoint_dec
      CompCert4Lean.Common.AST.ident_eq (Clight.var_names f.fn_params)
      (Clight.var_names f.fn_temps)) = true
    cases hdec : CompCert4Lean.Lib.Coqlib.list_disjoint_dec CompCert4Lean.Common.AST.ident_eq
        (Clight.var_names f.fn_params) (Clight.var_names f.fn_temps) with
    | left _ => rfl
    | right hnd => exact absurd hdisj hnd

/-! ## The predicate -/

/-- Every parameter and local variable of every internal function is below
SimplExpr's first fresh identifier. -/
def FreshIdents (ctx : FreshIdentContext) (p : Csyntax.program) : Prop :=
  ∀ i f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs →
    ∀ x ∈ Csyntax.var_names (f.fn_params ++ f.fn_vars),
      posToNat x < posToNat (first_unused_ident ctx ())

/-- Executable check of `FreshIdents`. -/
def freshIdentsB (ctx : FreshIdentContext) (p : Csyntax.program) : Bool :=
  p.prog_defs.all fun d =>
    match d.2 with
    | Gfun (Ctypes.fundef.Internal f) =>
        (f.fn_params ++ f.fn_vars).all fun v =>
          decide (posToNat v.1 < posToNat (first_unused_ident ctx ()))
    | _ => true

theorem freshIdentsB_iff (ctx : FreshIdentContext) (p : Csyntax.program) :
    freshIdentsB ctx p = true ↔ FreshIdents ctx p := by
  unfold freshIdentsB FreshIdents
  simp only [List.all_eq_true]
  constructor
  · intro h i f hm x hx
    have := h _ hm
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    simp only [Csyntax.var_names, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact this v hv
  · rintro h ⟨i, g⟩ hm
    match g, hm with
    | Gfun (Ctypes.fundef.Internal f), hm =>
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro v hv
        exact h i f hm v.1 (by simp only [Csyntax.var_names, List.mem_map]; exact ⟨v, hv, rfl⟩)
    | Gfun (Ctypes.fundef.External ..), _ => rfl
    | Gvar _, _ => rfl

theorem freshIdentsB_sound {ctx : FreshIdentContext} {p : Csyntax.program}
    (h : freshIdentsB ctx p = true) : FreshIdents ctx p :=
  (freshIdentsB_iff ctx p).mp h

instance (ctx : FreshIdentContext) (p : Csyntax.program) : Decidable (FreshIdents ctx p) :=
  decidable_of_iff _ (freshIdentsB_iff ctx p)

/-- Every internal function of SimplExpr's output is the translation of an
internal function of the source. -/
theorem simplExpr_internal
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {ctx : FreshIdentContext} {p : Csyntax.program} {p1 : Clight.program}
    (H : SimplExpr.transl_program ctx p = .OK p1) :
    ∀ i tf, (i, Gfun (Ctypes.fundef.Internal tf)) ∈ p1.prog_defs →
      ∃ f, (i, Gfun (Ctypes.fundef.Internal f)) ∈ p.prog_defs ∧
        transl_function ctx p.prog_comp_env f = .OK tf := by
  unfold SimplExpr.transl_program at H
  split at H
  · cases H
  · rename_i q hq
    cases H
    intro i tf hm
    unfold transform_partial_program transform_partial_program2 at hq
    split at hq
    · cases hq
    · rename_i defs hdefs
      cases hq
      obtain ⟨fd, hin, hfd⟩ := Backend.RTLtyping.transf_globdefs_mem _ _ _ _ hdefs i _ hm
      cases fd with
      | External _ _ _ _ => simp only [SimplExpr.transl_fundef] at hfd; cases hfd
      | Internal f =>
          simp only [SimplExpr.transl_fundef] at hfd
          split at hfd
          · cases hfd; exact ⟨f, hin, by assumption⟩
          · cases hfd

/-- §7.2: under `FreshIdents`, if SimplExpr succeeds then SimplLocals
succeeds: neither the parameter/temporary assertion nor `check_temp` fires. -/
theorem simplLocals_succeeds
    [c64 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [c32 : CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig) {ctx : FreshIdentContext}
    {p : Csyntax.program} {p1 : Clight.program} (hf : FreshIdents ctx p)
    (H : SimplExpr.transl_program ctx p = .OK p1) :
    ∃ p2, SimplLocals.transf_program cfg p1 = .OK p2 := by
  have hint := simplExpr_internal H
  obtain ⟨defs, hdefs⟩ := transf_globdefs_succeeds
    (fun _ fd => SimplLocals.transf_fundef cfg fd) (fun _ v => (.OK v : res Ctypes.type))
    p1.prog_defs
    (fun i fd hm => by
      cases fd with
      | External _ _ _ _ => exact ⟨_, rfl⟩
      | Internal tf =>
          obtain ⟨f, hin, htf⟩ := hint i tf hm
          obtain ⟨hd, ht, hp, hv⟩ := transl_function_fresh htf
          obtain ⟨tf', h'⟩ := transf_function_ok cfg (lo := posToNat (first_unused_ident ctx ()))
            (by rw [hp, hv]; exact hf i f hin) hd ht
          exact ⟨_, by simp only [SimplLocals.transf_fundef, h']; rfl⟩)
    (fun _ _ _ => ⟨_, rfl⟩)
  unfold SimplLocals.transf_program transform_partial_program transform_partial_program2
  simp only [Ctypes.program_of_program, hdefs]
  exact ⟨_, rfl⟩

end CompCert4Lean.Cfrontend.FrontendFresh
