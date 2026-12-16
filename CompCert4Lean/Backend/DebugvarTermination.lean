import CompCert4Lean.Backend.Debugvar

/-!
# Termination of Debugvar's analysis

CompCert iterates `ana_iter` under a fuel budget (`PrimIter.iterate`, kept
in `Debugvar.lean` as `ana_function_fuel`) and fails when it runs out. The
completeness pipeline's `ana_functionWF` (`ana_function true`) iterates the same rounds with `DebugvarWF.iterate`,
which continues only while the measure below decreases. A round asks for another
round only if it changed a label's state, and every change either gives a
state to a label that had none or replaces a state by a strictly shorter
`join`. So the pair (labels of the code without a state, total length of
their states) decreases lexicographically. `fuel_eq` shows the result is the
one the fuel-bounded iteration returns whenever that iteration finishes.
-/

namespace CompCert4Lean.Backend.Debugvar

open CompCert4Lean.Backend.Linear
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps

namespace Termination

open CompCert4Lean.Foundation.Numbers.Rocq.Coq

open CompCert4Lean.Backend.DebugvarWF (instrLabels codeLabels LexLt)

/-! ## Measure: labels without a state, then total state length

These are `DebugvarWF.unsetCount`, `stateLength` and `μ` at `avail`
(`measure_eq`). -/

def unsetCount (L : List positive) (m : PTree.t avail) : Nat :=
  (L.filter fun l => (PTree.get l m).isNone).length

def stateLength (L : List positive) (m : PTree.t avail) : Nat :=
  (L.map fun l => match PTree.get l m with
    | none => 0
    | some s => List.length s).sum


def LexLe (a b : Nat × Nat) : Prop := LexLt a b ∨ a = b

theorem lexLe_refl (a : Nat × Nat) : LexLe a a := .inr rfl

theorem lexLt_of_lt_le {a b c : Nat × Nat} (h1 : LexLt a b) (h2 : LexLe b c) : LexLt a c := by
  rcases h2 with h2 | rfl
  · unfold LexLt at *; omega
  · exact h1

theorem lexLt_of_le_lt {a b c : Nat × Nat} (h1 : LexLe a b) (h2 : LexLt b c) : LexLt a c := by
  rcases h1 with h1 | rfl
  · unfold LexLt at *; omega
  · exact h2

def μ (L : List positive) (m : PTree.t avail) : Nat × Nat := (unsetCount L m, stateLength L m)

theorem lexLe_trans {a b c : Nat × Nat} (h1 : LexLe a b) (h2 : LexLe b c) : LexLe a c := by
  rcases h1 with h1 | rfl
  · exact .inl (lexLt_of_lt_le h1 h2)
  · exact h2


theorem get_set (lbl l : positive) (x : avail) (m : PTree.t avail) :
    PTree.get l (PTree.set lbl x m) = if l = lbl then some x else PTree.get l m := by
  rw [show PTree.get l (PTree.set lbl x m) = _ from PTree.gsspec_proof l lbl x m]
  cases CompCert4Lean.Lib.Coqlib.peq l lbl <;> simp_all

/-- Setting a label that had no state removes it from the unset count. -/
theorem unset_set_fresh (lbl : positive) (x : avail) (m : PTree.t avail) (hnone : PTree.get lbl m = none) :
    ∀ L : List positive, unsetCount L (PTree.set lbl x m) ≤ unsetCount L m ∧
      (lbl ∈ L → unsetCount L (PTree.set lbl x m) < unsetCount L m)
  | [] => ⟨Nat.le_refl _, fun h => nomatch h⟩
  | l :: L => by
      obtain ⟨ih1, ih2⟩ := unset_set_fresh lbl x m hnone L
      unfold unsetCount at *
      simp only [get_set] at ih1 ih2 ⊢
      by_cases hl : l = lbl
      · subst hl
        simp only [List.filter_cons, hnone, ite_true, Option.isNone_some, Option.isNone_none,
          Bool.false_eq_true, ite_false, List.length_cons]
        exact ⟨by omega, fun _ => by omega⟩
      · simp only [List.filter_cons, hl, ite_false]
        split
        · simp only [List.length_cons]
          refine ⟨by omega, fun h => ?_⟩
          cases h with
          | head => exact absurd rfl hl
          | tail _ h => have := ih2 h; omega
        · refine ⟨ih1, fun h => ?_⟩
          cases h with
          | head => exact absurd rfl hl
          | tail _ h => exact ih2 h

/-- Replacing a state by a shorter one keeps the unset count and lowers the
total length. -/
theorem set_shorter (lbl : positive) (x s2 : avail) (m : PTree.t avail) (hs2 : PTree.get lbl m = some s2)
    (hlen : (x : List (ident × debuginfo)).length < (s2 : List (ident × debuginfo)).length) :
    ∀ L : List positive, unsetCount L (PTree.set lbl x m) = unsetCount L m ∧
      stateLength L (PTree.set lbl x m) ≤ stateLength L m ∧
      (lbl ∈ L → stateLength L (PTree.set lbl x m) < stateLength L m)
  | [] => ⟨rfl, Nat.le_refl _, fun h => nomatch h⟩
  | l :: L => by
      obtain ⟨ih1, ih2, ih3⟩ := set_shorter lbl x s2 m hs2 hlen L
      unfold unsetCount stateLength at *
      simp only [get_set] at ih1 ih2 ih3 ⊢
      by_cases hl : l = lbl
      · subst hl
        simp only [List.filter_cons, List.map_cons, List.sum_cons, ite_true, hs2,
          Option.isNone_some, Bool.false_eq_true, ite_false]
        exact ⟨ih1, by omega, fun _ => by omega⟩
      · simp only [List.filter_cons, List.map_cons, List.sum_cons, hl, ite_false]
        refine ⟨by split <;> simp [ih1], by omega, fun h => ?_⟩
        cases h with
        | head => exact absurd rfl hl
        | tail _ h => have := ih3 h; omega

/-! ## `join` only shrinks the state it is joined into -/

theorem join_sublist : ∀ (s1 s2 : avail),
    List.Sublist (join s1 s2 : List (ident × debuginfo)) (s2 : List (ident × debuginfo))
  | [], s2 => by rw [join.eq_1]; exact List.nil_sublist _
  | _ :: _, [] => by rw [join.eq_2]; exact List.Sublist.refl _
  | (v1, i1) :: rest1, (v2, i2) :: rest2 => by
      rw [join.eq_3]
      split
      · rename_i hc
        have hv : v1 = v2 := (PArith.BinPos.Pos.compare_eq_iff v1 v2).mp hc
        split
        · rename_i h _
          subst hv; subst h
          exact (join_sublist rest1 rest2).cons_cons _
        · exact (join_sublist rest1 rest2).cons _
      · exact join_sublist rest1 _
      · exact (join_sublist _ rest2).cons _
termination_by s1 s2 => s1.length + s2.length

/-! ## A round never increases the measure, and strictly lowers it if it
changes anything -/

/-- `r` is no larger than `st`, and if `r` reports a change then `st` did or
the measure dropped. -/
def Prog (L : List positive) (r st : labelmap) : Prop :=
  LexLe (μ L r.1) (μ L st.1) ∧ (r.2 = true → st.2 = true ∨ LexLt (μ L r.1) (μ L st.1))

theorem prog_refl (L : List positive) (st : labelmap) : Prog L st st :=
  ⟨lexLe_refl _, fun h => .inl h⟩

theorem prog_trans {L : List positive} {a b c : labelmap} (h1 : Prog L a b) (h2 : Prog L b c) :
    Prog L a c := by
  refine ⟨lexLe_trans h1.1 h2.1, fun ha => ?_⟩
  rcases h1.2 ha with hb | hlt
  · rcases h2.2 hb with hc | hlt2
    · exact .inl hc
    · exact .inr (lexLt_of_le_lt h1.1 hlt2)
  · exact .inr (lexLt_of_lt_le hlt h2.1)

theorem update_label_prog (L : List positive) (lbl : positive) (hl : lbl ∈ L) (s : avail) (lm : labelmap) :
    Prog L (update_label lbl s lm).1 lm := by
  unfold update_label get_label
  split
  · rename_i hnone
    have := unset_set_fresh lbl s lm.1 hnone L
    have hlt : LexLt (μ L (PTree.set lbl s lm.1)) (μ L lm.1) := .inl (this.2 hl)
    exact ⟨.inl hlt, fun _ => .inr hlt⟩
  · rename_i s2 hs2
    dsimp only
    split
    · exact prog_refl L lm
    · rename_i hne _
      have hsub := join_sublist s s2
      have hlen : (join s s2 : List (ident × debuginfo)).length <
          (s2 : List (ident × debuginfo)).length := by
        exact Nat.lt_of_le_of_ne hsub.length_le (fun heq => hne (hsub.eq_of_length heq))
      have := set_shorter lbl (join s s2) s2 lm.1 hs2 hlen L
      have hlt : LexLt (μ L (PTree.set lbl (join s s2) lm.1)) (μ L lm.1) :=
        .inr ⟨this.1, this.2.2 hl⟩
      exact ⟨.inl hlt, fun _ => .inr hlt⟩

theorem update_labels_prog (L : List positive) :
    ∀ (lbls : List positive), (∀ l ∈ lbls, l ∈ L) → ∀ (s : avail) (lm : labelmap),
      Prog L (update_labels lbls s lm) lm
  | [], _, _, lm => prog_refl L lm
  | l :: rest, hl, s, lm =>
      prog_trans (update_labels_prog L rest (fun x hx => hl x (List.mem_cons_of_mem _ hx)) s _)
        (update_label_prog L l (hl l List.mem_cons_self) s lm)

theorem transfer_prog (cfg) (L : List positive) (lm : labelmap) (before : Option avail)
    (i : instruction) (hi : ∀ l ∈ instrLabels i, l ∈ L) :
    Prog L (transfer cfg lm before i).1 lm := by
  cases before with
  | none => cases i <;> exact prog_refl L lm
  | some s =>
      cases i with
      | Llabel lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Lgoto lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Lcond _ _ lbl => exact update_label_prog L lbl (hi lbl List.mem_cons_self) s lm
      | Ljumptable _ lbls => exact update_labels_prog L lbls hi s lm
      | _ => exact prog_refl L lm

theorem ana_code_prog (cfg) (L : List positive) :
    ∀ (c : List instruction), (∀ l ∈ codeLabels c, l ∈ L) → ∀ (lm : labelmap) (before : Option avail),
      Prog L (ana_code cfg lm before c) lm
  | [], _, lm, _ => prog_refl L lm
  | i :: rest, hc, lm, before => by
      simp only [ana_code]
      exact prog_trans
        (ana_code_prog cfg L rest (fun l hl => hc l (List.mem_append_right _ hl)) _ _)
        (transfer_prog cfg L lm before i (fun l hl => hc l (List.mem_append_left _ hl)))

/-- Each round that asks for another round lowers the measure. -/
theorem ana_iter_decr (cfg) (c : code) (a a' : labelmap) (h : ana_iter cfg c a = .inr a') :
    LexLt (μ (codeLabels c) a'.1) (μ (codeLabels c) a.1) := by
  unfold ana_iter at h
  dsimp only at h
  split at h
  · rename_i hflag
    cases h
    have := ana_code_prog cfg (codeLabels c) c (fun l hl => hl) (a.1, false) (some top)
    rcases this.2 hflag with hfalse | hlt
    · cases hfalse
    · exact hlt
  · cases h

/-! ## The iteration -/

/-- Debugvar's measure on label maps. -/
def measure (c : code) (lm : labelmap) : Nat × Nat := μ (codeLabels c) lm.1

theorem measure_eq (c : code) (lm : labelmap) :
    measure c lm = CompCert4Lean.Backend.DebugvarWF.μ (fun s : avail => List.length s)
      (codeLabels c) lm.1 := by
  unfold measure μ CompCert4Lean.Backend.DebugvarWF.μ stateLength
    CompCert4Lean.Backend.DebugvarWF.stateLength
  congr 3
  funext l
  generalize PTree.get l lm.1 = o
  cases o <;> rfl

/-- The analysis by fuel-free iteration of the same round function. -/
def iterate (cfg : CompCert4Lean.Config.CompilerConfig) (c : code) (lm : labelmap) : labelmap :=
  CompCert4Lean.Backend.DebugvarWF.iterate (ana_iter cfg c)
    (fun lm => CompCert4Lean.Backend.DebugvarWF.μ (fun s : avail => List.length s)
      (codeLabels c) lm.1) lm

def ord (c : code) (a' a : labelmap) : Prop :=
  Prod.Lex (· < ·) (· < ·) (measure c a') (measure c a)

theorem ord_wf (c : code) : WellFounded (ord c) :=
  InvImage.wf (measure c) (WellFoundedRelation.wf (α := Nat × Nat))

theorem ana_iter_ord (cfg) (c : code) (a a' : labelmap) (h : ana_iter cfg c a = .inr a') :
    ord c a' a :=
  CompCert4Lean.Backend.DebugvarWF.lexLt_lex (ana_iter_decr cfg c a a' h)

/-- The measure check never stops the iteration early. -/
theorem iterate_unfold (cfg) (c : code) (lm : labelmap) :
    iterate cfg c lm = match ana_iter cfg c lm with
      | .inl b => b
      | .inr lm' => iterate cfg c lm' := by
  unfold iterate
  rw [CompCert4Lean.Backend.DebugvarWF.iterate_eq]
  cases h : ana_iter cfg c lm with
  | inl b => rfl
  | inr lm' =>
      dsimp only
      rw [← measure_eq, ← measure_eq]
      exact ite_eq_left_of_eq_true _ _ (eq_true (ana_iter_decr cfg c lm lm' h))

/-- Wherever the fuel-bounded analysis finishes, the well-founded one returns
the same label map. -/
theorem iterNat_eq (cfg) (c : code) :
    ∀ (n : Nat) (lm r : labelmap),
      CompCert4Lean.Lib.Iteration.PrimIter.iterNat labelmap labelmap (ana_iter cfg c) n lm = some r →
      iterate cfg c lm = r
  | 0, _, _, h => by simp [CompCert4Lean.Lib.Iteration.PrimIter.iterNat] at h
  | n + 1, lm, r, h => by
      rw [iterate_unfold]
      simp only [CompCert4Lean.Lib.Iteration.PrimIter.iterNat] at h
      split at h
      · rename_i b hb; rw [hb]; cases h; rfl
      · rename_i lm' hlm'; rw [hlm']; exact iterNat_eq cfg c n lm' r h

theorem fuel_eq (cfg) (c : code) (lm r : labelmap)
    (h : CompCert4Lean.Lib.Iteration.PrimIter.iterate labelmap labelmap (ana_iter cfg c) lm = some r) :
    iterate cfg c lm = r := by
  rw [CompCert4Lean.Lib.Iteration.PrimIter.iterate_eq_iterateNative] at h
  exact iterNat_eq cfg c _ lm r h

end Termination

theorem ana_function_eq (cfg : CompCert4Lean.Config.CompilerConfig) (f : function) :
    ana_function true cfg f = some (Termination.iterate cfg f.fn_code (PTree.empty _, false)) := rfl

theorem ana_function_fuel_eq (cfg : CompCert4Lean.Config.CompilerConfig) (f : function)
    (lm : labelmap) (h : ana_function_fuel cfg f = some lm) : ana_function true cfg f = some lm :=
  congrArg some (Termination.fuel_eq cfg f.fn_code _ lm h)

theorem ana_function_isSome (cfg : CompCert4Lean.Config.CompilerConfig) (f : function) :
    (ana_function true cfg f).isSome = true := rfl

end CompCert4Lean.Backend.Debugvar
