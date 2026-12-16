import CompCert4Lean.Backend.AllocationComplete

/-!
# Monotonicity of the allocation checker

Removing equations never makes the checker's transfer functions fail, and
never enlarges their results. This module proves `TransferMonotone` for every
block shape and `EntryAntitone`, which makes `budget_of_check_function`
unconditional (`budget_of_check_function'`).

The core is an exact characterisation of the renaming folds `subst_reg`,
`subst_reg_kind` and `subst_loc` (`renameFold_mem`), together with
antitonicity of every Boolean check the checker performs.
-/

namespace CompCert4Lean.Backend.AllocationComplete

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Lists.SetoidList
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Errors
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend.Registers
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-! ## Membership -/

theorem mem_add_equation (x q : equation) (e : eqs) :
    EqSet.In q (add_equation x e).eqs1 ↔ q = x ∨ EqSet.In q e.eqs1 := by
  constructor
  · intro h
    by_cases hq : q = x
    · exact Or.inl hq
    · exact Or.inr (EqSet.add_3 e.eqs1 x q (fun h' => hq h'.symm) h)
  · rintro (h | h)
    · exact EqSet.add_1 e.eqs1 x q h.symm
    · exact EqSet.add_2 e.eqs1 x q h

theorem mem_remove_equation (x q : equation) (e : eqs) :
    EqSet.In q (remove_equation x e).eqs1 ↔ q ≠ x ∧ EqSet.In q e.eqs1 := by
  constructor
  · intro h
    refine ⟨fun hq => ?_, EqSet.remove_3 e.eqs1 x q h⟩
    exact EqSet.remove_1 e.eqs1 x q hq.symm h
  · rintro ⟨hq, h⟩
    exact EqSet.remove_2 e.eqs1 x q (fun h' => hq h'.symm) h

theorem mem2_iff (q : equation) (e : eqs) : EqSet2.In q e.eqs2 ↔ EqSet.In q e.eqs1 :=
  e.eqs_same q

theorem EqsLe.add {e e' : eqs} (x : equation) (h : EqsLe e e') :
    EqsLe (add_equation x e) (add_equation x e') := by
  intro q hq
  rcases (mem_add_equation x q e).1 hq with hq | hq
  · exact (mem_add_equation x q e').2 (Or.inl hq)
  · exact (mem_add_equation x q e').2 (Or.inr (h q hq))

theorem EqsLe.remove {e e' : eqs} (x : equation) (h : EqsLe e e') :
    EqsLe (remove_equation x e) (remove_equation x e') := by
  intro q hq
  obtain ⟨hne, hq⟩ := (mem_remove_equation x q e).1 hq
  exact (mem_remove_equation x q e').2 ⟨hne, h q hq⟩

theorem inA_eq_iff {A : Type} (x : A) (l : List A) : InA (· = ·) x l ↔ x ∈ l := by
  rw [InA_alt]
  constructor
  · rintro ⟨y, rfl, hy⟩; exact hy
  · intro h; exact ⟨x, rfl, h⟩

theorem noDupA_eq {A : Type} : ∀ {l : List A}, NoDupA (· = ·) l → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, .cons hx hl =>
      List.nodup_cons.2 ⟨fun hm => hx ((inA_eq_iff x l).2 hm), noDupA_eq hl⟩

/-! ## Renaming folds

`renameFold c img L e` processes the list `L` from left to right; each element
`q` with `c q` is removed and `img q` is added. If the image of a selected
element is never a *different* selected element of `L`, the result is
characterised exactly. -/

def renameStep (c : equation → Bool) (img : equation → equation)
    (out : eqs) (q : equation) : eqs :=
  if c q then add_equation (img q) (remove_equation q out) else out

theorem renameFold_mem (c : equation → Bool) (img : equation → equation) (e : eqs) :
    ∀ (L P : List equation) (out : eqs),
      (L.reverse ++ P).Nodup →
      (∀ q ∈ L ++ P, ∀ q' ∈ L ++ P, c q = true → c q' = true → img q = q' → q' = q) →
      (∀ x : equation, EqSet.In x out.eqs1 ↔
        (EqSet.In x e.eqs1 ∧ ¬ (x ∈ L ∧ c x = true)) ∨ ∃ q ∈ L, c q = true ∧ x = img q) →
      ∀ x : equation, EqSet.In x (P.foldl (renameStep c img) out).eqs1 ↔
        (EqSet.In x e.eqs1 ∧ ¬ (x ∈ L ++ P ∧ c x = true)) ∨
          ∃ q ∈ L ++ P, c q = true ∧ x = img q := by
  intro L P
  induction P generalizing L with
  | nil =>
      intro out _ _ hout x
      simpa using hout x
  | cons y P ih =>
      intro out hnd himg hout
      have hmid : (y :: (L.reverse ++ P)).Nodup := (List.perm_middle.nodup_iff).1 hnd
      have hnd' : ((L ++ [y]).reverse ++ P).Nodup := by simpa using hmid
      have himg' : ∀ q ∈ (L ++ [y]) ++ P, ∀ q' ∈ (L ++ [y]) ++ P,
          c q = true → c q' = true → img q = q' → q' = q := by
        intro q hq q' hq'; exact himg q (by simpa using hq) q' (by simpa using hq')
      have hyL : y ∉ L := by
        intro hy
        exact (List.nodup_cons.1 hmid).1 (List.mem_append_left _ (List.mem_reverse.2 hy))
      have := ih (L ++ [y]) (renameStep c img out y) hnd' himg' ?_
      · intro x; simpa using this x
      intro x
      unfold renameStep
      by_cases hcy : c y = true
      · simp only [hcy, ite_true]
        rw [mem_add_equation, mem_remove_equation, hout x]
        constructor
        · rintro (hx | ⟨hxy, hx | ⟨q, hq, hcq, rfl⟩⟩)
          · exact Or.inr ⟨y, by simp, hcy, hx⟩
          · refine Or.inl ⟨hx.1, ?_⟩
            rintro ⟨hm, hc⟩
            rcases List.mem_append.1 hm with hm | hm
            · exact hx.2 ⟨hm, hc⟩
            · exact hxy (by simpa using hm)
          · exact Or.inr ⟨q, by simp [hq], hcq, rfl⟩
        · rintro (⟨hx, hn⟩ | ⟨q, hq, hcq, rfl⟩)
          · by_cases hxy : x = y
            · subst hxy; exact absurd ⟨by simp, hcy⟩ hn
            · refine Or.inr ⟨hxy, Or.inl ⟨hx, fun ⟨hm, hc⟩ => hn ⟨by simp [hm], hc⟩⟩⟩
          · rcases List.mem_append.1 hq with hq | hq
            · by_cases hiy : img q = y
              · exact Or.inl (by
                  have := himg q (by simp [hq]) y (by simp) hcq hcy hiy
                  subst this; exact absurd hq hyL)
              · exact Or.inr ⟨hiy, Or.inr ⟨q, hq, hcq, rfl⟩⟩
            · have : q = y := by simpa using hq
              subst this; exact Or.inl rfl
      · have hcy' : c y = false := by simpa using hcy
        simp only [hcy', Bool.false_eq_true, ite_false]
        rw [hout x]
        constructor
        · rintro (⟨hx, hn⟩ | ⟨q, hq, hcq, rfl⟩)
          · refine Or.inl ⟨hx, fun ⟨hm, hc⟩ => ?_⟩
            rcases List.mem_append.1 hm with hm | hm
            · exact hn ⟨hm, hc⟩
            · have : x = y := by simpa using hm
              subst this; rw [hcy'] at hc; cases hc
          · exact Or.inr ⟨q, by simp [hq], hcq, rfl⟩
        · rintro (⟨hx, hn⟩ | ⟨q, hq, hcq, rfl⟩)
          · exact Or.inl ⟨hx, fun ⟨hm, hc⟩ => hn ⟨by simp [hm], hc⟩⟩
          · rcases List.mem_append.1 hq with hq | hq
            · exact Or.inr ⟨q, hq, hcq, rfl⟩
            · have : q = y := by simpa using hq
              subst this; rw [hcy'] at hcq; cases hcq

/-- Exact characterisation of a renaming fold over a duplicate-free list. -/
theorem renameFold_charact (c : equation → Bool) (img : equation → equation) (e : eqs)
    (L : List equation) (hnd : L.Nodup)
    (himg : ∀ q ∈ L, ∀ q' ∈ L, c q = true → c q' = true → img q = q' → q' = q) (x : equation) :
    EqSet.In x (L.foldl (renameStep c img) e).eqs1 ↔
      (EqSet.In x e.eqs1 ∧ ¬ (x ∈ L ∧ c x = true)) ∨ ∃ q ∈ L, c q = true ∧ x = img q := by
  have := renameFold_mem c img e [] L e (by simpa using hnd) (by simpa using himg)
    (fun x : equation => by simp) x
  simpa using this

/-! ## `subst_reg`, `subst_reg_kind`, `subst_loc` -/

private theorem eqset_elements_nodup (s : EqSet.t) : (EqSet.elements s).Nodup :=
  noDupA_eq (EqSet.elements_3w s)

private theorem eqset2_elements_nodup (s : EqSet2.t) : (EqSet2.elements s).Nodup :=
  noDupA_eq (EqSet2.elements_3w s)

private theorem eqset_mem_elements (s : EqSet.t) (q : equation) :
    q ∈ EqSet.elements s ↔ EqSet.In q s :=
  ⟨fun h => EqSet.elements_2 s q ((inA_eq_iff _ _).2 h),
   fun h => (inA_eq_iff _ _).1 (EqSet.elements_1 s q h)⟩

private theorem eqset2_mem_elements (s : EqSet2.t) (q : equation) :
    q ∈ EqSet2.elements s ↔ EqSet2.In q s :=
  ⟨fun h => EqSet2.elements_2 s q ((inA_eq_iff _ _).2 h),
   fun h => (inA_eq_iff _ _).1 (EqSet2.elements_1 s q h)⟩

theorem mem_reg_between (r : reg) (e : eqs) (q : equation) :
    q ∈ (EqSet.elements (EqSet.elements_between (select_reg_l r) (select_reg_h r) e.eqs1) :
      List equation) ↔
      EqSet.In q e.eqs1 ∧ q.ereg = r := by
  rw [eqset_mem_elements]
  exact Allocproof.in_elements_between_1 r e.eqs1 q

theorem mem_loc_between (l : loc) (e : eqs) (q : equation) :
    q ∈ (EqSet2.elements (EqSet2.elements_between (select_loc_l l) (select_loc_h l) e.eqs2) :
      List equation) ↔
      EqSet.In q e.eqs1 ∧ ¬ Loc.diff l q.eloc := by
  refine (eqset2_mem_elements _ q).trans ?_
  refine (EqSet2.elements_between_iff_proof (select_loc_l l) (select_loc_h l)
      (Allocproof.select_loc_l_monotone l) (Allocproof.select_loc_h_monotone l) q e.eqs2).trans ?_
  rw [show EqSet2.In (q : EqSet2.E.t) e.eqs2 ↔ EqSet.In q e.eqs1 from mem2_iff q e]
  constructor
  · rintro ⟨hm, hl, hh⟩
    refine ⟨hm, fun hd => ?_⟩
    rcases (Allocproof.select_loc_charact l q).2 hd with h | h
    · rw [hl] at h; cases h
    · rw [hh] at h; cases h
  · rintro ⟨hm, hd⟩
    refine ⟨hm, ?_, ?_⟩
    · cases h : select_loc_l l q
      · exact absurd ((Allocproof.select_loc_charact l q).1 (Or.inl h)) hd
      · rfl
    · cases h : select_loc_h l q
      · exact absurd ((Allocproof.select_loc_charact l q).1 (Or.inr h)) hd
      · rfl

private theorem eq_with_ereg (q : equation) : ({ q with ereg := q.ereg } : equation) = q := by
  cases q; rfl

private theorem eq_with_eloc (q : equation) : ({ q with eloc := q.eloc } : equation) = q := by
  cases q; rfl

theorem subst_reg_charact (r1 r2 : reg) (e : eqs) (x : equation) :
    EqSet.In x (subst_reg r1 r2 e).eqs1 ↔
      (EqSet.In x e.eqs1 ∧ x.ereg ≠ r1) ∨
        ∃ q, (EqSet.In q e.eqs1 ∧ q.ereg = r1) ∧ x = { q with ereg := r2 } := by
  let L : List equation :=
    EqSet.elements (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) e.eqs1)
  have hfold : subst_reg r1 r2 e =
      L.foldl (renameStep (fun _ => true) (fun q => { q with ereg := r2 })) e := by
    unfold subst_reg
    exact EqSet.fold_1 _ _ _ _
  have hmem := mem_reg_between r1 e
  rw [hfold, renameFold_charact _ _ e L (eqset_elements_nodup _)]
  · constructor
    · rintro (⟨hx, hn⟩ | ⟨q, hq, -, rfl⟩)
      · exact Or.inl ⟨hx, fun h => hn ⟨(hmem x).2 ⟨hx, h⟩, rfl⟩⟩
      · exact Or.inr ⟨q, (hmem q).1 hq, rfl⟩
    · rintro (⟨hx, hn⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨hx, fun h => hn ((hmem x).1 h.1).2⟩
      · exact Or.inr ⟨q, (hmem q).2 hq, rfl, rfl⟩
  · intro q hq q' hq' _ _ himg
    have h1 := ((hmem q).1 hq).2
    have h2 := ((hmem q').1 hq').2
    have : r2 = r1 := by rw [← h2, ← himg]
    subst this
    rw [← himg]
    cases q
    simp only at h1
    subst h1
    rfl

theorem subst_reg_mono (r1 r2 : reg) {e e' : eqs} (h : EqsLe e e') :
    EqsLe (subst_reg r1 r2 e) (subst_reg r1 r2 e') := by
  intro x hx
  refine (subst_reg_charact r1 r2 e' x).2 ?_
  rcases (subst_reg_charact r1 r2 e x).1 hx with ⟨hx, hn⟩ | ⟨q, ⟨hq, hr⟩, hxq⟩
  · exact Or.inl ⟨h x hx, hn⟩
  · exact Or.inr ⟨q, ⟨h q hq, hr⟩, hxq⟩

theorem subst_reg_kind_charact (r1 : reg) (k1 : equation_kind) (r2 : reg) (k2 : equation_kind)
    (e : eqs) (x : equation) :
    EqSet.In x (subst_reg_kind r1 k1 r2 k2 e).eqs1 ↔
      (EqSet.In x e.eqs1 ∧ ¬ (x.ereg = r1 ∧ x.ekind = k1)) ∨
        ∃ q, (EqSet.In q e.eqs1 ∧ q.ereg = r1 ∧ q.ekind = k1) ∧
          x = { ekind := k2, ereg := r2, eloc := q.eloc } := by
  let L : List equation :=
    EqSet.elements (EqSet.elements_between (select_reg_l r1) (select_reg_h r1) e.eqs1)
  have hfold : subst_reg_kind r1 k1 r2 k2 e =
      L.foldl (renameStep (fun q => decide (q.ekind = k1))
        (fun q => { ekind := k2, ereg := r2, eloc := q.eloc })) e := by
    unfold subst_reg_kind
    refine (EqSet.fold_1 _ _ _ _).trans ?_
    congr 1
    funext out q
    unfold renameStep
    cases IndexedEqKind.eq q.ekind k1 with
    | left hk => exact (if_pos rfl).trans (if_pos (by simp [hk])).symm
    | right hk => exact (if_neg (fun h' => nomatch h')).trans (if_neg (by simp [hk])).symm
  have hmem := mem_reg_between r1 e
  rw [hfold, renameFold_charact _ _ e L (eqset_elements_nodup _)]
  · constructor
    · rintro (⟨hx, hn⟩ | ⟨q, hq, hc, rfl⟩)
      · exact Or.inl ⟨hx, fun ⟨h1, h2⟩ => hn ⟨(hmem x).2 ⟨hx, h1⟩, by simp [h2]⟩⟩
      · exact Or.inr ⟨q, ⟨((hmem q).1 hq).1, ((hmem q).1 hq).2, by simpa using hc⟩, rfl⟩
    · rintro (⟨hx, hn⟩ | ⟨q, ⟨hq, hr, hk⟩, rfl⟩)
      · exact Or.inl ⟨hx, fun ⟨h1, h2⟩ => hn ⟨((hmem x).1 h1).2, by simpa using h2⟩⟩
      · exact Or.inr ⟨q, (hmem q).2 ⟨hq, hr⟩, by simp [hk], rfl⟩
  · intro q hq q' hq' hc hc' himg
    have h1 := ((hmem q).1 hq).2
    have h2 := ((hmem q').1 hq').2
    have hk : q.ekind = k1 := by simpa using hc
    have hk' : q'.ekind = k1 := by simpa using hc'
    rw [← himg]
    cases q
    simp only at h1 hk
    subst h1; subst hk
    cases q'
    simp only at h2 hk'
    subst h2; subst hk'
    simp only [equation.mk.injEq] at himg
    obtain ⟨rfl, rfl, -⟩ := himg
    rfl

theorem subst_reg_kind_mono (r1 : reg) (k1 : equation_kind) (r2 : reg) (k2 : equation_kind)
    {e e' : eqs} (h : EqsLe e e') :
    EqsLe (subst_reg_kind r1 k1 r2 k2 e) (subst_reg_kind r1 k1 r2 k2 e') := by
  intro x hx
  refine (subst_reg_kind_charact r1 k1 r2 k2 e' x).2 ?_
  rcases (subst_reg_kind_charact r1 k1 r2 k2 e x).1 hx with ⟨hx, hn⟩ | ⟨q, ⟨hq, hr⟩, hxq⟩
  · exact Or.inl ⟨h x hx, hn⟩
  · exact Or.inr ⟨q, ⟨h q hq, hr⟩, hxq⟩

/-- The step of `subst_loc`, with `none` absorbing. -/
def substLocStep (l1 l2 : loc) (o : Option eqs) (q : equation) : Option eqs :=
  match o with
  | none => none
  | some current =>
      if decide (l1 = q.eloc) then
        some (add_equation { q with eloc := l2 } (remove_equation q current))
      else none

theorem substLocFold_none (l1 l2 : loc) :
    ∀ L : List equation, L.foldl (substLocStep l1 l2) none = none
  | [] => rfl
  | _ :: L => substLocFold_none l1 l2 L

theorem substLocFold_all (l1 l2 : loc) :
    ∀ (L : List equation) (cur r : eqs), L.foldl (substLocStep l1 l2) (some cur) = some r →
      ∀ q ∈ L, l1 = q.eloc
  | [], _, _, _ => by simp
  | y :: L, cur, r, h => by
      simp only [List.foldl] at h
      by_cases hy : l1 = y.eloc
      · have hs : substLocStep l1 l2 (some cur) y =
            some (add_equation { y with eloc := l2 } (remove_equation y cur)) := by
          simp [substLocStep, hy]
        rw [hs] at h
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hy
        · exact substLocFold_all l1 l2 L _ r h q hq
      · have hs : substLocStep l1 l2 (some cur) y = none := by
          simp [substLocStep, hy]
        rw [hs, substLocFold_none] at h
        cases h

theorem substLocFold_eq (l1 l2 : loc) :
    ∀ (L : List equation) (cur : eqs), (∀ q ∈ L, l1 = q.eloc) →
      L.foldl (substLocStep l1 l2) (some cur) =
        some (L.foldl (renameStep (fun _ => true) (fun q => { q with eloc := l2 })) cur)
  | [], _, _ => rfl
  | y :: L, cur, h => by
      simp only [List.foldl]
      have hy := h y (List.mem_cons_self ..)
      have hs : substLocStep l1 l2 (some cur) y =
          some (add_equation { y with eloc := l2 } (remove_equation y cur)) := by
        simp [substLocStep, hy]
      rw [hs]
      exact substLocFold_eq l1 l2 L _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem subst_loc_fold (l1 l2 : loc) (e : eqs) :
    subst_loc l1 l2 e =
      (EqSet2.elements (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2) :
        List equation).foldl (substLocStep l1 l2) (some e) := by
  unfold subst_loc
  exact EqSet2.fold_1 _ _ _ _

theorem subst_loc_mono (l1 l2 : loc) {e e' r' : eqs} (h : EqsLe e e')
    (h' : subst_loc l1 l2 e' = some r') :
    ∃ r, subst_loc l1 l2 e = some r ∧ EqsLe r r' := by
  let img : equation → equation := fun q => { q with eloc := l2 }
  let L : List equation :=
    EqSet2.elements (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e.eqs2)
  let L' : List equation :=
    EqSet2.elements (EqSet2.elements_between (select_loc_l l1) (select_loc_h l1) e'.eqs2)
  have hmem := mem_loc_between l1 e
  have hmem' := mem_loc_between l1 e'
  rw [subst_loc_fold] at h'
  have hall' := substLocFold_all l1 l2 L' e' r' h'
  have hall : ∀ q ∈ L, l1 = q.eloc := by
    intro q hq
    obtain ⟨hq, hd⟩ := (hmem q).1 hq
    exact hall' q ((hmem' q).2 ⟨h q hq, hd⟩)
  rw [substLocFold_eq l1 l2 L' e' hall'] at h'
  cases h'
  refine ⟨_, (subst_loc_fold l1 l2 e).trans (substLocFold_eq l1 l2 L e hall), ?_⟩
  have himg : ∀ (L : List equation), (∀ q ∈ L, l1 = q.eloc) →
      ∀ q ∈ L, ∀ q' ∈ L, (fun _ => true) q = true → (fun _ => true) q' = true →
        img q = q' → q' = q := by
    intro L hL q hq q' hq' _ _ hi
    have h1 := hL q hq
    have h2 := hL q' hq'
    rw [← hi]
    cases q
    simp only at h1
    subst h1
    have : l2 = q'.eloc := by rw [← hi]
    rw [← h2] at this
    subst this
    rfl
  intro x hx
  have hc := (renameFold_charact _ img e L (eqset2_elements_nodup _) (himg L hall) x).1 hx
  refine (renameFold_charact _ img e' L' (eqset2_elements_nodup _) (himg L' hall') x).2 ?_
  rcases hc with ⟨hx, hn⟩ | ⟨q, hq, hc, hxq⟩
  · refine Or.inl ⟨h x hx, fun ⟨hm, _⟩ => hn ⟨(hmem x).2 ⟨hx, ((hmem' x).1 hm).2⟩, rfl⟩⟩
  · obtain ⟨hq, hd⟩ := (hmem q).1 hq
    exact Or.inr ⟨q, (hmem' q).2 ⟨h q hq, hd⟩, hc, hxq⟩

/-! ## Antitone checks -/

/-- A Boolean check that keeps holding when equations are removed. -/
def Antitone (g : eqs → Bool) : Prop :=
  ∀ e e', EqsLe e e' → g e' = true → g e = true

/-- A pure transformation monotone in the equation set. -/
def MapMono (g : eqs → eqs) : Prop :=
  ∀ e e', EqsLe e e' → EqsLe (g e) (g e')

/-- An optional step that keeps succeeding, with a smaller result, when
equations are removed. -/
def StepMono (st : eqs → Option eqs) : Prop :=
  ∀ e e' r', EqsLe e e' → st e' = some r' → ∃ r, st e = some r ∧ EqsLe r r'

theorem Antitone.and {g h : eqs → Bool} (hg : Antitone g) (hh : Antitone h) :
    Antitone (fun e => g e && h e) := by
  intro e e' hle hx
  simp only [Bool.and_eq_true] at hx ⊢
  exact ⟨hg e e' hle hx.1, hh e e' hle hx.2⟩

theorem Antitone.or_const {g : eqs → Bool} (b : Bool) (hg : Antitone g) :
    Antitone (fun e => b || g e) := by
  intro e e' hle hx
  cases b
  · simpa using hg e e' hle (by simpa using hx)
  · rfl

theorem Antitone.const (b : Bool) : Antitone (fun _ => b) := fun _ _ _ h => h

theorem Antitone.all {α : Type} (l : List α) (g : α → eqs → Bool) (hg : ∀ a, Antitone (g a)) :
    Antitone (fun e => l.all (fun a => g a e)) := by
  intro e e' hle hx
  simp only [List.all_eq_true] at hx ⊢
  exact fun a ha => hg a e e' hle (hx a ha)

theorem reg_unconstrained_anti (r : reg) : Antitone (reg_unconstrained r) := by
  intro e e' hle hx
  unfold reg_unconstrained at hx ⊢
  cases hm : EqSet.mem_between (select_reg_l r) (select_reg_h r) e.eqs1
  · rfl
  · obtain ⟨q, hq, hl, hh⟩ := Lib.FSetAVLplus.Make.mem_between_1 _ _ _ _ hm
    have : EqSet.mem_between (select_reg_l r) (select_reg_h r) e'.eqs1 = true :=
      EqSet.mem_between_2_proof (select_reg_l r) (select_reg_h r)
        (Allocproof.select_reg_l_monotone r) (Allocproof.select_reg_h_monotone r)
        q e'.eqs1 (hle q hq) hl hh
    rw [this] at hx
    cases hx

theorem loc_unconstrained_anti (l : loc) : Antitone (loc_unconstrained l) := by
  intro e e' hle hx
  unfold loc_unconstrained at hx ⊢
  cases hm : EqSet2.mem_between (select_loc_l l) (select_loc_h l) e.eqs2
  · rfl
  · obtain ⟨q, hq, hl, hh⟩ := Lib.FSetAVLplus.Make.mem_between_1 _ _ _ _ hm
    have hq' : EqSet2.In q e'.eqs2 := (mem2_iff q e').2 (hle q ((mem2_iff q e).1 hq))
    have : EqSet2.mem_between (select_loc_l l) (select_loc_h l) e'.eqs2 = true :=
      EqSet2.mem_between_2_proof (select_loc_l l) (select_loc_h l)
        (Allocproof.select_loc_l_monotone l) (Allocproof.select_loc_h_monotone l)
        q e'.eqs2 hq' hl hh
    rw [this] at hx
    cases hx

theorem reg_loc_unconstrained_anti (r : reg) (l : loc) :
    Antitone (reg_loc_unconstrained r l) :=
  (reg_unconstrained_anti r).and (loc_unconstrained_anti l)

theorem can_undef_anti : ∀ ml : List mreg, Antitone (can_undef ml)
  | [] => Antitone.const true
  | m :: ml => (loc_unconstrained_anti (R m)).and (can_undef_anti ml)

theorem can_undef_except_anti (l : loc) : ∀ ml : List mreg, Antitone (can_undef_except l ml)
  | [] => Antitone.const true
  | m :: ml => ((loc_unconstrained_anti (R m)).or_const _).and (can_undef_except_anti l ml)

theorem no_caller_saves_anti (cfg : CompilerConfig) : Antitone (no_caller_saves cfg) := by
  intro e e' hle hx
  unfold no_caller_saves at hx ⊢
  have hc : ∀ (f : EqSet.elt → Bool),
      Lib.FSetInterface.compat_bool EqSet.E.eq f := fun f x y (h : x = y) => h ▸ rfl
  apply EqSet.for_all_1 _ _ (hc _)
  intro q hq
  exact EqSet.for_all_2 _ _ (hc _) hx q (hle q hq)

theorem for_all_between_anti (pred : equation → Bool) (r : reg) :
    Antitone (fun e => EqSet.for_all_between pred (select_reg_l r) (select_reg_h r) e.eqs1) := by
  intro e e' hle hx
  have hp : ∀ x1 x2 : EqSet.elt, EqSet.E.eq x1 x2 → pred x1 = pred x2 :=
    fun x1 x2 (h : x1 = x2) => h ▸ rfl
  have hiff := fun s => EqSet.for_all_between_iff_proof pred (select_reg_l r) (select_reg_h r)
    hp (Allocproof.select_reg_l_monotone r) (Allocproof.select_reg_h_monotone r) s
  exact (hiff _).2 fun q hq hl hh => (hiff _).1 hx q (hle q hq) hl hh

theorem for_all_between2_anti (pred : equation → Bool) (l : loc) :
    Antitone (fun e => EqSet2.for_all_between pred (select_loc_l l) (select_loc_h l) e.eqs2) := by
  intro e e' hle hx
  have hp : ∀ x1 x2 : EqSet2.elt, EqSet2.E.eq x1 x2 → pred x1 = pred x2 :=
    fun x1 x2 (h : x1 = x2) => h ▸ rfl
  have hiff := fun s => EqSet2.for_all_between_iff_proof pred (select_loc_l l) (select_loc_h l)
    hp (Allocproof.select_loc_l_monotone l) (Allocproof.select_loc_h_monotone l) s
  exact (hiff _).2 fun q hq hl hh =>
    (hiff _).1 hx q ((mem2_iff q e').2 (hle q ((mem2_iff q e).1 hq))) hl hh

theorem compat_left_anti (r : reg) (l : loc) : Antitone (compat_left r l) :=
  for_all_between_anti _ r

theorem compat_left2_anti (r : reg) (l1 l2 : loc) : Antitone (compat_left2 r l1 l2) :=
  for_all_between_anti _ r

theorem loc_type_compat_anti (env : regenv) (l : loc) : Antitone (loc_type_compat env l) :=
  for_all_between2_anti _ l

theorem long_type_compat_anti (env : regenv) (l : loc) : Antitone (long_type_compat env l) :=
  for_all_between2_anti _ l

theorem well_typed_move_anti (env : regenv) (l : loc) : Antitone (well_typed_move env l) := by
  cases l with
  | R _ => exact Antitone.const true
  | S _ _ _ => exact loc_type_compat_anti env _

theorem compat_entry_anti : ∀ (rl : List reg) (ll : List (rpair loc)), Antitone (compat_entry rl ll)
  | [], [] => Antitone.const true
  | [], _ :: _ => Antitone.const false
  | _ :: _, [] => Antitone.const false
  | r :: rl, .One l :: ll => (compat_left_anti r l).and (compat_entry_anti rl ll)
  | r :: rl, .Twolong hi lo :: ll => (compat_left2_anti r hi lo).and (compat_entry_anti rl ll)

/-! ## Optional steps -/

theorem add_equations_mono : ∀ (rs : List reg) (ms : List mreg), StepMono (add_equations rs ms)
  | [], [], e, e', r', hle, h => by simp [add_equations] at h ⊢; subst h; exact hle
  | r :: rs, m :: ms, e, e', r', hle, h => by
      simp only [add_equations] at h ⊢
      exact add_equations_mono rs ms _ _ _ (hle.add _) h
  | [], _ :: _, _, _, _, _, h => by simp [add_equations] at h
  | _ :: _, [], _, _, _, _, h => by simp [add_equations] at h

theorem add_equations_builtin_arg_mono (env : regenv) (a : builtin_arg reg) (a' : builtin_arg loc)
    (e' : eqs) : ∀ e r', EqsLe e e' → add_equations_builtin_arg env a a' e' = some r' →
      ∃ r, add_equations_builtin_arg env a a' e = some r ∧ EqsLe r r' := by
  fun_induction add_equations_builtin_arg env a a' e' <;> intro e r' hle h
  all_goals (simp only [add_equations_builtin_arg] at h ⊢)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl, hle.add _⟩)
    | (cases h; exact ⟨_, if_pos ‹_›, hle⟩)
    | (cases h; exact ⟨_, if_pos ‹_›, (hle.add _).add _⟩)
    | (rename_i x ih2 ih1
       obtain ⟨e1, h1, le1⟩ := ih2 _ _ hle x
       obtain ⟨r, h2, le2⟩ := ih1 _ _ le1 h
       exact ⟨r, by rw [h1]; exact h2, le2⟩)

theorem add_equations_builtin_arg_isSome (env : regenv) (a : builtin_arg reg) (a' : builtin_arg loc)
    (e : eqs) : ∀ e2, (add_equations_builtin_arg env a a' e).isSome = true →
      (add_equations_builtin_arg env a a' e2).isSome = true := by
  fun_induction add_equations_builtin_arg env a a' e <;> intro e2 h
  all_goals (simp only [add_equations_builtin_arg] at h ⊢)
  all_goals first
    | (simp at h; done)
    | (simp [*]; done)
    | (rename_i x ih2 ih1
       have h2 := ih2 e2 (by rw [x]; rfl)
       cases hc : add_equations_builtin_arg env _ _ e2 with
       | none => rw [hc] at h2; cases h2
       | some c2 => exact ih1 c2 h)

theorem add_equations_builtin_arg_none (env : regenv) (a : builtin_arg reg) (a' : builtin_arg loc)
    (e : eqs) (h : add_equations_builtin_arg env a a' e = none) (e2 : eqs) :
    add_equations_builtin_arg env a a' e2 = none := by
  cases hc : add_equations_builtin_arg env a a' e2 with
  | none => rfl
  | some c =>
      have := add_equations_builtin_arg_isSome env a a' e2 e (by rw [hc]; rfl)
      rw [h] at this; cases this

theorem add_equations_builtin_args_mono (env : regenv) (a : List (builtin_arg reg))
    (a' : List (builtin_arg loc)) (e' : eqs) : ∀ e r', EqsLe e e' →
      add_equations_builtin_args env a a' e' = some r' →
      ∃ r, add_equations_builtin_args env a a' e = some r ∧ EqsLe r r' := by
  fun_induction add_equations_builtin_args env a a' e' <;> intro e r' hle h
  all_goals (simp only [add_equations_builtin_args] at h ⊢)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl, hle⟩)
    | (rename_i x ih
       obtain ⟨e1, h1, le1⟩ := add_equations_builtin_arg_mono env _ _ _ _ _ hle x
       obtain ⟨r, h2, le2⟩ := ih _ _ le1 h
       exact ⟨r, by rw [h1]; exact h2, le2⟩)

theorem add_equations_debug_args_mono (env : regenv) (a : List (builtin_arg reg))
    (a' : List (builtin_arg loc)) (e' : eqs) : ∀ e r', EqsLe e e' →
      add_equations_debug_args env a a' e' = some r' →
      ∃ r, add_equations_debug_args env a a' e = some r ∧ EqsLe r r' := by
  fun_induction add_equations_debug_args env a a' e' <;> intro e r' hle h
  all_goals (simp only [add_equations_debug_args] at h ⊢)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl, hle⟩)
    | (rename_i x ih
       obtain ⟨e1, h1, le1⟩ := add_equations_builtin_arg_mono env _ _ _ _ _ hle x
       obtain ⟨r, h2, le2⟩ := ih _ _ le1 h
       exact ⟨r, by rw [h1]; exact h2, le2⟩)
    | (rename_i x ih
       have h1 := add_equations_builtin_arg_none env _ _ _ x e
       obtain ⟨r, h2, le2⟩ := ih _ _ hle h
       exact ⟨r, by rw [h1]; exact h2, le2⟩)

theorem add_equations_args_mono (rs : List reg) (tys : List typ) (ls : List (rpair loc))
    (e' : eqs) : ∀ e r', EqsLe e e' → add_equations_args rs tys ls e' = some r' →
      ∃ r, add_equations_args rs tys ls e = some r ∧ EqsLe r r' := by
  fun_induction add_equations_args rs tys ls e' <;> intro e r' hle h
  all_goals (simp only [add_equations_args] at h ⊢)
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl, hle⟩)
    | (rename_i ih; exact ih _ _ (hle.add _) h)
    | (rename_i ih; rw [if_neg ‹_›]; exact ih _ _ ((hle.add _).add _) h)

theorem add_equations_res_mono (r : reg) (ty : typ) (p : rpair mreg) :
    StepMono (add_equations_res r ty p) := by
  intro e e' r' hle h
  unfold add_equations_res at h ⊢
  split at h
  · cases h; exact ⟨_, rfl, hle.add _⟩
  · simp [CompCert4Lean.X86_64.Archi.ptr64] at h
  · cases h

theorem remove_equations_res_mono (r : reg) (p : rpair mreg) :
    StepMono (remove_equations_res r p) := by
  intro e e' r' hle h
  unfold remove_equations_res at h ⊢
  split at h
  · cases h; exact ⟨_, rfl, hle.remove _⟩
  · split at h
    · cases h
    · cases h; exact ⟨_, if_neg ‹_›, (hle.remove _).remove _⟩

theorem add_equation_ros_mono (ros : Sum reg ident) (ros' : Sum mreg ident) :
    StepMono (add_equation_ros ros ros') := by
  intro e e' r' hle h
  unfold add_equation_ros at h ⊢
  split at h
  · cases h; exact ⟨_, rfl, hle.add _⟩
  · split at h
    · cases h; exact ⟨_, if_pos ‹_›, hle⟩
    · cases h
  · cases h

theorem remove_equations_builtin_res_mono (env : regenv) (res : builtin_res reg)
    (res' : builtin_res mreg) : StepMono (remove_equations_builtin_res env res res') := by
  intro e e' r' hle h
  unfold remove_equations_builtin_res at h ⊢
  split at h
  · cases h; exact ⟨_, rfl, hle.remove _⟩
  · split at h
    · cases h
    · cases h; exact ⟨_, if_neg ‹_›, (hle.remove _).remove _⟩
  · cases h; exact ⟨_, rfl, hle⟩
  · cases h

theorem transfer_use_def_mono (args : List reg) (res : reg) (args' : List mreg) (res' : mreg)
    (undefs : List mreg) : StepMono (transfer_use_def args res args' res' undefs) := by
  intro e e' r' hle h
  unfold transfer_use_def at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hc
    rw [if_pos ((reg_loc_unconstrained_anti res (R res')).and (can_undef_anti undefs)
      _ _ (hle.remove _) hc)]
    exact add_equations_mono args args' _ _ _ (hle.remove _) h
  · cases h

theorem track_moves_mono (env : regenv) : ∀ mv : moves, StepMono (track_moves env mv)
  | [], e, e', r', hle, h => by cases h; exact ⟨_, rfl, hle⟩
  | .MV src dst :: mv, e, e', r', hle, h => by
      simp only [track_moves] at h ⊢
      cases h1 : track_moves env mv e' with
      | none => rw [h1] at h; cases h
      | some e1' =>
          rw [h1] at h
          obtain ⟨e1, h1e, le1⟩ := track_moves_mono env mv _ _ _ hle h1
          rw [h1e]
          dsimp only at h ⊢
          split at h
          · rename_i hc
            rw [if_pos ((can_undef_except_anti dst _).and (well_typed_move_anti env dst)
              _ _ le1 hc)]
            exact subst_loc_mono dst src le1 h
          · cases h
  | .MVmakelong _ _ _ :: _, _, _, _, _, h => by
      simp [track_moves, CompCert4Lean.X86_64.Archi.ptr64] at h
  | .MVlowlong _ _ :: _, _, _, _, _, h => by
      simp [track_moves, CompCert4Lean.X86_64.Archi.ptr64] at h
  | .MVhighlong _ _ :: _, _, _, _, _, h => by
      simp [track_moves, CompCert4Lean.X86_64.Archi.ptr64] at h

set_option hygiene false in
/-- Step through `match st e with | none => none | some y => k y` in both the
hypothesis `h` (about `e'`) and the goal (about `e`). -/
local macro "mbind " lem:term:max le:term:max : tactic => `(tactic| (
  split at h
  · cases h
  rename_i _ hx
  obtain ⟨y, hy, hle⟩ := $lem _ _ _ $le hx
  rw [hy]; dsimp only))

set_option hygiene false in
/-- Step through `if g e then .. else none`. -/
local macro "mguard " anti:term:max le:term:max : tactic => `(tactic| (
  split at h
  rotate_left
  · cases h
  rename_i hc
  rw [if_pos ($anti _ _ $le hc)]))

theorem transferMonotone_all (cfg : CompilerConfig) (f : RTL.function) (env : regenv)
    (sh : block_shape) : TransferMonotone cfg f env sh := by
  intro e e' r' hle h
  have tm := track_moves_mono env
  cases sh with
  | BSnop mv _ => exact tm mv _ _ _ hle h
  | BSmove src dst mv _ => exact tm mv _ _ _ (subst_reg_mono dst src hle) h
  | BSmakelong src1 src2 dst mv _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (reg_unconstrained_anti dst)
        (subst_reg_kind_mono _ _ _ _ (subst_reg_kind_mono _ _ _ _ hle))
      exact tm mv _ _ _ (subst_reg_kind_mono _ _ _ _ (subst_reg_kind_mono _ _ _ _ hle)) h
  | BSlowlong src dst mv _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (reg_unconstrained_anti dst) (subst_reg_kind_mono _ _ _ _ hle)
      exact tm mv _ _ _ (subst_reg_kind_mono _ _ _ _ hle) h
  | BShighlong src dst mv _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (reg_unconstrained_anti dst) (subst_reg_kind_mono _ _ _ _ hle)
      exact tm mv _ _ _ (subst_reg_kind_mono _ _ _ _ hle) h
  | BSop op args res mv1 args' res' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mbind (transfer_use_def_mono _ _ _ _ _) hle
      exact tm mv1 _ _ _ hle h
  | BSopdead _ _ res mv _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (reg_unconstrained_anti res) hle
      exact tm mv _ _ _ hle h
  | BSload chunk addr args dst mv1 args' dst' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mbind (transfer_use_def_mono _ _ _ _ _) hle
      exact tm mv1 _ _ _ hle h
  | BSload2 addr addr' args dst mv1 args1' dst1' mv2 args2' dst2' mv3 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv3) hle
      mguard ((loc_unconstrained_anti _).and (can_undef_anti _)) (hle.remove _)
      mbind (add_equations_mono _ _) (hle.remove _)
      mbind (tm mv2) hle
      mguard (((loc_unconstrained_anti _).and (can_undef_anti _)).and (reg_unconstrained_anti _))
        (hle.remove _)
      mbind (add_equations_mono _ _) (hle.remove _)
      exact tm mv1 _ _ _ hle h
  | BSload2_1 addr args dst mv1 args' dst' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mguard ((reg_loc_unconstrained_anti _ _).and (can_undef_anti _)) (hle.remove _)
      mbind (add_equations_mono _ _) (hle.remove _)
      exact tm mv1 _ _ _ hle h
  | BSload2_2 addr addr' args dst mv1 args' dst' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mguard ((reg_loc_unconstrained_anti _ _).and (can_undef_anti _)) (hle.remove _)
      mbind (add_equations_mono _ _) (hle.remove _)
      exact tm mv1 _ _ _ hle h
  | BSloaddead _ _ _ dst mv _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (reg_unconstrained_anti dst) hle
      exact tm mv _ _ _ hle h
  | BSstore chunk addr args src mv args' src' _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (can_undef_anti _) hle
      mbind (add_equations_mono _ _) hle
      exact tm mv _ _ _ hle h
  | BSstore2 addr addr' args src mv1 args1' src1' mv2 args2' src2' _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (can_undef_anti _) hle
      mbind (add_equations_mono _ _) (hle.add _)
      mbind (tm mv2) hle
      mguard (can_undef_anti _) hle
      mbind (add_equations_mono _ _) (hle.add _)
      exact tm mv1 _ _ _ hle h
  | BScall sg ros args res mv1 ros' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mbind (remove_equations_res_mono _ _) hle
      mguard ((Antitone.all _ (fun l => reg_loc_unconstrained res (R l))
        (fun l => reg_loc_unconstrained_anti res (R l))).and (no_caller_saves_anti cfg)) hle
      mbind (add_equation_ros_mono _ _) hle
      mbind (fun e e' r' => add_equations_args_mono _ _ _ e' e r') hle
      exact tm mv1 _ _ _ hle h
  | BStailcall sg ros args mv1 ros' =>
      exact ⟨r', h, EqsLe.refl _⟩
  | BSbuiltin ef args res mv1 args' res' mv2 _ =>
      dsimp only [transfer_aux] at h ⊢
      mbind (tm mv2) hle
      mbind (remove_equations_builtin_res_mono _ _ _) hle
      mguard (((Antitone.all _ (fun r => reg_unconstrained r) (fun r => reg_unconstrained_anti r)).and
        (Antitone.all _ (fun mr => loc_unconstrained (R mr))
          (fun mr => loc_unconstrained_anti (R mr)))).and (can_undef_anti _)) hle
      cases ef
      all_goals (dsimp only at h ⊢)
      all_goals first
        | (mbind (fun e e' r' => add_equations_debug_args_mono env _ _ e' e r') hle
           exact tm mv1 _ _ _ hle h)
        | (mbind (fun e e' r' => add_equations_builtin_args_mono env _ _ e' e r') hle
           exact tm mv1 _ _ _ hle h)
  | BScond cond args mv args' _ _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (can_undef_anti _) hle
      mbind (add_equations_mono _ _) hle
      exact tm mv _ _ _ hle h
  | BSjumptable arg mv arg' _ =>
      dsimp only [transfer_aux] at h ⊢
      mguard (can_undef_anti _) hle
      exact tm mv _ _ _ (hle.add _) h
  | BSreturn arg mv =>
      cases arg <;> exact ⟨r', h, EqsLe.refl _⟩

theorem entryAntitone (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) : EntryAntitone cfg f tf env := by
  intro e e' hle h
  unfold check_entrypoints_aux at h ⊢
  split at h
  · cases h
  rename_i mv _
  split at h
  · cases h
  rename_i e2' h2
  obtain ⟨e2, h2e, le2⟩ := track_moves_mono env mv _ _ _ hle h2
  rw [h2e]; dsimp only at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [if_pos]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨compat_entry_anti _ _ _ _ le2 hc.1.1.1, can_undef_anti _ _ _ le2 hc.1.1.2⟩,
      hc.1.2⟩, hc.2⟩
  · cases h

/-- Every function the checker accepts admits an equation budget. -/
theorem budget_of_check_function' {cfg : CompilerConfig} {f : RTL.function}
    {tf : LTL.function} {env : regenv} (hcheck : check_function true cfg f tf env = OK ()) :
    Nonempty (AllocationBudget cfg f tf env) :=
  budget_of_check_function (transferMonotone_all cfg f env) (entryAntitone cfg f tf env) hcheck

/-- The checker accepts exactly the functions that admit an equation budget. -/
theorem check_function_iff_budget {cfg : CompilerConfig} {f : RTL.function}
    {tf : LTL.function} {env : regenv} :
    check_function true cfg f tf env = OK () ↔ Nonempty (AllocationBudget cfg f tf env) :=
  ⟨budget_of_check_function', fun ⟨B⟩ => check_function_of_budget B⟩

end CompCert4Lean.Backend.AllocationComplete
