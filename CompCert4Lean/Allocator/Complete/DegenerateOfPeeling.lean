import CompCert4Lean.Allocator.Complete.Degenerate

/-!
# Degeneracy from peeling

`degenerate_of_peel`: if every nonempty set `S` of unspillable, unfixed, present nodes has a
member with fewer than `K` competitors that are register-fixed or lie in `S` (`peelDegree`), then
`Degenerate` holds. Peeling such members one at a time gives an order. A node's rank is
`1 +` its position, so a node's competitors of rank at least its own are the ones still unpeeled
when it is peeled. Unspillable nodes outside the order (absent ones) get rank `0` and never
compete with a member.
-/

namespace CompCert4Lean.Allocator.Complete.DegenerateOfPeeling

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.Colorability Degenerate
open Backend.Locations X86.Machregs

variable (context : AllocationContext) (function : XFunction) (g0 : Interference)

/-- The nodes `Degenerate` constrains: present, unspillable and unfixed. -/
def Members (u : Nat) : Prop :=
  g0.present.contains u = true ∧ (g0.costs[u]?.getD {}).unspillable = true ∧
    precolored function u = false

/-- Neighbours of `u` that are unreserved registers of its class, or unfixed nodes of its class
in `S`. -/
def peelDegree (S : List Nat) (u : Nat) : Nat :=
  ((g0.adjacency[u]?.getD {}).toList.filter fun w => match (variableInfo function w).fixed with
    | some (.R r) => machineClass r == nodeClass function g0 u && !context.reserved.any (regEqual r)
    | some (.S ..) => false
    | none => decide (w ∈ S) && nodeClass function g0 w == nodeClass function g0 u).length

variable {context function g0}

theorem peelDegree_congr {S T : List Nat} (h : ∀ w, w ∈ S ↔ w ∈ T) (u : Nat) :
    peelDegree context function g0 S u = peelDegree context function g0 T u := by
  unfold peelDegree
  congr 2
  funext w
  split <;> simp [h]

/-- A peeling order of `S`: each node has a small `peelDegree` in the suffix starting at it. -/
def PeelOrder (order : List Nat) : Prop :=
  ∀ (i : Nat) (h : i < order.length),
    peelDegree context function g0 (order.drop i) order[i] <
      (selectPool context (nodeClass function g0 order[i])).length

theorem exists_peelOrder
    (hpeel : ∀ S : List Nat, S ≠ [] → (∀ u ∈ S, Members function g0 u) →
      ∃ u ∈ S, peelDegree context function g0 S u <
        (selectPool context (nodeClass function g0 u)).length) :
    ∀ (n : Nat) (S : List Nat), S.length = n → (∀ u ∈ S, Members function g0 u) →
      ∃ order : List Nat, (∀ w, w ∈ order ↔ w ∈ S) ∧ PeelOrder (context := context) (function := function) (g0 := g0) order
  | 0, T, hn, _ => ⟨[], by simp [List.length_eq_zero_iff.1 hn], fun i h => by simp at h⟩
  | n + 1, T, hn, hm => by
      have hne : T ≠ [] := by rintro rfl; simp at hn
      obtain ⟨u, hu, hdeg⟩ := hpeel T hne hm
      obtain ⟨order, hmem, hord⟩ := exists_peelOrder hpeel n (T.erase u)
        (by rw [List.length_erase_of_mem hu]; omega)
        (fun w hw => hm w (List.mem_of_mem_erase hw))
      have hmem' : ∀ w, w ∈ u :: order ↔ w ∈ T := by
        intro w
        rw [List.mem_cons, hmem]
        constructor
        · rintro (rfl | h)
          · exact hu
          · exact List.mem_of_mem_erase h
        · intro h
          by_cases hw : w = u
          · exact .inl hw
          · exact .inr ((List.mem_erase_of_ne hw).2 h)
      refine ⟨u :: order, hmem', fun i h => ?_⟩
      cases i with
      | zero =>
          simp only [List.drop_zero, List.getElem_cons_zero]
          rw [peelDegree_congr hmem']
          exact hdeg
      | succ i =>
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact hord i (by simpa using h)

theorem length_filter_le_of_imp {p q : Nat → Bool} :
    ∀ l : List Nat, (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
      have ih := length_filter_le_of_imp l h
      simp only [List.filter_cons]
      cases hp : p x <;> cases hq : q x <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> first | omega | (rw [h x hp] at hq; cases hq)

/-- **Peeling gives degeneracy.** -/
theorem degenerate_of_peel (N : Nat) (hbound : ∀ u, Members function g0 u → u < N)
    (hpeel : ∀ S : List Nat, S ≠ [] → (∀ u ∈ S, Members function g0 u) →
      ∃ u ∈ S, peelDegree context function g0 S u <
        (selectPool context (nodeClass function g0 u)).length) :
    Degenerate context function g0 := by
  classical
  let S0 := (List.range N).filter fun u => decide (Members function g0 u)
  obtain ⟨order, hmem, hord⟩ := exists_peelOrder hpeel _ S0 rfl
    (fun u hu => of_decide_eq_true (List.mem_filter.1 hu).2)
  refine ⟨fun w => if w ∈ order then order.idxOf w + 1 else 0, fun u hp hu hf => ?_⟩
  have huo : u ∈ order := (hmem u).2 (List.mem_filter.2
    ⟨List.mem_range.2 (hbound u ⟨hp, hu, hf⟩), decide_eq_true ⟨hp, hu, hf⟩⟩)
  have hi : order.idxOf u < order.length := List.idxOf_lt_length_of_mem huo
  have hget : order[order.idxOf u] = u := List.getElem_idxOf hi
  have hlt := hord _ hi
  rw [hget] at hlt
  refine Nat.lt_of_le_of_lt ?_ hlt
  unfold competitors peelDegree
  apply length_filter_le_of_imp
  intro w hw
  unfold competes at hw
  split at hw
  · next r hr => simp only [hr]; exact hw
  · next hr => simp only [hr]; exact hw
  · next hr =>
      simp only [hr]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
      obtain ⟨⟨_, hc⟩, hrank⟩ := hw
      refine ⟨?_, hc⟩
      simp only [huo, ↓reduceIte] at hrank
      by_cases hwo : w ∈ order
      · simp only [hwo, ↓reduceIte] at hrank
        have hwi : order.idxOf w < order.length := List.idxOf_lt_length_of_mem hwo
        have : order[order.idxOf w] = w := List.getElem_idxOf hwi
        rw [← this]
        rw [List.mem_iff_getElem]
        refine ⟨order.idxOf w - order.idxOf u, by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        congr 1; omega
      · simp only [hwo, ↓reduceIte] at hrank; omega

end CompCert4Lean.Allocator.Complete.DegenerateOfPeeling
