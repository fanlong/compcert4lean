import CompCert4Lean.Allocator.TargetConstraints
import Std.Data.TreeSet.Lemmas

/-! Termination measures shared by the allocator's worklist algorithms. -/

namespace CompCert4Lean.Allocator.Complete.Measures

theorem countP_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) → l.countP q ≤ l.countP p
  | [], _ => by simp
  | x :: rest, h => by
      have ih := countP_le_of_imp p q rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.countP_cons]
      have hx := h x (List.mem_cons_self ..)
      cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

theorem countP_lt_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
      ∀ a ∈ l, p a = true → q a = false → l.countP q < l.countP p
  | [], _, a, ha, _, _ => by simp at ha
  | x :: rest, h, a, ha, hpa, hqa => by
      have hle := countP_le_of_imp p q rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.countP_cons]
      have hx := h x (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | hrest
      · simp [hpa, hqa]; omega
      · have ih := countP_lt_of_imp p q rest
          (fun y hy => h y (List.mem_cons_of_mem _ hy)) a hrest hpa hqa
        cases hq : q x <;> cases hp : p x <;> simp_all <;> omega

/-- Indices below `bound` that are not in `set`. -/
def unvisited (set : IndexSet) (bound : Nat) : Nat :=
  (List.range bound).countP fun index => !set.contains index

theorem contains_insert (set : IndexSet) (index query : Nat) :
    (set.insert index).contains query = (index == query || set.contains query) := by
  rw [Std.TreeSet.contains_insert]
  congr 1
  cases h : index == query
  · have : index ≠ query := by simpa using h
    simp [this]
  · have : index = query := by simpa using h
    simp [this]

theorem unvisited_insert_lt (set : IndexSet) (bound index : Nat)
    (hbound : index < bound) (hnew : set.contains index = false) :
    unvisited (set.insert index) bound < unvisited set bound := by
  unfold unvisited
  apply countP_lt_of_imp _ _ _ _ index (List.mem_range.mpr hbound)
  · simp [hnew]
  · simp
  · intro x _ hx
    simp only [contains_insert, Bool.not_or, Bool.and_eq_true] at hx
    exact hx.2

theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | x :: rest, h => by
      have := sum_map_le f g rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      omega

theorem sum_map_lt {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → ∀ a ∈ l, f a < g a → (l.map f).sum < (l.map g).sum
  | [], _, a, ha, _ => by simp at ha
  | x :: rest, h, a, ha, hlt => by
      have hle := sum_map_le f g rest (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hx := h x (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hrest
      · omega
      · have := sum_map_lt f g rest (fun y hy => h y (List.mem_cons_of_mem _ hy)) a hrest hlt
        omega

theorem getD_setIfInBounds {α : Type} (array : Array α) (position index : Nat) (value fallback : α)
    (hposition : position < array.size) :
    (array.setIfInBounds position value)[index]?.getD fallback =
      if position = index then value else array[index]?.getD fallback := by
  rw [Array.getElem?_setIfInBounds]
  by_cases h : position = index
  · subst h; simp [hposition]
  · simp [h]

theorem flatMap_set_of_eq {α β : Type} (f : α → List β) (l : List α) (i : Nat) (v : α)
    (hi : i < l.length) (hv : f v = f l[i]) : (l.set i v).flatMap f = l.flatMap f := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases i with
      | zero => simp_all
      | succ i =>
          simp only [List.set_cons_succ, List.flatMap_cons]
          rw [ih i (by simpa using hi) (by simpa using hv)]

end CompCert4Lean.Allocator.Complete.Measures
