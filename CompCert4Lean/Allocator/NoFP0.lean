import CompCert4Lean.Allocator.EmissionLocations
import CompCert4Lean.Allocator.ColoringProper

/-!
# The allocator never emits `FP0` (completeness plan §5.7)

`FP0` (the x87 top of stack) is in no register pool, so the colouring can only
put a variable there if the variable is fixed to `FP0` or is coalesced into one
that is.

* `findColoring_good`: every variable not fixed to `FP0` (`Good`) gets a
  location other than `R FP0`. During the worklist phase, `FInv` holds: no move
  has an `FP0`-fixed end (`initialMoves` only records moves whose fixed ends
  are pool registers), so a merge never links a good range under an
  `FP0`-fixed one, and representatives of good variables stay good. The select
  phase only assigns pool registers and local stack slots (`assignColors_good`).

Note: the statement "no coloured location is `R FP0`" is false as written:
`splitRanges` creates one variable per machine register, fixed to it, so the
colouring maps `FP0`'s own variable to `R FP0`. What holds is that no variable
an emitted instruction mentions is that one.
-/

namespace CompCert4Lean.Allocator.NoFP0

open CompCert4Lean.Allocator
open CompCert4Lean.Allocator.ColoringInvariants CompCert4Lean.Allocator.ColoringProper
open CompCert4Lean.Common.AST CompCert4Lean.Backend.Locations CompCert4Lean.X86.Machregs

/-- A variable not fixed to `FP0`. -/
def Good (f : XFunction) (x : Nat) : Prop := (variableInfo f x).fixed ≠ some (.R FP0)

theorem fp0_not_available (ctx : AllocationContext) (l : List mreg) (hl : FP0 ∉ l) :
    FP0 ∉ available ctx l := fun h => hl (List.mem_filter.mp h).1

theorem fp0_not_preferred (ctx : AllocationContext) (c : Nat) : FP0 ∉ preferredRegisters ctx c := by
  unfold preferredRegisters
  apply fp0_not_available
  split <;> decide

theorem fp0_not_remaining (ctx : AllocationContext) (c : Nat) : FP0 ∉ remainingRegisters ctx c := by
  unfold remainingRegisters
  apply fp0_not_available
  split <;> decide

theorem fp0_not_pool (ctx : AllocationContext) (c : Nat) : FP0 ∉ registerPool ctx c := by
  unfold registerPool
  intro h
  rcases List.mem_append.mp h with h | h
  · exact fp0_not_preferred ctx c h
  · exact fp0_not_remaining ctx c h

theorem pool_ne (ctx : AllocationContext) {c : Nat} {r : mreg} (h : r ∈ registerPool ctx c) :
    r ≠ FP0 := by
  rintro rfl; exact fp0_not_pool ctx c h

theorem pool_ne' (ctx : AllocationContext) {c : Nat} {r : mreg} (h : r ∈ registerPool ctx c)
    (he : FP0 = r) : False := by
  subst he; exact fp0_not_pool ctx c h

theorem regEqual_iff {a b : mreg} : regEqual a b = true ↔ a = b := by
  unfold regEqual
  cases mreg_eq a b <;> simp_all

theorem pool_any_fp0 (ctx : AllocationContext) (c : Nat) :
    (registerPool ctx c).any (regEqual FP0) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
  rw [regEqual_iff] at he
  subst he
  exact fp0_not_pool ctx c hr

/-! ## The worklist phase -/

/-- Parent links never lead from a good variable to an `FP0`-fixed one, and
no move has an `FP0`-fixed end. -/
structure FInv (f : XFunction) (s : ColoringState) : Prop where
  step : ∀ x, Good f x → Good f (step s.parents x)
  moves : ∀ (m a b : Nat), s.moves[m]? = some (a, b) → Good f a ∧ Good f b

theorem FInv.frame {f : XFunction} {s s' : ColoringState} (h : FInv f s) (hf : Frame s s') :
    FInv f s' := by
  obtain ⟨_, hp, _, hm⟩ := hf
  exact ⟨by rw [hp]; exact h.step, by rw [hm]; exact h.moves⟩

theorem FInv.root {f : XFunction} {s : ColoringState} (h : FInv f s) (x : Nat) (hx : Good f x) :
    Good f (rangeRoot s.parents x) :=
  rangeRoot_closed (Good f) s.parents h.step x hx

theorem coalesceMove_finv (ctx : AllocationContext) (f : XFunction) (move : Nat)
    (s : ColoringState) (h : FInv f s) : FInv f (coalesceMove ctx f move s) := by
  rcases coalesceMove_merge ctx f move s with hf | ⟨a, b, left, right, hm, hlr, _, _, _, he⟩
  · exact h.frame hf
  · have hab := h.moves move a b hm
    have hleft : Good f left := by
      rcases hlr with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h.root b hab.2
      · exact h.root a hab.1
    rw [he]
    obtain ⟨_, hp, _, hmv⟩ := combineNodes_fields ctx f left right
      { s with workMoves := s.workMoves.erase move }
    refine ⟨?_, by rw [hmv]; exact h.moves⟩
    rw [hp]
    intro x hx
    rw [step_set]
    split
    · exact hleft
    · exact h.step x hx

theorem colorWorklists_finv (ctx : AllocationContext) (f : XFunction) (s : ColoringState)
    (hinv : WorkInv s) (h : FInv f s) : FInv f (colorWorklists ctx f s hinv) :=
  colorWorklists_preserves ctx f (FInv f)
    (fun index s h => h.frame (removeNode_frame ctx f index s))
    (fun move s h => coalesceMove_finv ctx f move s h)
    (fun index s h => h.frame (freezeMoves_frame ctx f index s)) s hinv h

theorem initialMoves_finv (ctx : AllocationContext) (f : XFunction) (graph : Interference) :
    FInv f (initialMoves ctx f graph) := by
  let P : ColoringState → Prop := fun X =>
    X.parents = (List.range f.variables.size).toArray ∧
      ∀ (m a b : Nat), X.moves[m]? = some (a, b) → Good f a ∧ Good f b
  have key : ∀ (X : ColoringState) (d : Array Nat), P X → P { X with degrees := d } := fun X d h => h
  have hP : P (initialMoves ctx f graph) := by
    unfold initialMoves
    simp only [Id.run_bind]
    refine key _ _ ?_
    refine ColoringInvariants.forIn_id_inv P _ _ ?_ _ ⟨rfl, fun m a b h => by simp at h⟩
    intro left _ s hs
    refine ⟨_, rfl, ?_⟩
    refine ColoringInvariants.forIn_id_inv P _ _ ?_ _ hs
    intro right _ s hs
    by_cases hc : (left < right && nodeClass f graph left == nodeClass f graph right &&
          registerNode f left && registerNode f right &&
          !(precolored f left && precolored f right)) = true
    · rw [ite_eq_left hc]
      repeat' split
      all_goals first
        | exact ⟨_, rfl, hs⟩
        | (refine ⟨_, rfl, hs.1, fun m a b hm => ?_⟩
           simp only [Array.getElem?_push] at hm
           split at hm
           · cases hm
             constructor <;> intro hb <;> (simp_all [Good, regEqual_iff] <;> first
               | exact pool_ne' ctx (‹_ ∈ _ ∧ _ ∈ _›).1 ‹FP0 = _›
               | exact pool_ne' ctx (‹_ ∈ _ ∧ _ ∈ _›).2 ‹FP0 = _›
               | exact pool_ne' ctx ‹_ ∈ registerPool _ _› ‹FP0 = _›)
           · exact hs.2 m a b hm)
    · rw [ite_eq_right hc]
      exact ⟨_, rfl, hs⟩
  exact ⟨fun x hx => by rw [hP.1, step_range]; exact hx, hP.2⟩

theorem initialColoring_finv (ctx : AllocationContext) (f : XFunction) (graph : Interference) :
    FInv f (initialColoring ctx f graph) :=
  (initialMoves_finv ctx f graph).frame (refreshNodes_frame _ _ _ _)

/-! ## The select phase -/

theorem lowestSlot_S (conflicts : List loc) (type : typ) :
    ∃ o, lowestSlot conflicts type = .S .Local o type := by
  unfold lowestSlot
  simp only [Id.run_bind]
  generalize List.filterMap _ conflicts = FL
  have hsorted : (FL.mergeSort (fun left right => decide (left.1 ≤ right.1))).Pairwise
      (fun p q => p.1 ≤ q.1) := by
    have := List.pairwise_mergeSort (le := fun (left right : Nat × Nat) => decide (left.1 ≤ right.1))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega) (fun a b => by simp; omega) FL
    exact this.imp (fun h => by simpa using h)
  obtain ⟨cur, hcur, _⟩ := lowest_loop type (slotAlignment_pos type) _ 0 [] hsorted (by simp)
  split
  · next heq => rw [heq] at hcur; exact ⟨_, hcur⟩
  · next heq => rw [heq] at hcur; exact ⟨_, hcur⟩

theorem lowestSlot_ne (conflicts : List loc) (type : typ) : lowestSlot conflicts type ≠ .R FP0 := by
  obtain ⟨o, h⟩ := lowestSlot_S conflicts type
  rw [h]; exact fun h => nomatch h

theorem getD_ne {o : Option loc} {d : loc} (ho : ∀ x, o = some x → x ≠ .R FP0) (hd : d ≠ .R FP0) :
    o.getD d ≠ .R FP0 := by
  cases o with
  | none => exact hd
  | some x => exact ho x rfl

theorem findSome_ne {α : Type} {l : List α} {g : α → Option loc}
    (hg : ∀ a x, g a = some x → x ≠ .R FP0) : ∀ x, l.findSome? g = some x → x ≠ .R FP0 := by
  intro x hx
  obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hx
  exact hg a x ha

theorem rotated_ne {A B : List mreg} {k : Nat} {r : mreg} (h : r ∈ A.drop k ++ A.take k ++ B)
    (hA : FP0 ∉ A) (hB : FP0 ∉ B) : loc.R r ≠ .R FP0 := by
  intro he
  cases he
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact hA (List.mem_of_mem_drop h)
  · exact hA (List.mem_of_mem_take h)
  · exact hB h

/-- Colours a good variable's representative never takes `FP0`. -/
def CInv (f : XFunction) (colors : Array (Option loc)) : Prop :=
  ∀ i l, colors[i]? = some (some l) → Good f i → l ≠ .R FP0

theorem assignColors_good (ctx : AllocationContext) (f : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx f s = .ok c) (hF : FInv f s) :
    ∀ x l, c.locations[x]? = some l → Good f x → l ≠ .R FP0 := by
  have hset : ∀ colors x L, CInv f colors → L ≠ .R FP0 →
      CInv f (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL i l hi hg
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · cases hi; exact hL
      · cases hi
    · exact hI i l hi hg
  have hinit : CInv f (f.variables.map Variable.fixed) := by
    intro i l hi hg he
    subst he
    rw [Array.getElem?_map] at hi
    unfold Good variableInfo at hg
    cases hv : f.variables[i]? with
    | none => rw [hv] at hi; cases hi
    | some var => rw [hv] at hi; simp at hi; rw [hv] at hg; exact hg (by simpa using hi)
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : CInv f s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInv f st.1) _ ?_ s.stack ?_ _ s1 hinit h1
    · intro x st st' hstep
      revert hstep
      dsimp only
      repeat' split
      all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · intro x hx st st' hst hstep
      obtain ⟨colors, starts⟩ := st
      revert hstep
      dsimp only
      repeat' split
      all_goals
        simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      all_goals
        intro hs'
        subst hs'
      all_goals first
        | exact hset colors x _ hst (rotated_ne (List.mem_of_find?_eq_some ‹List.find? _ _ = some _›)
            (by split <;> simp [fp0_not_preferred]) (by split <;> simp [fp0_not_remaining]))
        | (refine hset colors x _ hst (getD_ne (findSome_ne ?_) (lowestSlot_ne _ _))
           intro a l hl
           split at hl
           · split at hl
             · cases hl; exact fun h => nomatch h
             · cases hl
           · cases hl)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun j l => Good f j → l ≠ .R FP0) _ ?_ _ 0 #[] locs rfl
    (by simp) h3
  · exact hfin.2
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
    all_goals first
      | exact ⟨_, rfl, fun hg => hinv _ _ (Option.join_eq_some_iff.1 ‹_›) (hF.root _ hg)⟩
      | exact ⟨_, rfl, fun _ he => pool_ne ctx (List.mem_of_mem_head? ‹_›) (by cases he; rfl)⟩

/-- **The colouring never puts a good variable in `FP0`.** -/
theorem findColoring_good (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : XFunction)
    (L : Liveness) (c : Coloring) (h : findColoring cfg ctx f L = .ok c) :
    ∀ x l, c.locations[x]? = some l → Good f x → l ≠ .R FP0 := by
  unfold findColoring at h
  dsimp only at h
  exact assignColors_good ctx f _ c h (colorWorklists_finv ctx f _ _ (initialColoring_finv ctx f _))

end CompCert4Lean.Allocator.NoFP0
