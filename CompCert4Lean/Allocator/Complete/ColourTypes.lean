import CompCert4Lean.Allocator.Complete.NoFP0
import CompCert4Lean.Allocator.Complete.SpillProvenance

/-!
# Stack-slot types of the colouring

`findColoring_slotType`: a variable colored to a stack slot `.S sl o ty` either shares that
location with a variable fixed to it, or `ty` is the variable's own type or `Tany64` (the join
of a type-mixed coalescing class, `classTypes`).
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.ColourTypes

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.ColoringProper
open CompCert4Lean.Common.AST CompCert4Lean.Backend.Locations CompCert4Lean.X86.Machregs

/-! ## Class types -/

/-- `t0` can hold a value of type `t`: equal, or the widened `Tany64`. -/
def Holds (t0 t : typ) : Prop := t0 = t ∨ t0 = .Tany64

theorem holds_join {t0 t : typ} (h : Holds t0 t) (own : typ) : Holds (joinSlotType t0 own) t := by
  unfold joinSlotType
  split
  · exact h
  · exact .inr rfl

theorem holds_join_own (t0 own : typ) : Holds (joinSlotType t0 own) own := by
  unfold joinSlotType
  split
  · rename_i he; exact .inl (by simpa using he)
  · exact .inr rfl

def TInv (X : XFunction) (parents : Array Nat) (types : Array (Option typ)) (D : List Nat) : Prop :=
  types.size = X.variables.size ∧ ∀ i ∈ D, rangeRoot parents i < X.variables.size →
    ∃ t0, types[rangeRoot parents i]? = some (some t0) ∧ Holds t0 (variableInfo X i).type

theorem tinv_step (X : XFunction) (parents : Array Nat) (types : Array (Option typ)) (D : List Nat)
    (a : Nat) (h : TInv X parents types D) :
    TInv X parents (types.modify (rangeRoot parents a) fun
      | some type => some (joinSlotType type (variableInfo X a).type)
      | none => some (variableInfo X a).type) (a :: D) := by
  refine ⟨by rw [Array.size_modify]; exact h.1, ?_⟩
  intro i hi hlt
  rw [Array.getElem?_modify]
  have hlt' : rangeRoot parents i < types.size := h.1 ▸ hlt
  rcases List.mem_cons.1 hi with rfl | hi
  · simp only [↓reduceIte, Array.getElem?_eq_getElem hlt', Option.map_some, Option.some.injEq]
    split
    · exact ⟨_, rfl, holds_join_own _ _⟩
    · exact ⟨_, rfl, .inl rfl⟩
  · obtain ⟨t0, ht0, hh⟩ := h.2 i hi hlt
    split
    · rename_i he
      rw [ht0]
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨_, rfl, holds_join hh _⟩
    · exact ⟨t0, ht0, hh⟩

theorem tinv_fold (X : XFunction) (parents : Array Nat) :
    ∀ (l : List Nat) (types : Array (Option typ)) (D : List Nat), TInv X parents types D →
      TInv X parents (l.foldl (fun types index => types.modify (rangeRoot parents index) fun
        | some type => some (joinSlotType type (variableInfo X index).type)
        | none => some (variableInfo X index).type) types) (l.reverse ++ D)
  | [], types, D, h => by simpa using h
  | a :: l, types, D, h => by
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact tinv_fold X parents l _ (a :: D) (tinv_step X parents types D a h)

theorem classTypes_spec (X : XFunction) (parents : Array Nat) :
    (classTypes X parents).size = X.variables.size ∧
      ∀ x < X.variables.size, rangeRoot parents x < X.variables.size →
        ∃ t0, (classTypes X parents)[rangeRoot parents x]? = some (some t0) ∧
          Holds t0 (variableInfo X x).type := by
  have h0 : TInv X parents (Array.replicate X.variables.size none) [] :=
    ⟨by simp, fun i hi => by cases hi⟩
  have hf := tinv_fold X parents (List.range' 0 X.variables.size) _ [] h0
  have heq : classTypes X parents = (List.range' 0 X.variables.size).foldl
      (fun types index => types.modify (rangeRoot parents index) fun
        | some type => some (joinSlotType type (variableInfo X index).type)
        | none => some (variableInfo X index).type)
      (Array.replicate X.variables.size none) := by
    simp only [classTypes, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
      Id.run, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, pure_bind]
    rfl
  rw [heq]
  refine ⟨hf.1, fun x hx hr => hf.2 x ?_ hr⟩
  simp only [List.append_nil, List.mem_reverse, List.mem_range'_1]
  omega

/-! ## The colouring -/

/-- Every stack colour is a fixed location or the class's slot type. -/
def CInvT (X : XFunction) (types : Array (Option typ)) (colors : Array (Option loc)) : Prop :=
  colors.size = X.variables.size ∧
    ∀ i sl o ty, colors[i]? = some (some (.S sl o ty)) →
      (∃ j, (variableInfo X j).fixed = some (.S sl o ty)) ∨ ty = classSlotType types X i

theorem assignColors_slotType (ctx : AllocationContext) (X : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx X s = .ok c) :
    ∀ x sl o ty, c.locations[x]? = some (.S sl o ty) →
      (∃ j, (variableInfo X j).fixed = some (.S sl o ty)) ∨
        ((rangeRoot s.parents x < X.variables.size) ∧
          ty = classSlotType (classTypes X s.parents) X (rangeRoot s.parents x)) := by
  generalize hT : classTypes X s.parents = T
  have hset : ∀ colors x L, CInvT X T colors →
      (∀ sl o ty, L = .S sl o ty → ty = classSlotType T X x) →
      CInvT X T (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL
    refine ⟨by rw [Array.size_setIfInBounds]; exact hI.1, ?_⟩
    intro i sl o ty hi
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · rename_i he _
        cases hi; subst he; exact .inr (hL _ _ _ rfl)
      · cases hi
    · exact hI.2 i sl o ty hi
  have hinit : CInvT X T (X.variables.map Variable.fixed) := by
    refine ⟨by simp, ?_⟩
    intro i sl o ty hi
    rw [Array.getElem?_map] at hi
    left
    refine ⟨i, ?_⟩
    unfold variableInfo
    cases hv : X.variables[i]? with
    | none => rw [hv] at hi; cases hi
    | some var => rw [hv] at hi; simp at hi; simpa using hi
  unfold assignColors at h
  rw [hT] at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : CInvT X T s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInvT X T st.1) _ ?_ s.stack ?_ _ s1 hinit h1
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
        | exact hset colors x _ hst (fun sl o ty he => by cases he)
        | (refine hset colors x _ hst ?_
           intro sl o ty he
           generalize hre : List.findSome? _ _ = reused at he
           cases reused with
           | none =>
               obtain ⟨d, hd⟩ := NoFP0.lowestSlot_S
                 (List.filterMap (fun neighbor => colors[rangeRoot s.parents neighbor]?.join)
                   (Std.TreeSet.toList (s.graph.adjacency[x]?.getD ∅)))
                 (classSlotType T X x)
               simp only [Option.getD_none] at he
               rw [hd] at he; cases he; rfl
           | some l =>
               obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hre
               simp only [Option.getD_some] at he
               subst he
               split at ha
               · split at ha
                 · cases ha; rfl
                 · cases ha
               · cases ha)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun j l => ∀ sl o ty, l = .S sl o ty →
      (∃ j', (variableInfo X j').fixed = some (.S sl o ty)) ∨
        ((rangeRoot s.parents j < X.variables.size) ∧
          ty = classSlotType T X (rangeRoot s.parents j))) _ ?_ _ 0 #[] locs rfl
    (by simp) h3
  · intro x sl o ty hx
    exact hfin.2 x _ hx sl o ty rfl
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
    all_goals first
      | (refine ⟨_, rfl, ?_⟩
         intro sl o ty he
         subst he
         have hc := Option.join_eq_some_iff.1 ‹_›
         rcases hinv.2 _ sl o ty hc with h | h
         · exact .inl h
         · refine .inr ⟨?_, h⟩
           have := (Array.getElem?_eq_some_iff.mp hc).1
           rw [hinv.1] at this; exact this)
      | exact ⟨_, rfl, fun sl o ty he => by cases he⟩

/-- **Slot types.** A variable colored to `.S sl o ty` shares a fixed variable's location, or `ty`
is its own type or `Tany64`. -/
theorem findColoring_slotType (cfg : Config.CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (L : Liveness) (col : Coloring) (h : findColoring cfg ctx X L = .ok col) :
    ∀ x sl o ty, col.locations[x]? = some (.S sl o ty) →
      (∃ j, (variableInfo X j).fixed = some (.S sl o ty)) ∨
        ty = (variableInfo X x).type ∨ ty = .Tany64 := by
  intro x sl o ty hx
  unfold findColoring at h
  dsimp only at h
  have hsz : col.locations.size = X.variables.size := Provenance.findColoring_size cfg ctx X L col
    (by unfold findColoring; exact h)
  rcases assignColors_slotType ctx X _ col h x sl o ty hx with h1 | ⟨hr, h2⟩
  · exact .inl h1
  · have hxlt : x < X.variables.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hx).1
    obtain ⟨-, hspec⟩ := classTypes_spec X (colorWorklists ctx X (initialColoring ctx X
      (buildInterference cfg X L)) (initialColoring_work ctx X (buildInterference cfg X L))).parents
    obtain ⟨t0, ht0, hh⟩ := hspec x hxlt hr
    unfold classSlotType at h2
    rw [ht0] at h2
    simp only [Option.join_some, Option.getD_some] at h2
    subst h2
    exact .inr hh

/-! ## Local-slot offsets are nonnegative -/

theorem intOfZ_ofNat' (n : Nat) : Foundation.Numbers.Rocq.Coq.intOfZ
    (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat n) = (n : Int) := by
  simp only [Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat,
    Foundation.Numbers.Rocq.Coq.intOfZ_zOfInt]; rfl

theorem lowestSlot_nat (conflicts : List loc) (type : typ) :
    ∃ n, lowestSlot conflicts type = .S .Local (Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat n) type := by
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

def CInvO (colors : Array (Option loc)) : Prop :=
  ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
    colors[i]? = some (some (loc.S .Local o ty)) → 0 ≤ Foundation.Numbers.Rocq.Coq.intOfZ o

theorem assignColors_nonneg (ctx : AllocationContext) (X : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx X s = .ok c)
    (hfx : ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ), (variableInfo X i).fixed ≠ some (loc.S .Local o ty)) :
    ∀ (x : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ), c.locations[x]? = some (loc.S .Local o ty) → 0 ≤ Foundation.Numbers.Rocq.Coq.intOfZ o := by
  have hset : ∀ colors x L, CInvO colors →
      (∀ o ty, L = .S .Local o ty → 0 ≤ Foundation.Numbers.Rocq.Coq.intOfZ o) →
      CInvO (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL
    unfold CInvO
    intro i o ty hi
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · cases hi; exact hL _ _ rfl
      · cases hi
    · exact hI i o ty hi
  have hinit : CInvO (X.variables.map Variable.fixed) := by
    unfold CInvO
    intro i o ty hi
    rw [Array.getElem?_map] at hi
    exfalso
    refine hfx i o ty ?_
    unfold variableInfo
    cases hv : X.variables[i]? with
    | none => rw [hv] at hi; cases hi
    | some var => rw [hv] at hi; simp at hi; simpa using hi
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : CInvO s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInvO st.1) _ ?_ s.stack ?_ _ s1 hinit h1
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
        | exact hset colors x _ hst (fun o ty he => by cases he)
        | (refine hset colors x _ hst ?_
           intro o ty he
           generalize hre : List.findSome? _ _ = reused at he
           cases reused with
           | none =>
               obtain ⟨d, hd⟩ := lowestSlot_nat
                 (List.filterMap (fun neighbor => colors[rangeRoot s.parents neighbor]?.join)
                   (Std.TreeSet.toList (s.graph.adjacency[x]?.getD ∅)))
                 (classSlotType (classTypes X s.parents) X x)
               simp only [Option.getD_none] at he
               rw [hd] at he; cases he; rw [intOfZ_ofNat']; omega
           | some l =>
               obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hre
               simp only [Option.getD_some] at he
               subst he
               split at ha
               · split at ha
                 · cases ha
                   exact hst _ _ _ (Option.join_eq_some_iff.1 ‹_›)
                 · cases ha
               · cases ha)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun _ l => ∀ o ty, l = .S .Local o ty →
      0 ≤ Foundation.Numbers.Rocq.Coq.intOfZ o) _ ?_ _ 0 #[] locs rfl (by simp) h3
  · intro x o ty hx
    exact hfin.2 x _ hx o ty rfl
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
    all_goals first
      | (refine ⟨_, rfl, ?_⟩
         intro o ty he
         subst he
         exact hinv _ o ty (Option.join_eq_some_iff.1 ‹_›))
      | exact ⟨_, rfl, fun o ty he => by cases he⟩

theorem findColoring_nonneg (cfg : Config.CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (L : Liveness) (col : Coloring) (h : findColoring cfg ctx X L = .ok col)
    (hfx : ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ), (variableInfo X i).fixed ≠ some (loc.S .Local o ty)) :
    ∀ (x : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ), col.locations[x]? = some (loc.S .Local o ty) → 0 ≤ Foundation.Numbers.Rocq.Coq.intOfZ o := by
  unfold findColoring at h
  dsimp only at h
  exact assignColors_nonneg ctx X _ col h hfx

end CompCert4Lean.Allocator.Complete.ColourTypes
