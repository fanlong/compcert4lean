import CompCert4Lean.Allocator.Complete.ColourTypes

/-!
# Local slot colours are aligned

Every `Local` slot colour `findColoring` assigns is `Z.of_nat n` with `typealign ty ∣ n`
(`findColoring_aligned`), given that no variable is fixed to a `Local` slot: fresh slots come
from `lowestSlot`, which only ever tries multiples of the alignment, and reused slots are
earlier colours. No type invariant is needed.
-/

namespace CompCert4Lean.Allocator.Complete.ColourSlots

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.ColoringProper
open CompCert4Lean.Allocator.Complete.ColourTypes
open CompCert4Lean.Common.AST CompCert4Lean.Backend.Locations CompCert4Lean.X86.Machregs

abbrev ZofNat := Foundation.Numbers.Rocq.Coq.ZArith.BinInt.Z.of_nat

theorem align_loop (type : typ) :
    ∀ (L : List (Nat × Nat)) (c : Nat), slotAlignment type ∣ c →
      let r := (forIn (m := Id) L ((none : Option loc), c) fun x s =>
        if s.snd + slotWords type ≤ x.fst then
          pure (ForInStep.done (some (loc.S .Local (ZofNat s.snd) type), s.snd))
        else
          pure (ForInStep.yield (none, max s.snd
            ((x.fst + x.snd + slotAlignment type - 1) / slotAlignment type * slotAlignment type)))).run
      ∃ cur, (match r.fst with
          | some l => l
          | none => loc.S .Local (ZofNat r.snd) type) =
          loc.S .Local (ZofNat cur) type ∧ slotAlignment type ∣ cur := by
  intro L
  induction L with
  | nil => intro c hc; exact ⟨c, rfl, hc⟩
  | cons x L ih =>
      intro c hc
      simp only [List.forIn_cons]
      by_cases hle : c + slotWords type ≤ x.fst
      · simp only [hle, ite_true]
        exact ⟨c, rfl, hc⟩
      · simp only [hle, ite_false]
        refine ih _ ?_
        rcases Nat.le_total c ((x.fst + x.snd + slotAlignment type - 1) / slotAlignment type *
            slotAlignment type) with h | h
        · rw [Nat.max_eq_right h]; exact Nat.dvd_mul_left _ _
        · rw [Nat.max_eq_left h]; exact hc

theorem lowestSlot_aligned (conflicts : List loc) (type : typ) :
    ∃ n, lowestSlot conflicts type = .S .Local (ZofNat n) type ∧ slotAlignment type ∣ n := by
  unfold lowestSlot
  simp only [Id.run_bind]
  generalize List.mergeSort _ _ = FL
  obtain ⟨cur, hcur, hd⟩ := align_loop type FL 0 (Nat.dvd_zero _)
  split
  · next heq => rw [heq] at hcur; exact ⟨_, hcur, hd⟩
  · next heq => rw [heq] at hcur; exact ⟨_, hcur, hd⟩

/-- A `Local` slot `S Local o ty` is aligned. -/
def Aligned (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ) : Prop :=
  ∃ n, o = ZofNat n ∧ slotAlignment ty ∣ n

def CInvA (colors : Array (Option loc)) : Prop :=
  ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
    colors[i]? = some (some (loc.S .Local o ty)) → Aligned o ty

theorem assignColors_aligned (ctx : AllocationContext) (X : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx X s = .ok c)
    (hfx : ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
      (variableInfo X i).fixed ≠ some (loc.S .Local o ty)) :
    ∀ (x : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
      c.locations[x]? = some (loc.S .Local o ty) → Aligned o ty := by
  have hset : ∀ colors x L, CInvA colors →
      (∀ o ty, L = .S .Local o ty → Aligned o ty) →
      CInvA (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL
    unfold CInvA
    intro i o ty hi
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · cases hi; exact hL _ _ rfl
      · cases hi
    · exact hI i o ty hi
  have hinit : CInvA (X.variables.map Variable.fixed) := by
    unfold CInvA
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
  have hinv : CInvA s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInvA st.1) _ ?_ s.stack ?_ _ s1 hinit h1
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
               obtain ⟨d, hd, hal⟩ := lowestSlot_aligned
                 (List.filterMap (fun neighbor => colors[rangeRoot s.parents neighbor]?.join)
                   (Std.TreeSet.toList (s.graph.adjacency[x]?.getD ∅)))
                 (classSlotType (classTypes X s.parents) X x)
               simp only [Option.getD_none] at he
               rw [hd] at he; cases he; exact ⟨d, rfl, hal⟩
           | some l =>
               obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hre
               simp only [Option.getD_some] at he
               subst he
               split at ha
               · split at ha
                 · cases ha
                   rename_i _ heq hcond
                   obtain ⟨n, rfl, -⟩ := hst _ _ _ (Option.join_eq_some_iff.1 heq)
                   refine ⟨n, rfl, Nat.dvd_of_mod_eq_zero ?_⟩
                   simp only [Bool.and_eq_true, beq_iff_eq, intOfZ_ofNat'] at hcond
                   exact hcond.1.2
                 · cases ha
               · cases ha)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun _ l => ∀ o ty, l = .S .Local o ty → Aligned o ty) _ ?_ _ 0 #[] locs
    rfl (by simp) h3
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

/-- **Every `Local` slot colour is aligned** for its type, when no variable is fixed to a
`Local` slot. -/
theorem findColoring_aligned (cfg : Config.CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (L : Liveness) (col : Coloring) (h : findColoring cfg ctx X L = .ok col)
    (hfx : ∀ (i : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
      (variableInfo X i).fixed ≠ some (loc.S .Local o ty)) :
    ∀ (x : Nat) (o : Foundation.Numbers.Rocq.Coq.Z) (ty : typ),
      col.locations[x]? = some (loc.S .Local o ty) → Aligned o ty := by
  unfold findColoring at h
  dsimp only at h
  exact assignColors_aligned ctx X _ col h hfx

end CompCert4Lean.Allocator.Complete.ColourSlots
