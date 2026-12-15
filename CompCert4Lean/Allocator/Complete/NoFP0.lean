import CompCert4Lean.Allocator.Complete.EmissionLocations
import CompCert4Lean.Allocator.Complete.ColoringProper
import CompCert4Lean.Allocator.Complete.LivenessSound
import CompCert4Lean.Allocator.Complete.SpillStep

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

* `allocate_noFP0`: no location of any instruction a successful `allocate`
  emits is `R FP0`. Only `FP0`'s own machine variable (`iF`) is fixed to `FP0`
  (`BadOnly`), and no XTL instruction mentions it (`XGood`): live ranges get
  fresh indices (`SOk`, through `splitRanges`), fixed operand constraints,
  `loc_arguments`, `loc_parameters` and `loc_result` never name `FP0`
  (`operationConstraints_ok`, `builtinConstraints_ok`, `loc_arguments_ok`,
  `loc_parameters_ok`, `loc_result_ne`), and dead-code elimination and spill
  rounds only drop instructions or add fresh temporaries
  (`eliminateDeadCode_good`, `insertSpills_good`). `EmissionLocations.emitLTL_locs`
  then carries `findColoring_good` to the emitted code.

Note: the statement "no coloured location is `R FP0`" is false as written:
`splitRanges` creates one variable per machine register, fixed to it, so the
colouring maps `FP0`'s own variable to `R FP0`. What holds is that no variable
an emitted instruction mentions is that one.
-/

namespace CompCert4Lean.Allocator.Complete.NoFP0

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.ColoringProper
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

/-! ## Live-range splitting never yields `FP0`'s variable -/

/-- The index of `FP0`'s machine variable. -/
abbrev iF : Nat := 31

theorem machineIndex_FP0 : machineIndex FP0 = iF := by decide

theorem machineIndex_ne {r : mreg} (h : r ≠ FP0) : machineIndex r ≠ iF := by
  cases r <;> first | exact absurd rfl h | decide

/-- No map value is `FP0`'s variable. -/
def VOk (m : IndexMap) : Prop := ∀ (k v : Nat), m[k]? = some v → v ≠ iF

/-- Parent links never lead to `FP0`'s variable. -/
def POk (p : Array Nat) : Prop := ∀ x, x ≠ iF → step p x ≠ iF

/-- Only `FP0`'s variable is fixed to `FP0`. -/
def BadOnly (vs : Array Variable) : Prop :=
  ∀ v x, vs[v]? = some x → x.fixed = some (.R FP0) → v = iF

def EOk (e : RangeInfo) : Prop := VOk e.before ∧ VOk e.after ∧ VOk e.uses ∧ VOk e.definitions

structure SOk (s : RangeState) : Prop where
  size : iF < s.variables.size
  bad : BadOnly s.variables
  parents : POk s.parents
  entries : ∀ e ∈ s.entries, EOk e

theorem vok_empty : VOk ({} : IndexMap) := by
  intro k v h; simp at h

theorem eok_default : EOk ({} : RangeInfo) := ⟨vok_empty, vok_empty, vok_empty, vok_empty⟩

theorem SOk.entry {s : RangeState} (h : SOk s) (i : Nat) : EOk (s.entries[i]?.getD {}) := by
  cases he : s.entries[i]? with
  | none => exact eok_default
  | some e => exact h.entries e (Array.mem_of_getElem? he)

theorem vok_insert {m : IndexMap} {k v : Nat} (hm : VOk m) (hv : v ≠ iF) : VOk (m.insert k v) := by
  intro a b h
  rw [Std.TreeMap.getElem?_insert] at h
  split at h
  · cases h; exact hv
  · exact hm a b h

theorem vok_erase {m : IndexMap} {k : Nat} (hm : VOk m) : VOk (m.erase k) := by
  intro a b h
  rw [Std.TreeMap.getElem?_erase] at h
  split at h
  · cases h
  · exact hm a b h

theorem root_ok {p : Array Nat} (hp : POk p) {x : Nat} (hx : x ≠ iF) : rangeRoot p x ≠ iF :=
  rangeRoot_closed (· ≠ iF) p hp x hx

theorem pok_set {p : Array Nat} (hp : POk p) {a b : Nat} (hb : b ≠ iF) : POk (p.set! a b) := by
  intro x hx
  rw [step_set]
  split
  · exact hb
  · exact hp x hx

theorem pok_push {p : Array Nat} (hp : POk p) {v : Nat} (hv : v ≠ iF) : POk (p.push v) := by
  intro x hx
  have := hp x hx
  unfold step at this ⊢
  rw [Array.getElem?_push]
  split
  · exact hv
  · exact this

theorem unifyRanges_ok {a b : Nat} {s : RangeState} (h : SOk s) (ha : a ≠ iF) (hb : b ≠ iF) :
    SOk (unifyRanges a b s) := by
  unfold unifyRanges
  dsimp only
  split
  · exact h
  · refine ⟨h.size, h.bad, pok_set h.parents ?_, h.entries⟩
    have := root_ok h.parents ha
    have := root_ok h.parents hb
    omega

theorem mergeRanges_ok {left right : IndexMap} {s : RangeState} (h : SOk s) (hl : VOk left)
    (hr : VOk right) : VOk (mergeRanges left right s).1 ∧ SOk (mergeRanges left right s).2 := by
  unfold mergeRanges
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have hpairs : ∀ p ∈ right.toList, p.2 ≠ iF := fun p hp =>
    hr p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
  generalize right.toList = pairs at hpairs
  induction pairs generalizing left s with
  | nil => exact ⟨hl, h⟩
  | cons p rest ih =>
      simp only [List.foldl_cons]
      have hp := hpairs p (List.mem_cons_self)
      have hrest := fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
      split
      · exact ih h (vok_insert hl hp) hrest
      · rename_i prev hprev
        exact ih (unifyRanges_ok h (hl _ _ hprev) hp) hl hrest

theorem newRange_ok {t : typ} {s : RangeState} (h : SOk s) :
    (newRange t s).1 ≠ iF ∧ SOk (newRange t s).2 := by
  have hs := h.size
  refine ⟨by simp [newRange]; omega, ?_⟩
  refine ⟨by simp [newRange]; omega, ?_, pok_push h.parents (by omega), h.entries⟩
  intro v x hv hx
  simp only [newRange, Array.getElem?_push] at hv
  split at hv
  · cases hv; simp at hx
  · exact h.bad v x hv hx

theorem addRanges_ok (types : CompCert4Lean.Backend.RTLtyping.regenv) (regs : List Backend.Registers.reg) {s : RangeState}
    (h : SOk s) : VOk (addRanges types regs s).1 ∧ SOk (addRanges types regs s).2 := by
  unfold addRanges
  suffices ∀ (regs : List Backend.Registers.reg) (m : IndexMap) (s : RangeState), VOk m → SOk s →
      VOk (regs.foldl (fun (acc : IndexMap × RangeState) register =>
        if acc.1.contains (regKey register) then acc
        else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
          (newRange (types register) acc.2).2)) (m, s)).1 ∧
      SOk (regs.foldl (fun (acc : IndexMap × RangeState) register =>
        if acc.1.contains (regKey register) then acc
        else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
          (newRange (types register) acc.2).2)) (m, s)).2 from this regs {} s vok_empty h
  intro regs
  induction regs with
  | nil => intro m s hm hs; exact ⟨hm, hs⟩
  | cons r rest ih =>
      intro m s hm hs
      simp only [List.foldl_cons]
      split
      · exact ih m s hm hs
      · have := newRange_ok (t := types r) hs
        exact ih _ _ (vok_insert hm this.1) this.2

theorem splitAfter_ok {e : RangeInfo} {s : RangeState} (h : SOk s) (he : EOk e) :
    VOk (splitAfter e s).1 ∧ SOk (splitAfter e s).2 := by
  unfold splitAfter
  suffices ∀ (l : List Nat) (acc : IndexMap × RangeState), VOk acc.1 → SOk acc.2 →
      VOk (l.foldl splitAfterStep acc).1 ∧ SOk (l.foldl splitAfterStep acc).2 from
    this _ _ he.2.1 h
  intro l
  induction l with
  | nil => intro acc h1 h2; exact ⟨h1, h2⟩
  | cons x rest ih =>
      intro acc h1 h2
      simp only [List.foldl_cons]
      have := mergeRanges_ok h2 h1 (h2.entry x).1
      exact ih _ this.1 this.2

theorem unifyDefinitions_ok {e : RangeInfo} {after : IndexMap} {s : RangeState} (h : SOk s)
    (he : EOk e) (ha : VOk after) : SOk (unifyDefinitions e after s) := by
  unfold unifyDefinitions
  have hpairs : ∀ p ∈ e.definitions.toList, p.2 ≠ iF := fun p hp =>
    he.2.2.2 p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
  generalize e.definitions.toList = pairs at hpairs
  induction pairs generalizing s with
  | nil => exact h
  | cons p rest ih =>
      simp only [List.foldl_cons]
      refine ih ?_ (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      split
      · rename_i lr hlr
        exact unifyRanges_ok h (hpairs p List.mem_cons_self) (ha _ _ hlr)
      · exact h

theorem splitAcross_ok {e : RangeInfo} {after : IndexMap} (ha : VOk after) :
    VOk (splitAcross e after) := by
  unfold splitAcross
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize e.definitions.toList = pairs
  induction pairs generalizing after with
  | nil => exact ha
  | cons p rest ih => exact ih (vok_erase ha)

theorem sok_set_entry {s : RangeState} (h : SOk s) {i : Nat} {e : RangeInfo} (he : EOk e) :
    SOk { s with entries := s.entries.set! i e } := by
  refine ⟨h.size, h.bad, h.parents, fun e' he' => ?_⟩
  rw [Array.set!_eq_setIfInBounds] at he'
  rcases Array.mem_or_eq_of_mem_setIfInBounds he' with h' | rfl
  · exact h.entries e' h'
  · exact he

theorem splitStep_ok (i : Nat) {s : RangeState} (h : SOk s) : SOk (splitStep i s).1 := by
  unfold splitStep
  split
  · exact h
  · rename_i e he
    have hE := h.entries e (Array.mem_of_getElem? he)
    have h1 := splitAfter_ok h hE
    have h2 := unifyDefinitions_ok (e := e) h1.2 hE h1.1
    have h3 := mergeRanges_ok h2 hE.1 (splitAcross_ok (e := e) h1.1)
    have h4 := mergeRanges_ok h3.2 h3.1 hE.2.2.1
    exact sok_set_entry h4.2 ⟨h4.1, h1.1, hE.2.2⟩

theorem splitFixpoint_ok (pending : List Nat) (queued : IndexSet) (s : RangeState)
    (hinv : SplitInv s) (h : SOk s) : SOk (splitFixpoint pending queued s hinv) := by
  fun_induction splitFixpoint pending queued s hinv
  all_goals first
    | exact h
    | (rename_i ih; exact ih (splitStep_ok _ h))

theorem all_mregs_FP0 : ∀ v < 32, all_mregs[v]? = some FP0 → v = iF := by decide

theorem initial_sok :
    SOk { variables := all_mregs.toArray.map fun register =>
            ({ type := mreg_type register, fixed := some (.R register) } : Variable)
          parents := (List.range (all_mregs.toArray.map fun register =>
            ({ type := mreg_type register, fixed := some (.R register) } : Variable)).size).toArray } := by
  refine ⟨by simp; decide, ?_, fun x hx => by rw [step_range]; exact hx, fun e he => by simp at he⟩
  intro v x hv hx
  simp only [Array.getElem?_map, List.getElem?_toArray] at hv
  cases hr : all_mregs[v]? with
  | none => rw [hr] at hv; cases hv
  | some r =>
      rw [hr] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      subst hv
      simp only [Option.some.injEq, loc.R.injEq] at hx
      subst hx
      have hlt : v < 32 := by
        have := (List.getElem?_eq_some_iff.mp hr).1
        simpa [show all_mregs.length = 32 from rfl] using this
      exact all_mregs_FP0 v hlt hr

theorem forIn_arr_inv {α : Type} (P : RangeState → Prop) (l : Array α) (init : RangeState)
    (body : α → RangeState → Id (ForInStep RangeState))
    (h : ∀ x s, P s → ∃ s', body x s = pure (.yield s') ∧ P s') (hi : P init) :
    P (forIn l init body).run := by
  rw [← Array.forIn_toList]
  exact ColoringInvariants.forIn_id_inv P l.toList body (fun x _ s hs => h x s hs) init hi

theorem forIn_list_inv' {α : Type} (P : RangeState → Prop) (l : List α) (init : RangeState)
    (body : α → RangeState → Id (ForInStep RangeState))
    (h : ∀ x s, P s → ∃ s', body x s = pure (.yield s') ∧ P s') (hi : P init) :
    P (forIn l init body).run :=
  ColoringInvariants.forIn_id_inv P l body (fun x _ s hs => h x s hs) init hi

theorem forIn_range_inv (P : RangeState → Prop) (r : Std.Legacy.Range) (init : RangeState)
    (body : Nat → RangeState → Id (ForInStep RangeState))
    (h : ∀ x s, P s → ∃ s', body x s = pure (.yield s') ∧ P s') (hi : P init) :
    P (forIn r init body).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ColoringInvariants.forIn_id_inv P _ body (fun x _ s hs => h x s hs) init hi

theorem splitInitial_ok {s : RangeState} (h : SOk s) : SOk (splitInitial s) := by
  refine ⟨h.size, h.bad, h.parents, fun e he => ?_⟩
  simp only [splitInitial, Array.mem_map] at he
  obtain ⟨e0, h0, rfl⟩ := he
  have := h.entries e0 h0
  exact ⟨this.2.2.1, vok_empty, this.2.2.1, this.2.2.2⟩

def predUpdate (s : RangeState) (successor index : Nat) : RangeState :=
  let next := s.entries[successor]?.getD {}
  { s with entries := s.entries.set! successor { next with predecessors := index :: next.predecessors } }

theorem splitRanges_ok (source : CompCert4Lean.Backend.RTL.function)
    (types : CompCert4Lean.Backend.RTLtyping.regenv)
    (instructions : Array (CompCert4Lean.Backend.RTL.node × CompCert4Lean.Backend.RTL.instruction))
    (indices : Std.HashMap Nat Nat) (entry : Nat) :
    SOk (splitRanges source types instructions indices entry).1 ∧
      VOk (splitRanges source types instructions indices entry).2 := by
  unfold splitRanges
  simp only [Id.run_bind]
  have step1 : ∀ (x : CompCert4Lean.Backend.RTL.node × CompCert4Lean.Backend.RTL.instruction)
      (s : RangeState), SOk s → SOk { (addRanges types (CompCert4Lean.Backend.RTL.instr_defs x.2).toList
          (addRanges types (CompCert4Lean.Backend.RTL.instr_uses x.2) s).2).2 with
        entries := (addRanges types (CompCert4Lean.Backend.RTL.instr_defs x.2).toList
          (addRanges types (CompCert4Lean.Backend.RTL.instr_uses x.2) s).2).2.entries.push
          { before := (addRanges types (CompCert4Lean.Backend.RTL.instr_uses x.2) s).1
            uses := (addRanges types (CompCert4Lean.Backend.RTL.instr_uses x.2) s).1
            definitions := (addRanges types (CompCert4Lean.Backend.RTL.instr_defs x.2).toList
              (addRanges types (CompCert4Lean.Backend.RTL.instr_uses x.2) s).2).1
            successors := (CompCert4Lean.Backend.RTL.successors_instr x.2).map fun successor =>
              indices[regKey successor]?.getD 0 } } := by
    intro x s hs
    have h1 := addRanges_ok types (CompCert4Lean.Backend.RTL.instr_uses x.2) hs
    have h2 := addRanges_ok types (CompCert4Lean.Backend.RTL.instr_defs x.2).toList h1.2
    refine ⟨h2.2.size, h2.2.bad, h2.2.parents, fun e he => ?_⟩
    rcases Array.mem_push.mp he with he | rfl
    · exact h2.2.entries e he
    · exact ⟨h1.1, vok_empty, h1.1, h2.1⟩
  have step2 : ∀ (s : RangeState) (successor index : Nat), SOk s → SOk (predUpdate s successor index) := by
    intro s successor index hs
    have := hs.entry successor
    exact sok_set_entry hs ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  refine ⟨(mergeRanges_ok (addRanges_ok types source.fn_params ?hL).2
    (addRanges_ok types source.fn_params ?hL).1 (SOk.entry ?hL _).1).2,
    (addRanges_ok types source.fn_params ?hL).1⟩
  case hL =>
    exact splitFixpoint_ok _ _ _ _ (splitInitial_ok (forIn_range_inv SOk _ _ _
      (fun index s hs => ⟨_, rfl, forIn_list_inv' SOk _ _ _
        (fun successor s hs => ⟨_, rfl, step2 s successor index hs⟩) hs⟩)
      (forIn_arr_inv SOk _ _ _ (fun x s hs => ⟨_, rfl, step1 x s hs⟩) initial_sok)))

theorem splitLiveRanges_ok' {source : CompCert4Lean.Backend.RTL.function}
    {types : CompCert4Lean.Backend.RTLtyping.regenv} {r}
    (h : splitLiveRanges source types = .ok r) : SOk r.1 ∧ VOk r.2.1 := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact splitRanges_ok _ _ _ _ _)

/-! ## Calling conventions never name `FP0` -/

open CompCert4Lean.X86.Conventions1 in
theorem nth_ne {l : List mreg} {n} {r : mreg}
    (h : CompCert4Lean.Lib.Coqlib.list_nth_z l n = some r) (hl : FP0 ∉ l) : loc.R r ≠ .R FP0 := by
  intro he; cases he
  exact hl (CompCert4Lean.Lib.Coqlib.list_nth_z_in _ l n FP0 h)

/-- An argument location that is not `FP0`. -/
def PairOk (p : rpair loc) : Prop := ∀ l, p = .One l → l ≠ .R FP0

open CompCert4Lean.X86.Conventions1 in
theorem loc_arguments_ok (cfg : CompCert4Lean.Config.CompilerConfig) (sg : signature) :
    ∀ p ∈ loc_arguments cfg sg, PairOk p := by
  have h64 : ∀ tys ir fr ofs, ∀ p ∈ loc_arguments_elf64 tys ir fr ofs, PairOk p := by
    intro tys
    induction tys with
    | nil => intro _ _ _ p hp; cases hp
    | cons ty tys ih =>
        intro ir fr ofs p hp
        simp only [loc_arguments_elf64] at hp
        split at hp <;> split at hp
        all_goals
          rcases List.mem_cons.mp hp with hp | hp
          · subst hp
            intro l hl
            injection hl with hl
            subst hl
            first
              | (intro h; cases h; done)
              | exact nth_ne ‹_› (by decide)
          · exact ih _ _ _ p hp
  have hw : ∀ tys r ofs, ∀ p ∈ loc_arguments_win64 tys r ofs, PairOk p := by
    intro tys
    induction tys with
    | nil => intro _ _ p hp; cases hp
    | cons ty tys ih =>
        intro r ofs p hp
        simp only [loc_arguments_win64] at hp
        split at hp <;> split at hp
        all_goals
          rcases List.mem_cons.mp hp with hp | hp
          · subst hp
            intro l hl
            injection hl with hl
            subst hl
            first
              | (intro h; cases h; done)
              | exact nth_ne ‹_› (by decide)
          · exact ih _ _ p hp
  unfold loc_arguments
  split
  · split
    · exact hw _ _ _
    · exact h64 _ _ _ _
  · rename_i h; exact absurd rfl h

theorem loc_parameters_ok (cfg : CompCert4Lean.Config.CompilerConfig) (sg : signature) :
    ∀ p ∈ CompCert4Lean.Backend.Conventions.loc_parameters cfg sg, PairOk p := by
  intro p hp
  simp only [CompCert4Lean.Backend.Conventions.loc_parameters, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  intro l hl
  cases q with
  | One l0 =>
      simp only [map_rpair, rpair.One.injEq] at hl
      subst hl
      have := loc_arguments_ok cfg sg _ hq l0 rfl
      unfold CompCert4Lean.Backend.Conventions.parameter_of_argument
      split
      · exact fun h => nomatch h
      · exact this
  | Twolong _ _ => simp [map_rpair] at hl

theorem loc_result_ne (sg : signature) :
    ∀ r, CompCert4Lean.X86.Conventions1.loc_result sg = .One r → r ≠ FP0 := by
  intro r h
  simp only [CompCert4Lean.X86.Conventions1.loc_result, CompCert4Lean.X86.Conventions1.loc_result_64,
    show CompCert4Lean.X86_64.Archi.ptr64 = true from rfl, if_true] at h
  split at h <;> (cases h; decide)

/-! ## XTL construction -/

structure BI (st : BuildState) : Prop where
  size : iF < st.variables.size
  bad : BadOnly st.variables
  locs : ∃ locs, st.fixedLocations = some locs ∧ ∀ p ∈ locs, p.2 = iF → p.1 = .R FP0

/-- `m` keeps `BI` and its result satisfies `P`. -/
def RetI {α : Type} (m : BuildM α) (P : α → Prop) : Prop :=
  ∀ s a s', BI s → m.run s = .ok (a, s') → BI s' ∧ P a

theorem retI_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : RetI (pure a : BuildM α) P := by
  intro s b s' hs hr
  simp only [StateT.run_pure] at hr
  cases hr
  exact ⟨hs, h⟩

theorem RetI.bind {α β : Type} {m : BuildM α} {k : α → BuildM β} {P : α → Prop} {Q : β → Prop}
    (hm : RetI m P) (hk : ∀ a, P a → RetI (k a) Q) : RetI (m >>= k) Q := by
  intro s b s' hs h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  have := hm s r.1 r.2 hs hr
  exact hk r.1 this.2 r.2 b s' this.1 h

theorem RetI.mono {α : Type} {m : BuildM α} {P Q : α → Prop} (h : RetI m P) (hpq : ∀ a, P a → Q a) :
    RetI m Q := fun s a s' hs hr => let h' := h s a s' hs hr; ⟨h'.1, hpq a h'.2⟩

theorem retI_throw {α : Type} (msg : String) (P : α → Prop) : RetI (throw msg : BuildM α) P := by
  intro s a s' _ h
  cases h

theorem retI_liftM {α : Type} {e : Except String α} {P : α → Prop} (h : ∀ r, e = .ok r → P r) :
    RetI (liftM e : BuildM α) P := by
  intro s a s' hs hr
  cases he : e with
  | error _ => rw [he] at hr; cases hr
  | ok r =>
    rw [he] at hr
    cases hr
    exact ⟨hs, h _ he⟩

theorem retI_fresh (t : typ) : RetI (fresh t) (· ≠ iF) := by
  intro s a s' hs h
  unfold fresh at h
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind] at h
  cases h
  have := hs.size
  refine ⟨⟨by simp; omega, ?_, hs.locs⟩, by omega⟩
  intro v x hv hx
  rw [Array.getElem?_push] at hv
  split at hv
  · cases hv; simp at hx
  · exact hs.bad v x hv hx

theorem locEqual_iff {a b : loc} : locEqual a b = true ↔ a = b := by
  unfold locEqual
  cases Loc.eq a b <;> simp_all

theorem forIn_stateT_inv {α β σ ε : Type} (Q : β → σ → Prop) :
    ∀ (l : List α) (f : α → β → StateT σ (Except ε) (ForInStep β)),
    (∀ x ∈ l, ∀ b s r s', Q b s → (f x b).run s = .ok (r, s') → Q r.value s') →
    ∀ (b0 : β) (s : σ) (r : β) (s' : σ), Q b0 s → (forIn l b0 f).run s = .ok (r, s') → Q r s'
  | [], f, _, b0, s, r, s', hq, h => by
      simp only [List.forIn_nil, StateT.run_pure] at h
      cases h; exact hq
  | x :: rest, f, hf, b0, s, r, s', hq, h => by
      simp only [List.forIn_cons, StateT.run_bind] at h
      cases hx : (f x b0).run s with
      | error e => rw [hx] at h; cases h
      | ok p =>
          rw [hx] at h
          obtain ⟨step, s1⟩ := p
          have hq1 := hf x List.mem_cons_self b0 s step s1 hq hx
          cases step with
          | done b => cases h; exact hq1
          | yield b =>
              exact forIn_stateT_inv Q rest f (fun y hy => hf y (List.mem_cons_of_mem _ hy)) b s1 r s'
                hq1 h

theorem retI_fixed (l : loc) (hl : l ≠ .R FP0) : RetI (fixed l) (· ≠ iF) := by
  intro s a s' hs h
  obtain ⟨locs, hlocs, hgood⟩ := hs.locs
  unfold fixed at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hlocs, Option.isNone_some] at h
  generalize hf : StateT.run (m := Except String) (forIn locs ((none : Option Nat), ()) _) s = res at h
  cases res with
  | error e => cases h
  | ok p =>
  obtain ⟨⟨found, _⟩, s1⟩ := p
  rw [← Array.forIn_toList] at hf
  have hq := forIn_stateT_inv (fun (b : Option Nat × Unit) st => st = s ∧ ∀ i, b.1 = some i → i ≠ iF)
    _ _ ?_ _ _ _ _ ⟨rfl, by simp⟩ hf
  · obtain ⟨rfl, hfound⟩ := hq
    simp only [bind, Except.bind] at h
    cases found with
    | some i =>
        simp only [StateT.run_pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hs, hfound _ rfl⟩
    | none =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := hs.size
        refine ⟨⟨by simp; omega, ?_, _, rfl, ?_⟩, by omega⟩
        · intro v x hv hx
          rw [Array.getElem?_push] at hv
          split at hv
          · cases hv; exact absurd hx (by simpa using hl)
          · exact hs.bad v x hv hx
        · intro p hp hpi
          rcases Array.mem_push.mp hp with hp | rfl
          · exact hgood p hp hpi
          · simp at hpi; omega
  · intro x hx b st r st' ⟨hst, _⟩ hr
    subst hst
    split at hr
    · rename_i heq
      simp only [StateT.run_pure, Bool.false_eq_true, ite_false] at hr
      cases hr
      refine ⟨rfl, fun i hi => ?_⟩
      simp at hi
      subst hi
      intro hi
      have := hgood x (Array.mem_toList_iff.mp hx) hi
      rw [locEqual_iff] at heq
      exact hl (heq ▸ this)
    · simp only [StateT.run_pure] at hr
      cases hr
      exact ⟨rfl, by simp⟩

open CompCert4Lean.Allocator.Complete.EmissionLocations

/-- No instruction mentions `FP0`'s variable. -/
def Refs (xs : List XInstruction) : Prop := ∀ x ∈ xs, ∀ v ∈ xrefs x, v ≠ iF

def NotF (vs : List Nat) : Prop := ∀ v ∈ vs, v ≠ iF

theorem refs_append {a b : List XInstruction} (ha : Refs a) (hb : Refs b) : Refs (a ++ b) := by
  intro x hx; rcases List.mem_append.mp hx with h | h; exact ha x h; exact hb x h

theorem refs_one (x : XInstruction) (h : ∀ v ∈ xrefs x, v ≠ iF) : Refs [x] := by
  intro y hy; simp at hy; subst hy; exact h

theorem moveList_refs {a b : List Nat} {r : List XInstruction} (ha : NotF a) (hb : NotF b)
    (h : moveList a b = .ok r) : Refs r := by
  unfold moveList at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
    intro t ht
    simp only [List.mem_filterMap] at ht
    obtain ⟨⟨x, y⟩, hp, hxy⟩ := ht
    split at hxy
    · cases hxy
    · cases hxy
      intro v hv
      simp only [xrefs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ha _ (List.of_mem_zip hp).1
      · exact hb _ (List.of_mem_zip hp).2
  · cases h

theorem retI_moveList {a b : List Nat} (ha : NotF a) (hb : NotF b) :
    RetI (liftM (moveList a b) : BuildM _) Refs :=
  retI_liftM fun _ h => moveList_refs ha hb h

theorem retI_parallel {a b : List Nat} (ha : NotF a) (hb : NotF b) : RetI (parallel a b) Refs := by
  unfold parallel
  simp only
  split
  · split
    · exact retI_pure (fun x hx => by cases hx)
    · exact retI_moveList ha hb
    · refine RetI.bind (retI_fresh _) fun t1 h1 => RetI.bind (retI_fresh _) fun t2 h2 =>
        retI_pure (refs_one (.parmove _ _ _ _) fun v hv => ?_)
      simp only [xrefs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (hv | hv) | rfl | rfl
      · exact ha v hv
      · exact hb v hv
      · exact h1
      · exact h2
  · exact RetI.bind (retI_throw _ (fun _ => False)) fun _ h => h.elim

theorem retI_mapM {α β : Type} {f : α → BuildM β} {P : α → Prop} {Q : β → Prop}
    (hf : ∀ a, P a → RetI (f a) Q) : ∀ (l : List α), (∀ a ∈ l, P a) →
      RetI (l.mapM f) (fun r => ∀ b ∈ r, Q b)
  | [], _ => by simpa using retI_pure (P := fun r : List β => ∀ b ∈ r, Q b) (a := []) (by simp)
  | a :: l, hl => by
      rw [List.mapM_cons]
      exact RetI.bind (hf a (hl a List.mem_cons_self)) fun b hb =>
        RetI.bind (retI_mapM hf l (fun x hx => hl x (List.mem_cons_of_mem _ hx))) fun r hr =>
          retI_pure (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hb
            · exact hr c hc)

theorem retI_fixedPairs (cfg : CompCert4Lean.Config.CompilerConfig) {ls : List (rpair loc)}
    (hl : ∀ p ∈ ls, PairOk p) : RetI (fixedPairs ls) NotF := by
  unfold fixedPairs
  refine retI_mapM (P := PairOk) (fun p hp => ?_) ls hl
  split
  · exact retI_fixed _ (hp _ rfl)
  · exact retI_throw _ _

theorem retI_resultLocation (sg : signature) : RetI (resultLocation sg) (· ≠ iF) := by
  unfold resultLocation
  split
  · rename_i r hr
    exact retI_pure (machineIndex_ne (loc_result_ne sg r hr))
  · exact retI_throw _ _

/-- A list of optional pinned registers, none of them `FP0`. -/
def ConsOk (cs : List (Option mreg)) : Prop := ∀ c ∈ cs, ∀ m, c = some m → m ≠ FP0

theorem operationConstraints_ok (op : CompCert4Lean.X86.Op.operation) :
    ConsOk (operationConstraints op).1 ∧ ∀ m, (operationConstraints op).2 = some m → m ≠ FP0 := by
  unfold operationConstraints ConsOk
  split <;> simp

theorem builtinConstraints_ok (ef : external_function) :
    ConsOk (builtinConstraints ef).1 ∧ ConsOk (builtinConstraints ef).2 := by
  unfold builtinConstraints ConsOk
  repeat' split
  all_goals simp

theorem pin_ok {c : Option mreg} {v : Nat} (hc : ∀ m, c = some m → m ≠ FP0) (hv : v ≠ iF) :
    (c.map machineIndex).getD v ≠ iF := by
  cases c with
  | none => exact hv
  | some m => exact machineIndex_ne (hc m rfl)

theorem constrainRegisters_ok : ∀ (vs : List Nat) (cs : List (Option mreg)), NotF vs → ConsOk cs →
    NotF (constrainRegisters vs cs)
  | [], _, _, _ => by simp [constrainRegisters, NotF]
  | v :: vs, [], h, _ => by simpa [constrainRegisters] using h
  | v :: vs, c :: cs, h, hc => by
      simp only [constrainRegisters]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact pin_ok (hc c List.mem_cons_self) (h v List.mem_cons_self)
      · exact constrainRegisters_ok vs cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
          (fun x hx => hc x (List.mem_cons_of_mem _ hx)) w hw

theorem consOk_tail {c : Option mreg} {cs : List (Option mreg)} (h : ConsOk (c :: cs)) : ConsOk cs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem constrainBuiltinArg_ok : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)),
    NotF (params_of_builtin_arg a) → ConsOk cs →
    NotF (params_of_builtin_arg (constrainBuiltinArg a cs).1) ∧ ConsOk (constrainBuiltinArg a cs).2
  | .BA v, c :: cs, h, hc => by
      simp only [constrainBuiltinArg, params_of_builtin_arg]
      refine ⟨fun w hw => ?_, consOk_tail hc⟩
      simp at hw; subst hw
      exact pin_ok (hc c List.mem_cons_self) (h v (by simp [params_of_builtin_arg]))
  | .BA v, [], h, hc => by simpa [constrainBuiltinArg] using And.intro h hc
  | .BA_splitlong x y, cs, h, hc => by
      simp only [constrainBuiltinArg, params_of_builtin_arg] at h ⊢
      have hx := constrainBuiltinArg_ok x cs (fun v hv => h v (List.mem_append_left _ hv)) hc
      have hy := constrainBuiltinArg_ok y _ (fun v hv => h v (List.mem_append_right _ hv)) hx.2
      exact ⟨fun v hv => by
        rcases List.mem_append.mp hv with hv | hv; exact hx.1 v hv; exact hy.1 v hv, hy.2⟩
  | .BA_addptr x y, cs, h, hc => by
      simp only [constrainBuiltinArg, params_of_builtin_arg] at h ⊢
      have hx := constrainBuiltinArg_ok x cs (fun v hv => h v (List.mem_append_left _ hv)) hc
      have hy := constrainBuiltinArg_ok y _ (fun v hv => h v (List.mem_append_right _ hv)) hx.2
      exact ⟨fun v hv => by
        rcases List.mem_append.mp hv with hv | hv; exact hx.1 v hv; exact hy.1 v hv, hy.2⟩
  | .BA_int _, cs, h, hc | .BA_long _, cs, h, hc | .BA_float _, cs, h, hc
  | .BA_single _, cs, h, hc | .BA_loadstack .., cs, h, hc | .BA_addrstack _, cs, h, hc
  | .BA_loadglobal .., cs, h, hc | .BA_addrglobal .., cs, h, hc => by
      simp only [constrainBuiltinArg]; exact ⟨h, hc⟩

theorem params_args_cons {α : Type} (a : builtin_arg α) (as : List (builtin_arg α)) :
    params_of_builtin_args (a :: as) = params_of_builtin_arg a ++ params_of_builtin_args as := rfl

theorem constrainBuiltinArgs_ok : ∀ (as : List (builtin_arg Nat)) (cs : List (Option mreg)),
    NotF (params_of_builtin_args as) → ConsOk cs →
    NotF (params_of_builtin_args (constrainBuiltinArgs as cs).1)
  | [], cs, h, _ => by simpa [constrainBuiltinArgs] using h
  | a :: as, cs, h, hc => by
      simp only [constrainBuiltinArgs, params_args_cons] at h ⊢
      have ha := constrainBuiltinArg_ok a cs (fun v hv => h v (List.mem_append_left _ hv)) hc
      have hs := constrainBuiltinArgs_ok as _ (fun v hv => h v (List.mem_append_right _ hv)) ha.2
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact ha.1 v hv
      · exact hs v hv

theorem constrainBuiltinResult_ok : ∀ (a : builtin_res Nat) (cs : List (Option mreg)),
    NotF (params_of_builtin_res a) → ConsOk cs →
    NotF (params_of_builtin_res (constrainBuiltinResult a cs).1) ∧
      ConsOk (constrainBuiltinResult a cs).2
  | .BR v, c :: cs, h, hc => by
      simp only [constrainBuiltinResult, params_of_builtin_res]
      refine ⟨fun w hw => ?_, consOk_tail hc⟩
      simp at hw; subst hw
      exact pin_ok (hc c List.mem_cons_self) (h v (by simp [params_of_builtin_res]))
  | .BR v, [], h, hc => by simpa [constrainBuiltinResult] using And.intro h hc
  | .BR_none, cs, h, hc => by simp only [constrainBuiltinResult]; exact ⟨h, hc⟩
  | .BR_splitlong x y, cs, h, hc => by
      simp only [constrainBuiltinResult, params_of_builtin_res] at h ⊢
      have hx := constrainBuiltinResult_ok x cs (fun v hv => h v (List.mem_append_left _ hv)) hc
      have hy := constrainBuiltinResult_ok y _ (fun v hv => h v (List.mem_append_right _ hv)) hx.2
      exact ⟨fun v hv => by
        rcases List.mem_append.mp hv with hv | hv; exact hx.1 v hv; exact hy.1 v hv, hy.2⟩

theorem params_map_arg {α : Type} {f : α → Nat} : ∀ (a : builtin_arg α),
    params_of_builtin_arg (map_builtin_arg f a) = (params_of_builtin_arg a).map f
  | .BA _ => rfl
  | .BA_splitlong x y => by
      simp [map_builtin_arg, params_of_builtin_arg, params_map_arg x, params_map_arg y]
  | .BA_addptr x y => by
      simp [map_builtin_arg, params_of_builtin_arg, params_map_arg x, params_map_arg y]
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack .. | .BA_addrstack _
  | .BA_loadglobal .. | .BA_addrglobal .. => rfl

theorem params_map_args {α : Type} {f : α → Nat} : ∀ (as : List (builtin_arg α)),
    params_of_builtin_args (as.map (map_builtin_arg f)) = (params_of_builtin_args as).map f
  | [] => rfl
  | a :: as => by
      rw [List.map_cons, params_args_cons, params_args_cons, params_map_arg, params_map_args as,
        List.map_append]

theorem params_map_res {α : Type} {f : α → Nat} : ∀ (a : builtin_res α),
    params_of_builtin_res (map_builtin_res f a) = (params_of_builtin_res a).map f
  | .BR _ => rfl
  | .BR_none => rfl
  | .BR_splitlong x y => by
      simp [map_builtin_res, params_of_builtin_res, params_map_res x, params_map_res y]

theorem notF_nil : NotF [] := fun _ h => by cases h
theorem notF_cons {v : Nat} {vs : List Nat} (h : v ≠ iF) (hs : NotF vs) : NotF (v :: vs) := by
  intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact h; exact hs w hw
theorem notF_append {a b : List Nat} (ha : NotF a) (hb : NotF b) : NotF (a ++ b) := by
  intro w hw; rcases List.mem_append.mp hw with hw | hw; exact ha w hw; exact hb w hw
theorem notF_map {α : Type} {f : α → Nat} {l : List α} (h : ∀ a, f a ≠ iF) : NotF (l.map f) := by
  intro w hw; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw; exact h a
theorem notF_tail {l : List Nat} (h : NotF l) : NotF l.tail := by
  cases l with
  | nil => exact notF_nil
  | cons a l => exact fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem lookup_ok {p : Array Nat} (hp : POk p) {m : IndexMap} (hm : VOk m) (k : Nat) :
    rangeRoot p ((m[k]?).getD 0) ≠ iF := by
  apply root_ok hp
  cases h : m[k]? with
  | none => decide
  | some v => exact hm k v h

theorem target_ok {use : CompCert4Lean.Backend.Registers.reg → Nat} (hu : ∀ r, use r ≠ iF)
    (t : CompCert4Lean.Backend.Registers.reg ⊕ ident) :
    NotF (match (match t with | .inl r => Sum.inl (use r) | .inr i => Sum.inr i : Nat ⊕ ident) with
      | .inl v => [v] | .inr _ => []) := by
  cases t with
  | inl r => exact notF_cons (hu r) notF_nil
  | inr _ => exact notF_nil

theorem retI_makeBlock (cfg : CompCert4Lean.Config.CompilerConfig) (sg : signature)
    (types : CompCert4Lean.Backend.RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo)
    (i : CompCert4Lean.Backend.RTL.instruction) (hp : POk ranges.parents) (hi : EOk info) :
    RetI (makeBlock cfg sg types ranges info i) Refs := by
  have hu := fun r => lookup_ok hp hi.1 (regKey r)
  have hd := fun r => lookup_ok hp hi.2.2.2 (regKey r)
  have hbr : ∀ s, Refs [.branch s] := fun s => refs_one _ (fun v hv => by cases hv)
  unfold makeBlock
  simp only
  split
  · split
    next => exact retI_pure (hbr _)
    next =>
      exact RetI.bind (retI_moveList (notF_cons (hu _) notF_nil) (notF_cons (hd _) notF_nil))
        fun r hr => retI_pure (refs_append hr (hbr _))
    next =>
      rename_i op args dst _ _ _
      have hca := constrainRegisters_ok _ _ (notF_map (l := args) hu) (operationConstraints_ok op).1
      have hcr := pin_ok (operationConstraints_ok op).2 (hd dst)
      split
      · refine RetI.bind (retI_fresh _) fun t ht => ?_
        refine RetI.bind (retI_pure (P := fun p : List Nat × Nat => NotF p.1 ∧ p.2 ≠ iF)
          ⟨notF_cons ht (notF_tail hca), ht⟩) fun p hp => ?_
        exact RetI.bind (retI_moveList (notF_map hu) hp.1) fun r1 h1 =>
          RetI.bind (retI_moveList (notF_cons hp.2 notF_nil) (notF_cons (hd _) notF_nil)) fun r2 h2 =>
            retI_pure (refs_append (refs_append (refs_append h1
              (refs_one (.op _ _ _) fun v hv => notF_cons hp.2 hp.1 v hv)) h2) (hbr _))
      · refine RetI.bind (retI_pure (P := fun p : List Nat × Nat => NotF p.1 ∧ p.2 ≠ iF)
          ⟨hca, hcr⟩) fun p hp => ?_
        exact RetI.bind (retI_moveList (notF_map hu) hp.1) fun r1 h1 =>
          RetI.bind (retI_moveList (notF_cons hp.2 notF_nil) (notF_cons (hd _) notF_nil)) fun r2 h2 =>
            retI_pure (refs_append (refs_append (refs_append h1
              (refs_one (.op _ _ _) fun v hv => notF_cons hp.2 hp.1 v hv)) h2) (hbr _))
    next =>
      exact retI_pure (refs_append (refs_one (.load _ _ _ _) (notF_cons (hd _) (notF_map hu))) (hbr _))
    next =>
      exact retI_pure (refs_append (refs_one (.store _ _ _ _) (notF_cons (hu _) (notF_map hu))) (hbr _))
    next =>
      exact RetI.bind (retI_fixedPairs cfg (loc_arguments_ok _ _)) fun ls hls =>
        RetI.bind (retI_resultLocation _) fun res hres =>
        RetI.bind (retI_parallel (notF_map hu) hls) fun r1 h1 =>
        RetI.bind (retI_parallel (notF_cons hres notF_nil) (notF_cons (hd _) notF_nil)) fun r2 h2 =>
          retI_pure (refs_append (refs_append (refs_append h1 (refs_one (.call _ _ _ _)
            (notF_append (notF_append (target_ok hu _) hls) (notF_cons hres notF_nil)))) h2) (hbr _))
    next =>
      exact RetI.bind (retI_fixedPairs cfg (loc_arguments_ok _ _)) fun ls hls =>
        RetI.bind (retI_parallel (notF_map hu) hls) fun r1 h1 =>
          retI_pure (refs_append h1 (refs_one (.tailcall _ _ _) (notF_append (target_ok hu _) hls)))
    next =>
      rename_i ef args res _ _
      have ha : NotF (params_of_builtin_args (args.map (map_builtin_arg
          (fun register => rangeRoot ranges.parents (info.before[regKey register]?.getD 0))))) := by
        rw [params_map_args]; exact notF_map hu
      have hr : NotF (params_of_builtin_res (map_builtin_res
          (fun register => rangeRoot ranges.parents (info.definitions[regKey register]?.getD 0)) res)) := by
        rw [params_map_res]; exact notF_map hd
      have hca := constrainBuiltinArgs_ok _ _ ha (builtinConstraints_ok ef).1
      have hcr := (constrainBuiltinResult_ok _ _ hr (builtinConstraints_ok ef).2).1
      exact RetI.bind (retI_moveList ha hca) fun r1 h1 =>
        RetI.bind (retI_moveList hcr hr) fun r2 h2 =>
          retI_pure (refs_append (refs_append (refs_append h1 (refs_one (.builtin _ _ _) (notF_append hca hcr))) h2)
            (hbr _))
    next => exact retI_pure (refs_one (.cond _ _ _ _) (notF_map hu))
    next => exact retI_pure (refs_one (.jumptable _ _) (notF_cons (hu _) notF_nil))
    next => exact retI_pure (refs_one (.ret _) notF_nil)
    next =>
      exact RetI.bind (retI_resultLocation _) fun res hres =>
        RetI.bind (retI_parallel (notF_cons (hu _) notF_nil) (notF_cons hres notF_nil)) fun r1 h1 =>
          retI_pure (refs_append h1 (refs_one (.ret _) (notF_cons hres notF_nil)))
  · exact retI_throw _ _

theorem forIn'_retI {α σ : Type} (P : σ → Prop) :
    ∀ (ys : List α) (f : (a : α) → a ∈ ys → σ → BuildM (ForInStep σ)) (s0 : σ),
      (∀ x (hx : x ∈ ys) s, P s → RetI (f x hx s) (fun r => ∃ s', r = .yield s' ∧ P s')) →
      P s0 → RetI (forIn' ys s0 f) P
  | [], f, s0, _, hp => by simpa using retI_pure (P := P) hp
  | y :: ys, f, s0, hstep, hp => by
      rw [List.forIn'_cons]
      refine RetI.bind (hstep y List.mem_cons_self s0 hp) fun r ⟨s', hr, hp'⟩ => ?_
      subst hr
      simpa using forIn'_retI P ys _ s' (fun x hx s h => hstep x (List.mem_cons_of_mem y hx) s h) hp'

theorem fixedMachineLocations_ok : ∀ p ∈ fixedMachineLocations, p.2 = iF → p.1 = .R FP0 := by
  decide

/-- The XTL-level `FP0` facts: only variable `iF` is fixed to `FP0`, and no
instruction mentions it. -/
structure XGood (X : XFunction) : Prop where
  size : iF < X.variables.size
  bad : BadOnly X.variables
  refs : ∀ blk ∈ X.blocks.toList, Refs blk.instructions

theorem buildXTL_good (cfg : CompCert4Lean.Config.CompilerConfig) (f : CompCert4Lean.Backend.RTL.function)
    (types : CompCert4Lean.Backend.RTLtyping.regenv) {X : XFunction} (h : buildXTL cfg f types = .ok X) :
    XGood X := by
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  have hr := splitLiveRanges_ok' hv
  obtain ⟨ranges, params, ins⟩ := v
  simp only at hr
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hinit : BI { variables := ranges.variables, fixedLocations := some fixedMachineLocations } :=
    ⟨hr.1.size, hr.1.bad, _, rfl, fixedMachineLocations_ok⟩
  have := (RetI.bind (P := fun arr : Array XBlock => ∀ b ∈ arr, Refs b.instructions)
    (Q := fun arr : Array XBlock => ∀ b ∈ arr, Refs b.instructions) ?_ ?_) _ _ _ hinit hw
  · exact ⟨this.1.size, this.1.bad, fun b hb => this.2 b (Array.mem_toList_iff.mp hb)⟩
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine forIn'_retI (fun arr : Array XBlock => ∀ b ∈ arr, Refs b.instructions) _ _ _ ?_
      (fun b hb => by simp at hb)
    intro x hx arr harr
    simp only
    refine RetI.bind (retI_makeBlock _ _ _ _ _ _ hr.1.parents (hr.1.entry _)) fun code hc =>
      retI_pure ⟨_, rfl, fun b hb => ?_⟩
    rcases Array.mem_push.mp hb with hb | rfl
    · exact harr b hb
    · exact hc
  · intro arr harr
    split
    · refine RetI.bind (retI_fixedPairs cfg (loc_parameters_ok _ _)) fun ls hls =>
        RetI.bind (retI_parallel hls (notF_map (fun r => lookup_ok hr.1.parents hr.2 (regKey r))))
          fun code hc => retI_pure fun b hb => ?_
      rcases Array.mem_push.mp hb with hb | rfl
      · obtain ⟨b0, hb0, _, hi⟩ := ShapeMatching.mem_modify_same (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
        rw [hi]; exact harr b0 hb0
      · exact refs_append hc (refs_one _ (fun v hv => by cases hv))
    · exact retI_throw _ _

/-! ## Dead-code elimination -/

theorem mem_params_args {α : Type} {v : α} : ∀ {as : List (builtin_arg α)},
    v ∈ params_of_builtin_args as → ∃ a ∈ as, v ∈ params_of_builtin_arg a
  | [], h => by simp [params_of_builtin_args] at h
  | a :: as, h => by
      rw [params_args_cons] at h
      rcases List.mem_append.mp h with h | h
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, hv⟩ := mem_params_args h
        exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩

theorem mem_params_args' {α : Type} {v : α} {a : builtin_arg α} {as : List (builtin_arg α)}
    (ha : a ∈ as) (hv : v ∈ params_of_builtin_arg a) : v ∈ params_of_builtin_args as := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
      rw [params_args_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (ih ha)

theorem keepDebug_sub (keep : builtin_arg Nat → Bool) : ∀ (dropped l : List (builtin_arg Nat)),
    ∀ a ∈ keepDebugArguments.go keep dropped l, a ∈ l
  | _, [], a, h => by simp [keepDebugArguments.go] at h
  | dropped, b :: l, a, h => by
      simp only [keepDebugArguments.go] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepDebug_sub keep [] l a h)
      · exact List.mem_cons_of_mem _ (keepDebug_sub keep _ l a h)

theorem eliminateInstruction_refs (F : XFunction) (x : XInstruction) (after : IndexSet)
    (h : Refs [x]) : Refs (eliminateInstruction F x after) := by
  have hx : ∀ v ∈ xrefs x, v ≠ iF := h x List.mem_cons_self
  cases x
  case parmove ss ds t1 t2 =>
    simp only [xrefs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hp : ∀ p ∈ (ss.zip ds).filter (fun (pair : Nat × Nat) =>
        after.contains pair.2 || fixedStack F pair.1), p.1 ≠ iF ∧ p.2 ≠ iF := by
      intro p hp
      have := (List.of_mem_zip (List.mem_filter.mp hp).1)
      exact ⟨hx _ (.inl (.inl this.1)), hx _ (.inl (.inr this.2))⟩
    simp only [eliminateInstruction]
    split
    · intro y hy; cases hy
    · rename_i a b hab
      have := hp (a, b) (by rw [hab]; exact List.mem_cons_self)
      refine refs_one _ fun v hv => ?_
      simp only [xrefs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact this.1
      · exact this.2
    · refine refs_one _ fun v hv => ?_
      simp only [xrefs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩) | rfl | rfl
      · exact (hp p hp').1
      · exact (hp p hp').2
      · exact hx _ (.inr (.inl rfl))
      · exact hx _ (.inr (.inr rfl))
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      simp only [eliminateInstruction]
      refine refs_one _ fun v hv => ?_
      simp only [xrefs, List.mem_append] at hv hx
      rcases hv with hv | hv
      · obtain ⟨a, ha, hva⟩ := mem_params_args hv
        exact hx v (.inl (mem_params_args' (keepDebug_sub _ _ _ a ha) hva))
      · exact hx v (.inr hv)
    all_goals (simp only [eliminateInstruction]; exact h)
  all_goals simp only [eliminateInstruction]
  all_goals first
    | exact h
    | (split
       · exact h
       · intro y hy; cases hy)

theorem eliminateBlock_refs (F : XFunction) (A : IndexSet) :
    ∀ (is : List XInstruction), Refs is → Refs (LivenessSound.eliminateBlock F is A)
  | [], _ => by simp [LivenessSound.eliminateBlock, Refs]
  | x :: is, h => by
      have ih := eliminateBlock_refs F A is (fun y hy => h y (List.mem_cons_of_mem _ hy))
      unfold LivenessSound.eliminateBlock at ih ⊢
      simp only [List.foldr_cons]
      exact refs_append (eliminateInstruction_refs F x _ (refs_one _ (h x List.mem_cons_self))) ih

theorem eliminateDeadCode_good (F : XFunction) (L : Liveness) (h : XGood F) :
    XGood (eliminateDeadCode F L).1 := by
  have hv : (eliminateDeadCode F L).1.variables = F.variables := by
    unfold eliminateDeadCode; simp only [Id.run]; rfl
  refine ⟨hv ▸ h.size, hv ▸ h.bad, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := LivenessSound.eliminateDeadCode_blocks F L i
  rw [Array.getElem?_eq_getElem (by simpa using hi)] at this
  cases h0 : F.blocks[i]? with
  | none => rw [h0] at this; cases this
  | some b0 =>
      rw [h0] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [Array.getElem_toList, this]
      exact eliminateBlock_refs F _ _ (h.refs b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h0)))

/-! ## Spill rounds -/

structure SI (s : SpillState) : Prop where
  size : iF < s.variables.size
  bad : BadOnly s.variables
  eqs : ∀ e ∈ s.equations, e.value ≠ iF ∧ e.temporary ≠ iF
  code : Refs s.code.toList

def RetS {α : Type} (m : SpillM α) (P : α → Prop) : Prop :=
  ∀ s a s', SI s → m.run s = .ok (a, s') → SI s' ∧ P a

theorem retS_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : RetS (pure a : SpillM α) P := by
  intro s b s' hs hr
  simp only [StateT.run_pure] at hr
  cases hr
  exact ⟨hs, h⟩

theorem RetS.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {P : α → Prop} {Q : β → Prop}
    (hm : RetS m P) (hk : ∀ a, P a → RetS (k a) Q) : RetS (m >>= k) Q := by
  intro s b s' hs h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  have := hm s r.1 r.2 hs hr
  exact hk r.1 this.2 r.2 b s' this.1 h

theorem RetS.seq {α β : Type} {m : SpillM α} {k : SpillM β} {Q : β → Prop}
    (hm : RetS m (fun _ => True)) (hk : RetS k Q) : RetS (m >>= fun _ => k) Q :=
  RetS.bind hm fun _ _ => hk

theorem retS_throw {α : Type} (msg : String) (P : α → Prop) : RetS (throw msg : SpillM α) P := by
  intro s a s' _ h
  cases h

theorem retS_modify (f : SpillState → SpillState) (hf : ∀ s, SI s → SI (f s)) :
    RetS (modify f : SpillM Unit) (fun _ => True) := by
  intro s a s' hs h
  simp only [StateT.run_modify] at h
  cases h
  exact ⟨hf s hs, trivial⟩

theorem trim_sub : ∀ (n m : Nat) (l : List Equation), ∀ e ∈ trimEquations n m l,
    ∃ e0 ∈ l, e.value = e0.value ∧ e.temporary = e0.temporary
  | 0, _, _, e, h => by simp [trimEquations] at h
  | _ + 1, _, [], e, h => by simp [trimEquations] at h
  | n + 1, m, x :: l, e, h => by
      simp only [trimEquations] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨x, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨e0, h0, h1, h2⟩ := trim_sub n m l e h
          exact ⟨e0, List.mem_cons_of_mem _ h0, h1, h2⟩
      · cases h

theorem retS_trim (n m : Nat) :
    RetS (modify fun state => { state with equations := trimEquations n m state.equations } : SpillM Unit)
      (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, fun e he => by
    obtain ⟨e0, h0, h1, h2⟩ := trim_sub n m _ e he
    rw [h1, h2]; exact hs.eqs e0 h0, hs.code⟩

theorem retS_clear :
    RetS (modify fun state => { state with equations := [] } : SpillM Unit) (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, fun e he => (by cases he), hs.code⟩

theorem retS_killValue (v : Nat) : RetS (killValue v) (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, fun e he =>
    hs.eqs e (List.mem_filter.mp he).1, hs.code⟩

theorem retS_rememberValue {v t : Nat} (hv : v ≠ iF) (ht : t ≠ iF) :
    RetS (rememberValue v t) (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hv, ht⟩
    · exact hs.eqs e he, hs.code⟩

theorem retS_emitSpill {x : XInstruction} (hx : ∀ v ∈ xrefs x, v ≠ iF) :
    RetS (emitSpill x) (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, hs.eqs, by
    simp only [Array.toList_push]; exact refs_append hs.code (refs_one x hx)⟩

theorem retS_bumpReused :
    RetS (modify fun state => { state with reloadsReused := state.reloadsReused + 1 } : SpillM Unit)
      (fun _ => True) :=
  retS_modify _ fun s hs => ⟨hs.size, hs.bad, hs.eqs, hs.code⟩

theorem retS_get : RetS (get : SpillM SpillState) (fun s => ∀ e ∈ s.equations, e.value ≠ iF ∧ e.temporary ≠ iF) := by
  intro s a s' hs h
  simp only [StateT.run_get] at h
  cases h
  exact ⟨hs, hs.eqs⟩

theorem retS_spillTemporary (v : Nat) : RetS (spillTemporary v) (· ≠ iF) := by
  intro s a s' hs h
  simp only [spillTemporary, StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] at h
    cases h
    have := hs.size
    refine ⟨⟨by simp; omega, ?_, hs.eqs, hs.code⟩, by omega⟩
    intro w x hw hx
    rw [Array.getElem?_push] at hw
    split at hw
    · cases hw; simp at hx
    · exact hs.bad w x hw hx
  · cases h

theorem retS_reloadValue (spilled : IndexSet) {v : Nat} (hv : v ≠ iF) :
    RetS (reloadValue spilled v) (· ≠ iF) := by
  unfold reloadValue
  split
  · exact retS_pure hv
  · refine RetS.bind retS_get fun state hst => ?_
    split
    · rename_i e he
      exact RetS.seq retS_bumpReused (retS_pure (hst e (List.mem_of_find?_eq_some he)).2)
    · exact RetS.bind (retS_spillTemporary v) fun t ht =>
        RetS.seq (retS_emitSpill (x := .reload v t) (by
          intro w hw; simp only [xrefs, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl; exact hv; exact ht))
          (RetS.seq (retS_rememberValue hv ht) (retS_pure ht))

theorem retS_saveValue (spilled : IndexSet) {v : Nat} (hv : v ≠ iF) :
    RetS (saveValue spilled v) (fun r => r.1 ≠ iF ∧ Refs r.2) := by
  unfold saveValue
  refine RetS.seq (retS_killValue v) ?_
  split
  · exact retS_pure ⟨hv, fun _ h => by cases h⟩
  · exact RetS.bind (retS_spillTemporary v) fun t ht =>
      RetS.seq (retS_rememberValue hv ht) (retS_pure ⟨ht, refs_one _ (by
        intro w hw; simp only [xrefs, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl; exact ht; exact hv)⟩)

theorem retS_mapM {α β : Type} {f : α → SpillM β} {P : α → Prop} {Q : β → Prop}
    (hf : ∀ a, P a → RetS (f a) Q) : ∀ (l : List α), (∀ a ∈ l, P a) →
      RetS (l.mapM f) (fun r => ∀ b ∈ r, Q b)
  | [], _ => by simpa using retS_pure (P := fun r : List β => ∀ b ∈ r, Q b) (a := []) (by simp)
  | a :: l, hl => by
      rw [List.mapM_cons]
      exact RetS.bind (hf a (hl a List.mem_cons_self)) fun b hb =>
        RetS.bind (retS_mapM hf l (fun x hx => hl x (List.mem_cons_of_mem _ hx))) fun r hr =>
          retS_pure (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hb
            · exact hr c hc)

theorem retS_forM_emit : ∀ (l : List XInstruction), Refs l → RetS (l.forM emitSpill) (fun _ => True)
  | [], _ => by simpa using retS_pure (P := fun _ : PUnit => True) trivial
  | x :: l, h => by
      unfold List.forM
      exact RetS.seq (retS_emitSpill (h x List.mem_cons_self))
        (retS_forM_emit l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem retS_forM_kill : ∀ (l : List Nat), RetS (l.forM killValue) (fun _ => True)
  | [] => by simpa using retS_pure (P := fun _ : PUnit => True) trivial
  | x :: l => by
      unfold List.forM
      exact RetS.seq (retS_killValue x) (retS_forM_kill l)

theorem retS_reloadBuiltin (spilled : IndexSet) : ∀ (a : builtin_arg Nat),
    NotF (params_of_builtin_arg a) →
    RetS (reloadBuiltin spilled a) (fun b => NotF (params_of_builtin_arg b))
  | .BA v, h => by
      simp only [reloadBuiltin]
      exact RetS.bind (retS_reloadValue spilled (h v (by simp [params_of_builtin_arg]))) fun t ht =>
        retS_pure (by simpa [params_of_builtin_arg, NotF] using ht)
  | .BA_splitlong x y, h => by
      simp only [reloadBuiltin]
      simp only [params_of_builtin_arg] at h
      exact RetS.bind (retS_reloadBuiltin spilled x (fun v hv => h v (List.mem_append_left _ hv)))
        fun a ha => RetS.bind (retS_reloadBuiltin spilled y
          (fun v hv => h v (List.mem_append_right _ hv))) fun b hb =>
          retS_pure (by simp only [params_of_builtin_arg]; exact notF_append ha hb)
  | .BA_addptr x y, h => by
      simp only [reloadBuiltin]
      simp only [params_of_builtin_arg] at h
      exact RetS.bind (retS_reloadBuiltin spilled x (fun v hv => h v (List.mem_append_left _ hv)))
        fun a ha => RetS.bind (retS_reloadBuiltin spilled y
          (fun v hv => h v (List.mem_append_right _ hv))) fun b hb =>
          retS_pure (by simp only [params_of_builtin_arg]; exact notF_append ha hb)
  | .BA_int _, h | .BA_long _, h | .BA_float _, h | .BA_single _, h | .BA_loadstack .., h
  | .BA_addrstack _, h | .BA_loadglobal .., h | .BA_addrglobal .., h => by
      simp only [reloadBuiltin]; exact retS_pure h

theorem retS_saveBuiltin (spilled : IndexSet) : ∀ (a : builtin_res Nat),
    NotF (params_of_builtin_res a) →
    RetS (saveBuiltin spilled a) (fun b => NotF (params_of_builtin_res b.1) ∧ Refs b.2)
  | .BR v, h => by
      simp only [saveBuiltin]
      exact RetS.bind (retS_saveValue spilled (h v (by simp [params_of_builtin_res]))) fun t ht =>
        retS_pure ⟨by simpa [params_of_builtin_res, NotF] using ht.1, ht.2⟩
  | .BR_none, _ => by
      simp only [saveBuiltin]; exact retS_pure ⟨notF_nil, fun _ h => by cases h⟩
  | .BR_splitlong x y, h => by
      simp only [saveBuiltin]
      simp only [params_of_builtin_res] at h
      exact RetS.bind (retS_saveBuiltin spilled x (fun v hv => h v (List.mem_append_left _ hv)))
        fun a ha => RetS.bind (retS_saveBuiltin spilled y
          (fun v hv => h v (List.mem_append_right _ hv))) fun b hb =>
          retS_pure ⟨by simp only [params_of_builtin_res]; exact notF_append ha.1 hb.1,
            refs_append ha.2 hb.2⟩

theorem retS_reloads (spilled : IndexSet) {l : List Nat} (h : NotF l) :
    RetS (l.mapM (reloadValue spilled)) NotF :=
  retS_mapM (P := (· ≠ iF)) (fun _ ha => retS_reloadValue spilled ha) l h

theorem retS_reloadArgs (spilled : IndexSet) {l : List (builtin_arg Nat)}
    (h : NotF (params_of_builtin_args l)) :
    RetS (l.mapM (reloadBuiltin spilled)) (fun r => NotF (params_of_builtin_args r)) := by
  intro s r s' hs hr
  have := retS_mapM (P := fun a => NotF (params_of_builtin_arg a))
    (fun a ha => retS_reloadBuiltin spilled a ha) l
    (fun a ha v hv => h v (mem_params_args' ha hv)) s r s' hs hr
  refine ⟨this.1, fun v hv => ?_⟩
  obtain ⟨a, ha, hva⟩ := mem_params_args hv
  exact this.2 a ha v hva

theorem notF_two {a b : Nat} (ha : a ≠ iF) (hb : b ≠ iF) : NotF [a, b] :=
  notF_cons ha (notF_cons hb notF_nil)

theorem retS_spillInstruction (spilled : IndexSet) (maxAge : Nat) (x : XInstruction)
    (hx : NotF (xrefs x)) : RetS (spillInstruction spilled maxAge x) (fun _ => True) := by
  unfold spillInstruction
  refine RetS.seq (retS_trim _ _) ?_
  cases x with
  | move a d =>
      have ha : a ≠ iF := hx a (by simp [xrefs])
      have hd : d ≠ iF := hx d (by simp [xrefs])
      simp only
      split
      · exact RetS.seq retS_clear (RetS.seq (retS_emitSpill hx) retS_clear)
      split
      · exact RetS.bind (retS_reloadValue spilled ha) fun t ht =>
          RetS.seq (retS_emitSpill (notF_two ht hd)) (RetS.seq (retS_killValue d)
            (retS_rememberValue hd ht))
      · exact RetS.seq (retS_emitSpill hx) (retS_killValue d)
  | reload _ _ => exact retS_throw _ _
  | spill _ _ => exact retS_throw _ _
  | parmove ss ds t1 t2 =>
      exact RetS.seq (retS_emitSpill hx) (retS_forM_kill ds)
  | op o args r =>
      have hr : r ≠ iF := hx r List.mem_cons_self
      have hargs : NotF args := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      simp only
      split
      · rename_i first rest _
        have hf : first ≠ iF := hargs first List.mem_cons_self
        have hrest : NotF rest := fun v hv => hargs v (List.mem_cons_of_mem _ hv)
        split
        · exact RetS.bind (retS_reloads spilled hrest) fun rs hrs =>
            RetS.seq (retS_emitSpill (notF_cons hr (notF_cons hf hrs))) (retS_killValue r)
        · exact RetS.bind (retS_spillTemporary r) fun t ht =>
            RetS.bind (retS_reloads spilled hrest) fun rs hrs =>
            RetS.seq (retS_emitSpill (notF_two hf ht)) (RetS.seq
              (retS_emitSpill (notF_cons ht (notF_cons ht hrs)))
              (RetS.seq (retS_emitSpill (notF_two ht hr))
              (RetS.seq (retS_killValue r) (retS_rememberValue hr ht))))
        · exact RetS.seq (retS_killValue r) (RetS.seq (retS_rememberValue hf hr)
            (RetS.seq (retS_emitSpill (notF_two hf hr))
              (RetS.bind (retS_reloads spilled hrest) fun rs hrs =>
                RetS.seq (retS_emitSpill (notF_cons hr (notF_cons hr hrs))) (retS_killValue r))))
        · exact RetS.bind (retS_spillTemporary r) fun t ht =>
            RetS.seq (retS_rememberValue hf ht) (RetS.seq (retS_emitSpill (notF_two hf ht))
              (RetS.bind (retS_reloads spilled hrest) fun rs hrs =>
                RetS.seq (retS_emitSpill (notF_cons ht (notF_cons ht hrs)))
                (RetS.seq (retS_emitSpill (notF_two ht hr))
                (RetS.seq (retS_killValue r) (RetS.seq (retS_killValue t)
                  (retS_rememberValue hr ht))))))
      · exact RetS.bind (retS_reloads spilled hargs) fun rs hrs =>
          RetS.bind (retS_saveValue spilled hr) fun p hp =>
            RetS.seq (retS_emitSpill (notF_cons hp.1 hrs)) (retS_forM_emit _ hp.2)
  | load ch ad args d =>
      have hd : d ≠ iF := hx d List.mem_cons_self
      have hargs : NotF args := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact RetS.bind (retS_reloads spilled hargs) fun rs hrs =>
        RetS.bind (retS_saveValue spilled hd) fun p hp =>
          RetS.seq (retS_emitSpill (notF_cons hp.1 hrs)) (retS_forM_emit _ hp.2)
  | store ch ad args src =>
      have hs : src ≠ iF := hx src List.mem_cons_self
      have hargs : NotF args := fun v hv => hx v (List.mem_cons_of_mem _ hv)
      exact RetS.bind (retS_reloads spilled hargs) fun rs hrs =>
        RetS.bind (retS_reloadValue spilled hs) fun t ht =>
          retS_emitSpill (notF_cons ht hrs)
  | call sg t args res =>
      simp only [xrefs] at hx
      have hargs : NotF args := fun v hv => hx v (List.mem_append_left _ (List.mem_append_right _ hv))
      have hres : NotF res := fun v hv => hx v (List.mem_append_right _ hv)
      refine RetS.seq retS_clear ?_
      cases t with
      | inl v =>
          have hv : v ≠ iF := hx v (by simp)
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]
          exact RetS.bind (retS_reloadValue spilled hv) fun r hr =>
            RetS.seq (retS_emitSpill (x := .call sg (.inl r) args res)
              (notF_append (notF_append (notF_cons hr notF_nil) hargs) hres)) retS_clear
      | inr sym =>
          simp only [pure_bind]
          exact RetS.seq (retS_emitSpill (x := .call sg (.inr sym) args res)
            (notF_append (notF_append notF_nil hargs) hres)) retS_clear
  | tailcall sg t args =>
      simp only [xrefs] at hx
      have hargs : NotF args := fun v hv => hx v (List.mem_append_right _ hv)
      refine RetS.seq retS_clear ?_
      cases t with
      | inl v =>
          have hv : v ≠ iF := hx v (by simp)
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]
          exact RetS.bind (retS_reloadValue spilled hv) fun r hr =>
            RetS.seq (retS_emitSpill (x := .tailcall sg (.inl r) args)
              (notF_append (notF_cons hr notF_nil) hargs)) retS_clear
      | inr sym =>
          simp only [pure_bind]
          exact RetS.seq (retS_emitSpill (x := .tailcall sg (.inr sym) args)
            (notF_append notF_nil hargs)) retS_clear
  | builtin ef args res =>
      have ha : NotF (params_of_builtin_args args) := fun v hv => hx v (List.mem_append_left _ hv)
      have hr : NotF (params_of_builtin_res res) := fun v hv => hx v (List.mem_append_right _ hv)
      have gen : RetS (do
          let arguments ← args.mapM (reloadBuiltin spilled)
          let (result, after) ← saveBuiltin spilled res
          emitSpill (.builtin ef arguments result)
          after.forM emitSpill
          if clearsAroundBuiltin ef then
            modify fun state => { state with equations := [] }) (fun _ => True) := by
        refine RetS.bind (retS_reloadArgs spilled ha) fun as has => ?_
        refine RetS.bind (retS_saveBuiltin spilled res hr) fun p hp => ?_
        refine RetS.seq (retS_emitSpill (notF_append has hp.1)) (RetS.seq (retS_forM_emit _ hp.2) ?_)
        split
        · exact retS_clear
        · exact retS_pure trivial
      have ann : ∀ ef', RetS (do
          let (result, after) ← saveBuiltin spilled res
          emitSpill (.builtin ef' args result)
          after.forM emitSpill) (fun _ => True) := fun ef' => by
        refine RetS.bind (retS_saveBuiltin spilled res hr) fun p hp => ?_
        exact RetS.seq (retS_emitSpill (notF_append ha hp.1)) (retS_forM_emit _ hp.2)
      cases ef
      all_goals first
        | exact ann _
        | exact gen
        | exact RetS.seq retS_clear gen
        | exact RetS.seq (retS_forM_kill _) (ann _)
  | branch _ => exact retS_emitSpill hx
  | cond c args _ _ =>
      exact RetS.bind (retS_reloads spilled hx) fun rs hrs => retS_emitSpill hrs
  | jumptable a _ =>
      exact RetS.bind (retS_reloadValue spilled (hx a List.mem_cons_self)) fun t ht =>
        retS_emitSpill (notF_cons ht notF_nil)
  | ret _ => exact RetS.seq (retS_emitSpill hx) retS_clear

theorem retS_spillStep (spilled : IndexSet) (maxAge : Nat) (b : Bool) (x : XInstruction)
    (hx : NotF (xrefs x)) : RetS (spillStep spilled maxAge b x) (fun _ => True) :=
  fun _ _ _ hs hr => ⟨SpillStep.spillStep_inv SI (fun _ h => ⟨h.size, h.bad, by simp, h.code⟩)
    (fun t t' ht hr' => (retS_spillInstruction spilled maxAge x hx t () t' ht hr').1) hs hr, trivial⟩

theorem retS_forM_spill (spilled : IndexSet) (maxAge : Nat) (b : Bool) :
    ∀ l : List XInstruction, Refs l → RetS (l.forM (spillStep spilled maxAge b)) (fun _ => True)
  | [], _ => by unfold List.forM; exact retS_pure trivial
  | x :: l, h => by
      unfold List.forM
      exact RetS.seq (retS_spillStep spilled maxAge b x (h x List.mem_cons_self))
        (retS_forM_spill spilled maxAge b l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

def EqsOk (eqs : List Equation) : Prop := ∀ e ∈ eqs, e.value ≠ iF ∧ e.temporary ≠ iF

theorem spillTraversal_good (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (ho : ∀ b ∈ original.blocks, Refs b.instructions)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r)
    (hp : ∀ p ∈ pending, EqsOk p.2) (hb : ∀ b ∈ blocks, Refs b.instructions)
    (hs : iF < state.variables.size ∧ BadOnly state.variables) :
    spillTraversal original spilled maxAge pending visited blocks state = .ok r →
      (∀ b ∈ r.1, Refs b.instructions) ∧ iF < r.2.1.variables.size ∧ BadOnly r.2.1.variables := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  case case1 => intro h; cases h; exact ⟨hb, hs⟩
  case case2 ih => exact ih r (fun p h => hp p (List.mem_cons_of_mem _ h)) hb hs
  case case3 => intro h; cases h
  case case4 index eqs _ _ block hblock st ih =>
    intro h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i q hq
    obtain ⟨_, st'⟩ := q
    have hsi : SI st := ⟨hs.1, hs.2, hp (index, eqs) List.mem_cons_self, by simp [st, Refs]⟩
    have hrefs := ho block (Array.mem_of_getElem? hblock)
    have h' := retS_forM_spill spilled maxAge _ block.instructions hrefs st () st' hsi hq
    refine ih st' r ?_ ?_ ⟨h'.1.size, h'.1.bad⟩ (by simpa using h)
    · intro p hpm
      simp only [List.mem_append, List.mem_filterMap] at hpm
      rcases hpm with ⟨succ, _, hsucc⟩ | hpm
      · split at hsucc
        · split at hsucc
          · cases hsucc; exact h'.1.eqs
          · cases hsucc
        · cases hsucc
      · exact hp p (List.mem_cons_of_mem _ hpm)
    · intro b hbm
      rw [Array.set!_eq_setIfInBounds] at hbm
      rcases Array.mem_or_eq_of_mem_setIfInBounds hbm with hbm | rfl
      · exact hb b hbm
      · exact h'.1.code

theorem insertSpills_good (original : XFunction) (spilled : IndexSet) (round : Nat) {r}
    (h : insertSpills original spilled round = .ok r) (hg : XGood original) : XGood r.1 := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i p hp
  obtain ⟨blocks, state, _⟩ := p
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have ho : ∀ b ∈ original.blocks, Refs b.instructions :=
    fun b hb => hg.refs b (Array.mem_toList_iff.mpr hb)
  have := spillTraversal_good original spilled _ ho _ {} original.blocks _ _
    (fun p hp => by
      simp only [List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      intro e he; cases he) ho ⟨hg.size, hg.bad⟩ hp
  exact ⟨this.2.1, this.2.2, fun b hb => this.1 b (Array.mem_toList_iff.mp hb)⟩

/-! ## The whole allocator -/

/-- The function and colouring `allocationRounds` emits: `original` or a spill
rewrite of it, coloured by `findColoring`. -/
theorem allocationRounds_emit (cfg : CompCert4Lean.Config.CompilerConfig) (ctx : AllocationContext)
    (original : XFunction) (dead : Nat) :
    ∀ round spilled {tf stats},
      allocationRounds cfg ctx original dead round spilled = .ok (tf, stats) →
      ∃ X col L r, (X = original ∨ ∃ sp rd re, insertSpills original sp rd = .ok (X, re)) ∧
        findColoring cfg ctx X L = .ok col ∧ emitLTL X col = .ok (tf, r)
  | round, spilled, tf, stats, h => by
      unfold allocationRounds at h
      by_cases hr : (round == 0) = true
      · simp only [hr, ↓reduceIte, pure_bind] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        rename_i L _
        split at h
        · cases h
        rename_i col hcol
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, col, L, _, .inl rfl, hcol, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_emit cfg ctx original dead _ _ h
            · cases h
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        cases hins : insertSpills original spilled round with
        | error e => rw [hins] at h; cases h
        | ok p =>
        rw [hins] at h
        obtain ⟨X, reused⟩ := p
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        rename_i L _
        split at h
        · cases h
        rename_i col hcol
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, col, L, _, .inr ⟨_, _, _, hins⟩, hcol, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_emit cfg ctx original dead _ _ h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

theorem good_of_ne {X : XFunction} (hb : BadOnly X.variables) {v : Nat} (hv : v ≠ iF) : Good X v := by
  intro h
  unfold variableInfo at h
  cases hx : X.variables[v]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact hv (hb v x hx h)

/-- **The allocator never emits `FP0`** (completeness plan §5.7): no location
of any instruction of a successful allocation is `R FP0`. -/
theorem allocate_noFP0 (cfg : CompCert4Lean.Config.CompilerConfig) (ctx : AllocationContext)
    (f : CompCert4Lean.Backend.RTL.function) {tf : CompCert4Lean.Backend.LTL.function}
    {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats)) :
    ∀ pc (L : List CompCert4Lean.Backend.LTL.instruction),
      CompCert4Lean.Lib.Maps.PTree.get pc tf.fn_code = some L →
      ∀ i ∈ L, ∀ l ∈ emittedLocations i, l ≠ .R FP0 := by
  have key : ∀ X0 types lv, buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 lv).1 (eliminateDeadCode X0 lv).2 0 ∅ =
        .ok (tf, stats) → ∀ pc (L : List CompCert4Lean.Backend.LTL.instruction),
      CompCert4Lean.Lib.Maps.PTree.get pc tf.fn_code = some L →
      ∀ i ∈ L, ∀ l ∈ emittedLocations i, l ≠ .R FP0 := fun X0 types lv hb hr => by
    have g0 := eliminateDeadCode_good X0 lv (buildXTL_good cfg f types hb)
    obtain ⟨X, col, L, r, hX, hcol, hem⟩ := allocationRounds_emit cfg ctx _ _ 0 ∅ hr
    have gX : XGood X := by
      rcases hX with rfl | ⟨sp, rd, re, hins⟩
      · exact g0
      · exact insertSpills_good _ sp rd hins g0
    refine emitLTL_locs X col (· ≠ .R FP0) (fun _ _ h => nomatch h) ?_ hem
    intro blk hblk x hx v hv l hl
    exact findColoring_good cfg ctx X L col hcol v l hl (good_of_ne gX.bad (gX.refs blk hblk x hx v hv))
  unfold allocate at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | exact key _ _ _ (by assumption) h

end CompCert4Lean.Allocator.Complete.NoFP0
