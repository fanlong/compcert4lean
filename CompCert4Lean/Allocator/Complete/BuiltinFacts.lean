import CompCert4Lean.Allocator.Complete.NoFP0
import CompCert4Lean.Allocator.Complete.ProvenanceProof
import CompCert4Lean.Allocator.Complete.TraceConflicts
import CompCert4Lean.Allocator.Complete.RangeTypes
import CompCert4Lean.Allocator.Complete.ClassRespect

/-!
# Builtins of the allocated function (completeness plan E1–E3)

`allocate_builtins`: every `Lbuiltin ef args res` that a successful `allocate` emits comes from
an RTL `Ibuiltin ef rargs rres s` of the source with the same argument and result shapes
(`ArgsMatch`/`ResMatch`: same constructors and constants, leaves related); for `EF_debug` the
arguments match a sublist of `rargs`, since dead-code elimination drops dead debug arguments
(`keepDebugArguments`). Every argument leaf is not `FP0`, is a `Local` slot if it is a slot, is a
register unless `ef` is `EF_annot`/`EF_debug`, and has a register type the RTL type fits
(`ArgLeaf`); results are non-`FP0` registers (`ResLeaf`). Positions pinned by
`builtinConstraints ef` hold the pinned registers (`PinnedLocs`, `PinnedRegs`).

The proof follows each builtin through `buildXTL` (`buildXTL_xb`), dead-code elimination
(`eliminateInstruction_xb`), spill rounds (`insertSpills_xb`) and emission
(`emitInstruction_builtinOK`). The colouring facts it needs are proved here without premises:
`findColoring_fixed` (fixed variables keep their location), `findColoring_goodB`/
`findColoring_local` (no colour outside `Local` for a variable not fixed to a slot) and
`neededSpills_register` (a round with nothing to spill puts every `requiresRegister` operand in a
register); `allocationRounds_final` shows machine registers' variables are never spilled.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinFacts

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.NoFP0
open CompCert4Lean.Allocator.Complete.ColoringInvariants CompCert4Lean.Allocator.Complete.ColoringProper
open CompCert4Lean.Common.AST CompCert4Lean.Backend.Locations CompCert4Lean.X86.Machregs

/-! ## Colours avoid any location class no register node is fixed to -/

section
variable (B : loc → Prop)

/-- `x` is not fixed to a location in `B`. -/
def GoodB (f : XFunction) (x : Nat) : Prop := ∀ l, (variableInfo f x).fixed = some l → ¬ B l

structure FInvB (f : XFunction) (s : ColoringState) : Prop where
  step : ∀ x, GoodB B f x → GoodB B f (step s.parents x)
  moves : ∀ (m a b : Nat), s.moves[m]? = some (a, b) → GoodB B f a ∧ GoodB B f b

variable {B}

theorem FInvB.frame {f : XFunction} {s s' : ColoringState} (h : FInvB B f s) (hf : Frame s s') :
    FInvB B f s' := by
  obtain ⟨_, hp, _, hm⟩ := hf
  exact ⟨by rw [hp]; exact h.step, by rw [hm]; exact h.moves⟩

theorem FInvB.root {f : XFunction} {s : ColoringState} (h : FInvB B f s) (x : Nat)
    (hx : GoodB B f x) : GoodB B f (rangeRoot s.parents x) :=
  rangeRoot_closed (GoodB B f) s.parents h.step x hx

theorem coalesceMove_finvB (ctx : AllocationContext) (f : XFunction) (move : Nat)
    (s : ColoringState) (h : FInvB B f s) : FInvB B f (coalesceMove ctx f move s) := by
  rcases coalesceMove_merge ctx f move s with hf | ⟨a, b, left, right, hm, hlr, _, _, _, he⟩
  · exact h.frame hf
  · have hab := h.moves move a b hm
    have hleft : GoodB B f left := by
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

theorem initialMoves_finvB (ctx : AllocationContext) (f : XFunction) (graph : Interference)
    (hreg : ∀ x, registerNode f x = true → GoodB B f x) :
    FInvB B f (initialMoves ctx f graph) := by
  let P : ColoringState → Prop := fun X =>
    X.parents = (List.range f.variables.size).toArray ∧
      ∀ (m a b : Nat), X.moves[m]? = some (a, b) → GoodB B f a ∧ GoodB B f b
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
    · have hl : registerNode f left = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1.2
      have hr : registerNode f right = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.2
      rw [ite_eq_left hc]
      repeat' split
      all_goals first
        | exact ⟨_, rfl, hs⟩
        | (refine ⟨_, rfl, hs.1, fun m a b hm => ?_⟩
           simp only [Array.getElem?_push] at hm
           split at hm
           · cases hm; exact ⟨hreg _ hl, hreg _ hr⟩
           · exact hs.2 m a b hm)
    · rw [ite_eq_right hc]
      exact ⟨_, rfl, hs⟩
  exact ⟨fun x hx => by rw [hP.1, step_range]; exact hx, hP.2⟩

/-- Colours a `B`-good variable's representative never takes a `B` location. -/
def CInvB (f : XFunction) (colors : Array (Option loc)) : Prop :=
  ∀ i l, colors[i]? = some (some l) → GoodB B f i → ¬ B l

theorem assignColors_goodB (ctx : AllocationContext) (f : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx f s = .ok c) (hF : FInvB B f s)
    (hR : ∀ r, ¬ B (.R r)) (hS : ∀ o t, ¬ B (.S .Local o t)) :
    ∀ x l, c.locations[x]? = some l → GoodB B f x → ¬ B l := by
  have hset : ∀ colors x L, CInvB (B := B) f colors → ¬ B L →
      CInvB (B := B) f (colors.setIfInBounds x (some L)) := by
    intro colors x L hI hL i l hi hg
    rw [Array.getElem?_setIfInBounds] at hi
    split at hi
    · split at hi
      · cases hi; exact hL
      · cases hi
    · exact hI i l hi hg
  have hinit : CInvB (B := B) f (f.variables.map Variable.fixed) := by
    intro i l hi hg
    rw [Array.getElem?_map] at hi
    apply hg
    unfold variableInfo
    cases hv : f.variables[i]? with
    | none => rw [hv] at hi; cases hi
    | some var => rw [hv] at hi; simp at hi; simp [hi]
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : CInvB (B := B) f s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => CInvB (B := B) f st.1) _ ?_ s.stack ?_ _ s1 hinit h1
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
        | exact hset colors x _ hst (hR _)
        | (refine hset colors x _ hst ?_
           generalize hL : Option.getD _ _ = L
           have : ∃ o t, L = .S .Local o t := by
             rw [← hL]
             cases hfs : List.findSome? _ _ with
             | none =>
                 simp only [Option.getD_none]
                 obtain ⟨o, ho⟩ := lowestSlot_S _ _
                 exact ⟨o, _, ho⟩
             | some y =>
                 simp only [Option.getD_some]
                 obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hfs
                 split at ha
                 · split at ha
                   · cases ha; exact ⟨_, _, rfl⟩
                   · cases ha
                 · cases ha
           obtain ⟨o, t, rfl⟩ := this
           exact hS o t)
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun j l => GoodB B f j → ¬ B l) _ ?_ _ 0 #[] locs rfl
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
      | exact ⟨_, rfl, fun _ => hR _⟩

theorem findColoring_goodB (cfg : CompCert4Lean.Config.CompilerConfig) (ctx : AllocationContext)
    (f : XFunction) (L : Liveness) (c : Coloring) (h : findColoring cfg ctx f L = .ok c)
    (hreg : ∀ x, registerNode f x = true → GoodB B f x)
    (hR : ∀ r, ¬ B (.R r)) (hS : ∀ o t, ¬ B (.S .Local o t)) :
    ∀ x l, c.locations[x]? = some l → GoodB B f x → ¬ B l := by
  unfold findColoring at h
  dsimp only at h
  have h0 : FInvB B f (initialColoring ctx f (buildInterference cfg f L)) :=
    (initialMoves_finvB ctx f _ hreg).frame (refreshNodes_frame _ _ _ _)
  refine assignColors_goodB ctx f _ c h ?_ hR hS
  exact colorWorklists_preserves ctx f (FInvB B f)
    (fun index s h => h.frame (removeNode_frame ctx f index s))
    (fun move s h => coalesceMove_finvB ctx f move s h)
    (fun index s h => h.frame (freezeMoves_frame ctx f index s)) _ _ h0

end

/-! ## Fixed variables keep their location -/

theorem rangeRoot_self {p : Array Nat} {x : Nat} (h : step p x = x) : rangeRoot p x = x := by
  unfold rangeRoot
  generalize p.size = n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [rangeRoot.search]
      have : (p[x]?.getD x == x) = true := by simpa [step] using h
      simp [this]

theorem assignColors_fixed (ctx : AllocationContext) (f : XFunction) (s : ColoringState)
    (c : Coloring) (h : assignColors ctx f s = .ok c) (hfree : Free f s) :
    ∀ x l, (variableInfo f x).fixed = some l → c.locations[x]? = some l := by
  let Inv : Array (Option loc) → Prop := fun colors =>
    ∀ x l, (variableInfo f x).fixed = some l → colors[x]? = some (some l)
  have hinit : Inv (f.variables.map Variable.fixed) := by
    intro x l hx
    unfold variableInfo at hx
    rw [Array.getElem?_map]
    cases hv : f.variables[x]? with
    | none => rw [hv] at hx; cases hx
    | some var => rw [hv] at hx; simpa using hx
  have hset : ∀ colors y L, y ∈ s.stack → Inv colors → Inv (colors.setIfInBounds y (some L)) := by
    intro colors y L hy hI x l hx
    rw [Array.getElem?_setIfInBounds]
    have hne : y ≠ x := by
      rintro rfl
      have := hfree.stack y hy
      simp [precolored, hx] at this
    simp only [hne, if_false]
    exact hI x l hx
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := Colorability.except_bind_ok h
  have hinv : Inv s1.1 := by
    refine forIn_except_ok_inv_mem (fun st => Inv st.1) _ ?_ s.stack ?_ _ s1 hinit h1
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
      all_goals exact hset colors x _ hx hst
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := Colorability.except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := push_loop (Q := fun j l' => ∀ l, (variableInfo f j).fixed = some l → l' = l) _ ?_ _ 0
    #[] locs rfl (by simp) h3
  · intro x l hx
    have hlt : x < f.variables.size := precolored_lt (by simp [precolored, hx])
    simp only [Std.Legacy.Range.size, Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel,
      Nat.div_one] at hfin
    have hsize : locs.size = f.variables.size := by simpa using hfin.1
    obtain ⟨l', hl'⟩ : ∃ l', locs[x]? = some l' := ⟨locs[x], Array.getElem?_eq_getElem (by omega)⟩
    rw [hl', hfin.2 x l' hl' l hx]
  · intro i locs' step hstep
    have hroot : ∀ l, (variableInfo f i).fixed = some l → rangeRoot s.parents i = i := fun l hl =>
      rangeRoot_self (hfree.root i (by simp [precolored, hl]))
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
    all_goals refine ⟨_, rfl, fun l hl => ?_⟩
    all_goals
      have hc := hinv i l hl
      rw [hroot l hl] at *
      simp_all

theorem findColoring_fixed (cfg : CompCert4Lean.Config.CompilerConfig) (ctx : AllocationContext)
    (f : XFunction) (L : Liveness) (c : Coloring) (h : findColoring cfg ctx f L = .ok c) :
    ∀ x l, (variableInfo f x).fixed = some l → c.locations[x]? = some l := by
  unfold findColoring at h
  dsimp only at h
  exact assignColors_fixed ctx f _ c h (colorWorklists_free ctx f _
    (initialColoring_work ctx f _) (initialColoring_free ctx f _))

/-! ## A spill-free round puts every register operand in a register -/

theorem forIn_except_all {α σ ε : Type} (R : σ → σ → Prop)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hrefl : ∀ a, R a a)
    (G : α → σ → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ x s s', g x s = .ok s' → ∃ t, s' = .yield t ∧ R s t ∧ G x t)
    (hG : ∀ x s t, G x s → R s t → G x t) :
    ∀ (l : List α) (s s' : σ), forIn l s g = .ok s' → R s s' ∧ ∀ x ∈ l, G x s'
  | [], s, s', h => by simp at h; cases h; exact ⟨hrefl _, by simp⟩
  | x :: rest, s, s', h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e => rw [hg] at h; cases h
      | ok st =>
          obtain ⟨t, rfl, hst, hgt⟩ := hstep x s st hg
          rw [hg] at h
          obtain ⟨h1, h2⟩ := forIn_except_all R htrans hrefl G g hstep hG rest t s' h
          refine ⟨htrans _ _ _ hst h1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hG _ _ _ hgt h1
          · exact h2 y hy

/-- A requested register operand: it has a location, and a stack location puts it in `result`. -/
def Requested (c : Coloring) (result : IndexSet) (v : Nat) : Prop :=
  ∃ l, c.locations[v]? = some l ∧ ∀ sl o t, l = .S sl o t → v ∈ result

def SubSet (a b : IndexSet) : Prop := ∀ v, v ∈ a → v ∈ b

theorem requested_mono {c : Coloring} {a b : IndexSet} {v : Nat} (h : Requested c a v)
    (hab : SubSet a b) : Requested c b v := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, fun sl o t he => hab _ (hs sl o t he)⟩

theorem subSet_insert (a : IndexSet) (v : Nat) : SubSet a (a.insert v) :=
  fun _ h => Std.TreeSet.mem_insert.mpr (.inr h)

theorem neededSpills_requested (f : XFunction) (c : Coloring) (needed : IndexSet)
    (h : neededSpills f c = .ok needed) :
    ∀ blk ∈ f.blocks.toList, ∀ x ∈ blk.instructions, ∀ v ∈ requiresRegister x,
      Requested c needed v := by
  unfold neededSpills at h
  obtain ⟨s, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure] at h2
  cases h2
  rw [← Array.forIn_toList] at h1
  have htr : ∀ a b c : IndexSet, SubSet a b → SubSet b c → SubSet a c :=
    fun _ _ _ h1 h2 v hv => h2 v (h1 v hv)
  have hrf : ∀ a : IndexSet, SubSet a a := fun _ _ h => h
  refine (forIn_except_all SubSet htr hrf
    (fun blk r => ∀ x ∈ blk.instructions, ∀ v ∈ requiresRegister x, Requested c r v) _ ?_
    (fun _ _ _ hg hst x hx v hv => requested_mono (hg x hx v hv) hst) _ _ _ h1).2
  intro blk r r' hstep
  obtain ⟨r1, h3, h4⟩ := Colorability.except_bind_ok hstep
  simp only [pure, Except.pure, Except.ok.injEq] at h4
  subst h4
  refine ⟨_, rfl, ?_⟩
  refine forIn_except_all SubSet htr hrf
    (fun x r => ∀ v ∈ requiresRegister x, Requested c r v) _ ?_
    (fun _ _ _ hg hst v hv => requested_mono (hg v hv) hst) _ _ _ h3
  intro x r r' hstep
  obtain ⟨r2, h5, h6⟩ := Colorability.except_bind_ok hstep
  have hr2 := forIn_except_all SubSet htr hrf (fun v r => Requested c r v) _ ?_
    (fun _ _ _ hg hst => requested_mono hg hst) _ _ _ h5
  · have hfin : ∃ t, r' = .yield t ∧ SubSet r2 t := by
      revert h6
      cases x
      case move source destination =>
        intro h6
        obtain ⟨l1, _, h8⟩ := Colorability.except_bind_ok h6
        obtain ⟨l2, _, h10⟩ := Colorability.except_bind_ok h8
        revert h10
        split
        · split
          · intro h10
            simp only [pure, Except.pure, Except.ok.injEq] at h10
            subst h10
            exact ⟨_, rfl, htr _ _ _ (subSet_insert _ _) (subSet_insert _ _)⟩
          · intro h10
            simp only [pure, Except.pure, Except.ok.injEq] at h10
            subst h10; exact ⟨_, rfl, hrf _⟩
        · intro h10
          simp only [pure, Except.pure, Except.ok.injEq] at h10
          subst h10; exact ⟨_, rfl, hrf _⟩
      all_goals
        intro h6
        first
        | (obtain ⟨_, _, h8⟩ := Colorability.except_bind_ok h6
           first
           | (obtain ⟨_, _, h9⟩ := Colorability.except_bind_ok h8
              simp only [pure, Except.pure, Except.ok.injEq] at h9
              subst h9; exact ⟨_, rfl, hrf _⟩)
           | (simp only [pure, Except.pure, Except.ok.injEq] at h8
              subst h8; exact ⟨_, rfl, hrf _⟩))
        | (simp only [pure, Except.pure, Except.ok.injEq] at h6
           subst h6; exact ⟨_, rfl, hrf _⟩)
    obtain ⟨t, rfl, ht⟩ := hfin
    exact ⟨t, rfl, htr _ _ _ hr2.1 ht, fun v hv => requested_mono (hr2.2 v hv) ht⟩
  · intro v r r' hstep
    obtain ⟨l, h7, h8⟩ := Colorability.except_bind_ok hstep
    have hloc := Provenance.allocatedLocation_ok h7
    revert h8
    split
    · intro h8
      simp only [pure, Except.pure, Except.ok.injEq] at h8
      subst h8
      refine ⟨_, rfl, subSet_insert _ _, _, hloc, fun _ _ _ _ => Std.TreeSet.mem_insert.mpr (.inl ?_)⟩
      simp
    · rename_i hnot
      intro h8
      simp only [pure, Except.pure, Except.ok.injEq] at h8
      subst h8
      refine ⟨_, rfl, hrf _, _, hloc, fun sl o t he => ?_⟩
      subst he
      exact absurd rfl (hnot sl o t)

/-- In a round with nothing to spill, every operand `requiresRegister` names is in a register. -/
theorem neededSpills_register (f : XFunction) (c : Coloring) (needed : IndexSet)
    (h : neededSpills f c = .ok needed) (hempty : needed.isEmpty = true) :
    ∀ blk ∈ f.blocks.toList, ∀ x ∈ blk.instructions, ∀ v ∈ requiresRegister x,
      ∃ m, c.locations[v]? = some (.R m) := by
  intro blk hb x hx v hv
  obtain ⟨l, hl, hs⟩ := neededSpills_requested f c needed h blk hb x hx v hv
  cases l with
  | R m => exact ⟨m, hl⟩
  | S sl o t =>
      have := hs sl o t rfl
      simp [Std.TreeSet.isEmpty_iff_forall_not_mem] at hempty
      exact absurd this (hempty v)

/-! ## Builtin argument shapes -/

/-- Pointwise relation between two lists. -/
inductive Forall2 {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 P [] []
  | cons {x y xs ys} : P x y → Forall2 P xs ys → Forall2 P (x :: xs) (y :: ys)

section
variable {α β γ : Type}

theorem Forall2.append {P : α → β → Prop} {a b c d} (h1 : Forall2 P a b) (h2 : Forall2 P c d) :
    Forall2 P (a ++ c) (b ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem Forall2.imp {P Q : α → β → Prop} {a b} (h : Forall2 P a b) (hpq : ∀ x y, P x y → Q x y) :
    Forall2 Q a b := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (hpq _ _ h) ih

theorem Forall2.get {P : α → β → Prop} {a b} (h : Forall2 P a b) :
    ∀ (i : Nat) y, b[i]? = some y → ∃ x, a[i]? = some x ∧ P x y := by
  induction h with
  | nil => intro i y hy; simp at hy
  | cons h _ ih =>
      intro i y hy
      cases i with
      | zero => simp at hy ⊢; subst hy; exact h
      | succ i => simpa using ih i y (by simpa using hy)

theorem Forall2.get_left {P : α → β → Prop} {a b} (h : Forall2 P a b) :
    ∀ (i : Nat) x, a[i]? = some x → ∃ y, b[i]? = some y ∧ P x y := by
  induction h with
  | nil => intro i y hy; simp at hy
  | cons h _ ih =>
      intro i y hy
      cases i with
      | zero => simp at hy ⊢; subst hy; exact h
      | succ i => simpa using ih i y (by simpa using hy)

theorem Forall2.mem {P : α → β → Prop} {a b} (h : Forall2 P a b) :
    ∀ y ∈ b, ∃ x ∈ a, P x y := by
  induction h with
  | nil => intro y hy; simp at hy
  | cons h _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨x, hx, hp⟩ := ih y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

end

/-- `a` and `b` have the same shape: the same constructors and constants, with leaves related
by `P`. -/
inductive ArgMatch {α β : Type} (P : α → β → Prop) : builtin_arg α → builtin_arg β → Prop
  | BA {x : α} {y : β} : P x y → ArgMatch P (.BA x) (.BA y)
  | BA_int (n) : ArgMatch P (.BA_int n) (.BA_int n)
  | BA_long (n) : ArgMatch P (.BA_long n) (.BA_long n)
  | BA_float (n) : ArgMatch P (.BA_float n) (.BA_float n)
  | BA_single (n) : ArgMatch P (.BA_single n) (.BA_single n)
  | BA_loadstack (chunk ofs) : ArgMatch P (.BA_loadstack chunk ofs) (.BA_loadstack chunk ofs)
  | BA_addrstack (ofs) : ArgMatch P (.BA_addrstack ofs) (.BA_addrstack ofs)
  | BA_loadglobal (chunk id ofs) :
      ArgMatch P (.BA_loadglobal chunk id ofs) (.BA_loadglobal chunk id ofs)
  | BA_addrglobal (id ofs) : ArgMatch P (.BA_addrglobal id ofs) (.BA_addrglobal id ofs)
  | BA_splitlong {h l h' l'} : ArgMatch P h h' → ArgMatch P l l' →
      ArgMatch P (.BA_splitlong h l) (.BA_splitlong h' l')
  | BA_addptr {a b a' b'} : ArgMatch P a a' → ArgMatch P b b' →
      ArgMatch P (.BA_addptr a b) (.BA_addptr a' b')

/-- Result shapes, with leaves related by `P`. -/
inductive ResMatch {α β : Type} (P : α → β → Prop) : builtin_res α → builtin_res β → Prop
  | BR {x : α} {y : β} : P x y → ResMatch P (.BR x) (.BR y)
  | BR_none : ResMatch P .BR_none .BR_none
  | BR_splitlong {h l h' l'} : ResMatch P h h' → ResMatch P l l' →
      ResMatch P (.BR_splitlong h l) (.BR_splitlong h' l')

theorem ResMatch.br {α β : Type} {P : α → β → Prop} {a : builtin_res α} {b : builtin_res β}
    (h : ResMatch P a b) {x : α} {y : β} (ha : a = .BR x) (hb : b = .BR y) : P x y := by
  cases h <;> cases ha <;> cases hb; assumption

abbrev ArgsMatch {α β : Type} (P : α → β → Prop) : List (builtin_arg α) → List (builtin_arg β) → Prop :=
  Forall2 (ArgMatch P)

section
variable {α β γ : Type}

theorem ArgMatch.imp {P Q : α → β → Prop} {a : builtin_arg α} {b : builtin_arg β}
    (h : ArgMatch P a b) (hpq : ∀ x y, P x y → Q x y) : ArgMatch Q a b := by
  induction h with
  | BA h => exact .BA (hpq _ _ h)
  | BA_splitlong _ _ ih1 ih2 => exact .BA_splitlong ih1 ih2
  | BA_addptr _ _ ih1 ih2 => exact .BA_addptr ih1 ih2
  | _ => constructor

theorem ResMatch.imp {P Q : α → β → Prop} {a : builtin_res α} {b : builtin_res β}
    (h : ResMatch P a b) (hpq : ∀ x y, P x y → Q x y) : ResMatch Q a b := by
  induction h with
  | BR h => exact .BR (hpq _ _ h)
  | BR_none => exact .BR_none
  | BR_splitlong _ _ ih1 ih2 => exact .BR_splitlong ih1 ih2

theorem ArgMatch.trans {P : α → β → Prop} {Q : β → γ → Prop} {a : builtin_arg α}
    {b : builtin_arg β} {c : builtin_arg γ} (h1 : ArgMatch P a b) (h2 : ArgMatch Q b c) :
    ArgMatch (fun x z => ∃ y, P x y ∧ Q y z) a c := by
  induction h1 generalizing c with
  | BA h => cases h2; exact .BA ⟨_, h, ‹_›⟩
  | BA_splitlong _ _ ih1 ih2 => cases h2; exact .BA_splitlong (ih1 ‹_›) (ih2 ‹_›)
  | BA_addptr _ _ ih1 ih2 => cases h2; exact .BA_addptr (ih1 ‹_›) (ih2 ‹_›)
  | _ => cases h2; constructor

theorem ResMatch.trans {P : α → β → Prop} {Q : β → γ → Prop} {a : builtin_res α}
    {b : builtin_res β} {c : builtin_res γ} (h1 : ResMatch P a b) (h2 : ResMatch Q b c) :
    ResMatch (fun x z => ∃ y, P x y ∧ Q y z) a c := by
  induction h1 generalizing c with
  | BR h => cases h2; exact .BR ⟨_, h, ‹_›⟩
  | BR_none => cases h2; exact .BR_none
  | BR_splitlong _ _ ih1 ih2 => cases h2; exact .BR_splitlong (ih1 ‹_›) (ih2 ‹_›)

theorem ArgsMatch.trans {P : α → β → Prop} {Q : β → γ → Prop} {a : List (builtin_arg α)}
    {b : List (builtin_arg β)} {c : List (builtin_arg γ)} (h1 : ArgsMatch P a b)
    (h2 : ArgsMatch Q b c) : ArgsMatch (fun x z => ∃ y, P x y ∧ Q y z) a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact .nil
  | cons h _ ih => cases h2; exact .cons (h.trans ‹_›) (ih ‹_›)

theorem ArgsMatch.imp {P Q : α → β → Prop} {a : List (builtin_arg α)} {b : List (builtin_arg β)}
    (h : ArgsMatch P a b) (hpq : ∀ x y, P x y → Q x y) : ArgsMatch Q a b :=
  Forall2.imp h fun _ _ h => ArgMatch.imp h hpq

theorem ArgMatch.params {P : α → β → Prop} {a : builtin_arg α} {b : builtin_arg β}
    (h : ArgMatch P a b) : Forall2 P (params_of_builtin_arg a) (params_of_builtin_arg b) := by
  induction h with
  | BA h => exact .cons h .nil
  | BA_splitlong _ _ ih1 ih2 => exact ih1.append ih2
  | BA_addptr _ _ ih1 ih2 => exact ih1.append ih2
  | _ => exact .nil

theorem ArgsMatch.params {P : α → β → Prop} {a : List (builtin_arg α)} {b : List (builtin_arg β)}
    (h : ArgsMatch P a b) : Forall2 P (params_of_builtin_args a) (params_of_builtin_args b) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
      simp only [params_of_builtin_args, List.foldr_cons]
      exact h.params.append ih

theorem ResMatch.params {P : α → β → Prop} {a : builtin_res α} {b : builtin_res β}
    (h : ResMatch P a b) : Forall2 P (params_of_builtin_res a) (params_of_builtin_res b) := by
  induction h with
  | BR h => exact .cons h .nil
  | BR_none => exact .nil
  | BR_splitlong _ _ ih1 ih2 => exact ih1.append ih2

theorem ArgMatch.leaves {P : α → β → Prop} {Q : β → Prop} {a : builtin_arg α} {b : builtin_arg β}
    (h : ArgMatch P a b) (hq : ∀ y ∈ params_of_builtin_arg b, Q y) :
    ArgMatch (fun x y => P x y ∧ Q y) a b := by
  induction h with
  | BA h => exact .BA ⟨h, hq _ (by simp [params_of_builtin_arg])⟩
  | BA_splitlong _ _ ih1 ih2 =>
      exact .BA_splitlong (ih1 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
  | BA_addptr _ _ ih1 ih2 =>
      exact .BA_addptr (ih1 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
  | _ => constructor

theorem ArgsMatch.leaves {P : α → β → Prop} {Q : β → Prop} {a : List (builtin_arg α)}
    {b : List (builtin_arg β)} (h : ArgsMatch P a b) (hq : ∀ y ∈ params_of_builtin_args b, Q y) :
    ArgsMatch (fun x y => P x y ∧ Q y) a b := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hq
      exact .cons (h.leaves fun y hy => hq y (.inl hy)) (ih fun y hy => hq y (.inr hy))

theorem ResMatch.leaves {P : α → β → Prop} {Q : β → Prop} {a : builtin_res α} {b : builtin_res β}
    (h : ResMatch P a b) (hq : ∀ y ∈ params_of_builtin_res b, Q y) :
    ResMatch (fun x y => P x y ∧ Q y) a b := by
  induction h with
  | BR h => exact .BR ⟨h, hq _ (by simp [params_of_builtin_res])⟩
  | BR_none => exact .BR_none
  | BR_splitlong _ _ ih1 ih2 =>
      exact .BR_splitlong (ih1 fun y hy => hq y (by simp [params_of_builtin_res, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_res, hy]))

theorem ArgMatch.leaves_left {P : α → β → Prop} {Q : α → Prop} {a : builtin_arg α}
    {b : builtin_arg β} (h : ArgMatch P a b) (hq : ∀ x ∈ params_of_builtin_arg a, Q x) :
    ArgMatch (fun x y => Q x ∧ P x y) a b := by
  induction h with
  | BA h => exact .BA ⟨hq _ (by simp [params_of_builtin_arg]), h⟩
  | BA_splitlong _ _ ih1 ih2 =>
      exact .BA_splitlong (ih1 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
  | BA_addptr _ _ ih1 ih2 =>
      exact .BA_addptr (ih1 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_arg, hy]))
  | _ => constructor

theorem ArgsMatch.leaves_left {P : α → β → Prop} {Q : α → Prop} {a : List (builtin_arg α)}
    {b : List (builtin_arg β)} (h : ArgsMatch P a b) (hq : ∀ x ∈ params_of_builtin_args a, Q x) :
    ArgsMatch (fun x y => Q x ∧ P x y) a b := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
      simp only [params_of_builtin_args, List.foldr_cons, List.mem_append] at hq
      exact .cons (h.leaves_left fun y hy => hq y (.inl hy)) (ih fun y hy => hq y (.inr hy))

theorem ResMatch.leaves_left {P : α → β → Prop} {Q : α → Prop} {a : builtin_res α}
    {b : builtin_res β} (h : ResMatch P a b) (hq : ∀ x ∈ params_of_builtin_res a, Q x) :
    ResMatch (fun x y => Q x ∧ P x y) a b := by
  induction h with
  | BR h => exact .BR ⟨hq _ (by simp [params_of_builtin_res]), h⟩
  | BR_none => exact .BR_none
  | BR_splitlong _ _ ih1 ih2 =>
      exact .BR_splitlong (ih1 fun y hy => hq y (by simp [params_of_builtin_res, hy]))
        (ih2 fun y hy => hq y (by simp [params_of_builtin_res, hy]))


theorem argMatch_map (f : α → β) : ∀ a : builtin_arg α, ArgMatch (fun x y => y = f x) a (map_builtin_arg f a)
  | .BA _ => .BA rfl
  | .BA_splitlong h l => .BA_splitlong (argMatch_map f h) (argMatch_map f l)
  | .BA_addptr h l => .BA_addptr (argMatch_map f h) (argMatch_map f l)
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by constructor

theorem argsMatch_map (f : α → β) (a : List (builtin_arg α)) :
    ArgsMatch (fun x y => y = f x) a (a.map (map_builtin_arg f)) := by
  induction a with
  | nil => exact .nil
  | cons x a ih => exact .cons (argMatch_map f x) ih

theorem resMatch_map (f : α → β) : ∀ a : builtin_res α, ResMatch (fun x y => y = f x) a (map_builtin_res f a)
  | .BR _ => .BR rfl
  | .BR_none => .BR_none
  | .BR_splitlong h l => .BR_splitlong (resMatch_map f h) (resMatch_map f l)

end

/-- Pinned positions: wherever `cs` pins position `i` to `m`, `vs` has `m`'s variable there. -/
def ConsX (vs : List Nat) (cs : List (Option mreg)) : Prop :=
  ∀ (i : Nat) v m, vs[i]? = some v → cs[i]? = some (some m) → v = machineIndex m

end CompCert4Lean.Allocator.Complete.BuiltinFacts

namespace CompCert4Lean.Allocator.Complete.BuiltinFacts

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.NoFP0 CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs

/-! ## Pinning builtin operands -/

theorem consX_nil (vs : List Nat) : ConsX vs [] := by
  intro i v m _ h; simp at h

theorem consX_empty (cs : List (Option mreg)) : ConsX [] cs := by
  intro i v m h _; simp at h

theorem consX_append {p1 p2 : List Nat} {cs : List (Option mreg)} (h1 : ConsX p1 cs)
    (h2 : ConsX p2 (cs.drop p1.length)) : ConsX (p1 ++ p2) cs := by
  intro i v m hv hc
  by_cases hi : i < p1.length
  · rw [List.getElem?_append_left hi] at hv; exact h1 i v m hv hc
  · rw [List.getElem?_append_right (by omega)] at hv
    apply h2 (i - p1.length) v m hv
    rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]
    exact hc

/-- `v'` is `v` or a machine register's variable. -/
def Pin (cs : List (Option mreg)) (v v' : Nat) : Prop :=
  v' = v ∨ ∃ m, some m ∈ cs ∧ v' = machineIndex m

theorem Pin.drop {cs : List (Option mreg)} {k : Nat} {v v' : Nat} (h : Pin (cs.drop k) v v') :
    Pin cs v v' :=
  h.imp_right fun ⟨m, hm, e⟩ => ⟨m, List.mem_of_mem_drop hm, e⟩

theorem constrainBuiltinArg_pin : ∀ (a : builtin_arg Nat) (cs : List (Option mreg)),
    ArgMatch (Pin cs) a (constrainBuiltinArg a cs).1 ∧
    (constrainBuiltinArg a cs).2 = cs.drop (params_of_builtin_arg a).length ∧
    ConsX (params_of_builtin_arg (constrainBuiltinArg a cs).1) cs
  | .BA v, [] => ⟨.BA (.inl rfl), rfl, consX_nil _⟩
  | .BA v, c :: rest => by
      refine ⟨.BA ?_, by simp [constrainBuiltinArg, params_of_builtin_arg], ?_⟩
      · cases c with
        | none => exact .inl rfl
        | some m => exact .inr ⟨m, List.mem_cons_self, rfl⟩
      · intro i w m hw hc
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
            subst hc
            simp [constrainBuiltinArg, params_of_builtin_arg] at hw
            exact hw.symm
        | succ i => simp [constrainBuiltinArg, params_of_builtin_arg] at hw
  | .BA_splitlong h l, cs => by
      obtain ⟨a1, a2, a3⟩ := constrainBuiltinArg_pin h cs
      obtain ⟨b1, b2, b3⟩ := constrainBuiltinArg_pin l (constrainBuiltinArg h cs).2
      refine ⟨.BA_splitlong a1 (b1.imp fun _ _ h => (a2 ▸ h : Pin (cs.drop _) _ _).drop), ?_, ?_⟩
      · simp only [constrainBuiltinArg, params_of_builtin_arg]
        rw [b2, a2, List.drop_drop, List.length_append]
      · simp only [constrainBuiltinArg, params_of_builtin_arg]
        refine consX_append a3 ?_
        rw [(constrainBuiltinArg_spec h cs).1, ← a2]
        exact b3
  | .BA_addptr h l, cs => by
      obtain ⟨a1, a2, a3⟩ := constrainBuiltinArg_pin h cs
      obtain ⟨b1, b2, b3⟩ := constrainBuiltinArg_pin l (constrainBuiltinArg h cs).2
      refine ⟨.BA_addptr a1 (b1.imp fun _ _ h => (a2 ▸ h : Pin (cs.drop _) _ _).drop), ?_, ?_⟩
      · simp only [constrainBuiltinArg, params_of_builtin_arg]
        rw [b2, a2, List.drop_drop, List.length_append]
      · simp only [constrainBuiltinArg, params_of_builtin_arg]
        refine consX_append a3 ?_
        rw [(constrainBuiltinArg_spec h cs).1, ← a2]
        exact b3
  | .BA_int _, _ | .BA_long _, _ | .BA_float _, _ | .BA_single _, _ | .BA_loadstack _ _, _
  | .BA_addrstack _, _ | .BA_loadglobal _ _ _, _ | .BA_addrglobal _ _, _ =>
      ⟨by constructor, by simp [constrainBuiltinArg, params_of_builtin_arg],
        consX_empty _⟩

theorem constrainBuiltinArgs_pin : ∀ (as : List (builtin_arg Nat)) (cs : List (Option mreg)),
    ArgsMatch (Pin cs) as (constrainBuiltinArgs as cs).1 ∧
    ConsX (params_of_builtin_args (constrainBuiltinArgs as cs).1) cs
  | [], cs => ⟨.nil, consX_empty _⟩
  | a :: as, cs => by
      obtain ⟨a1, a2, a3⟩ := constrainBuiltinArg_pin a cs
      obtain ⟨b1, b3⟩ := constrainBuiltinArgs_pin as (constrainBuiltinArg a cs).2
      refine ⟨.cons a1 (b1.imp fun _ _ h => (a2 ▸ h : Pin (cs.drop _) _ _).drop), ?_⟩
      simp only [constrainBuiltinArgs, params_of_builtin_args_cons]
      refine consX_append a3 ?_
      rw [(constrainBuiltinArg_spec a cs).1, ← a2]
      exact b3

theorem constrainBuiltinResult_pin : ∀ (a : builtin_res Nat) (cs : List (Option mreg)),
    ResMatch (Pin cs) a (constrainBuiltinResult a cs).1 ∧
    (constrainBuiltinResult a cs).2 = cs.drop (params_of_builtin_res a).length ∧
    ConsX (params_of_builtin_res (constrainBuiltinResult a cs).1) cs
  | .BR v, [] => ⟨.BR (.inl rfl), rfl, consX_nil _⟩
  | .BR v, c :: rest => by
      refine ⟨.BR ?_, by simp [constrainBuiltinResult, params_of_builtin_res], ?_⟩
      · cases c with
        | none => exact .inl rfl
        | some m => exact .inr ⟨m, List.mem_cons_self, rfl⟩
      · intro i w m hw hc
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
            subst hc
            simp [constrainBuiltinResult, params_of_builtin_res] at hw
            exact hw.symm
        | succ i => simp [constrainBuiltinResult, params_of_builtin_res] at hw
  | .BR_splitlong h l, cs => by
      obtain ⟨a1, a2, a3⟩ := constrainBuiltinResult_pin h cs
      obtain ⟨b1, b2, b3⟩ := constrainBuiltinResult_pin l (constrainBuiltinResult h cs).2
      refine ⟨.BR_splitlong a1 (b1.imp fun _ _ h => (a2 ▸ h : Pin (cs.drop _) _ _).drop), ?_, ?_⟩
      · simp only [constrainBuiltinResult, params_of_builtin_res]
        rw [b2, a2, List.drop_drop, List.length_append]
      · simp only [constrainBuiltinResult, params_of_builtin_res]
        refine consX_append a3 ?_
        rw [(constrainBuiltinResult_spec h cs).1, ← a2]
        exact b3
  | .BR_none, _ => ⟨.BR_none, by simp [constrainBuiltinResult, params_of_builtin_res], consX_empty _⟩

/-! ## Builtins of XTL functions -/

def isDebug : external_function → Bool
  | .EF_debug .. => true
  | _ => false

/-- The register class a variable needs: its fixed register's, or its type's. This is the class
the spill rounds compare before reusing a reload temporary (`reloadValue`). -/
def spillClass (x : Variable) : Nat :=
  match x.fixed with
  | some (.R m) => machineClass m
  | _ => registerClass x.type

/-- `V'` extends `V`. -/
def VExt (V V' : Array Variable) : Prop := ∀ (i : Nat) x, V[i]? = some x → V'[i]? = some x

theorem VExt.refl (V : Array Variable) : VExt V V := fun _ _ h => h

theorem VExt.trans {V V' V'' : Array Variable} (h : VExt V V') (h' : VExt V' V'') : VExt V V'' :=
  fun i x hx => h' i x (h i x hx)

theorem VExt.push (V : Array Variable) (x : Variable) : VExt V (V.push x) := by
  intro i y hy
  rw [Array.getElem?_push]
  have : i < V.size := (Array.getElem?_eq_some_iff.mp hy).1
  simp [Nat.ne_of_lt this, hy]

/-- A leaf variable `v` standing for an RTL register of type `t`: a register that `cs` pins, or a
variable whose class (`spillClass`) is `t`'s. -/
def TyLeaf (V : Array Variable) (cs : List (Option mreg)) (t : typ) (v : Nat) : Prop :=
  (∃ m, some m ∈ cs ∧ v = machineIndex m) ∨ ∃ x, V[v]? = some x ∧ spillClass x = registerClass t

theorem TyLeaf.mono {V V' : Array Variable} {cs : List (Option mreg)} {t : typ} {v : Nat}
    (h : TyLeaf V cs t v) (hV : VExt V V') : TyLeaf V' cs t v :=
  h.imp_right fun ⟨x, hx, hc⟩ => ⟨x, hV _ _ hx, hc⟩

/-- The leaf relation of an XTL function with variables `V`, for RTL types `T`. -/
def TK (T : RTLtyping.regenv) (V : Array Variable) (cs : List (Option mreg)) (r : Registers.reg)
    (v : Nat) : Prop :=
  TyLeaf V cs (T r) v

theorem TK.mono {T : RTLtyping.regenv} {V V' : Array Variable} (hV : VExt V V') :
    ∀ cs r v, TK T V cs r v → TK T V' cs r v := fun _ _ _ h => TyLeaf.mono h hV

/-- What a builtin `ef a r` of an XTL function built from the RTL function `f` satisfies,
with its leaf variables satisfying `G`: it comes from an RTL builtin of `f` with the same
shapes (for `EF_debug`, a sublist of the RTL arguments), with argument leaves (and a plain
result) related to their RTL registers by `K`, and its leaves at pinned positions are the
pinned registers' variables. -/
def BuiltinOK (f : RTL.function) (G : Nat → Prop)
    (K : List (Option mreg) → Registers.reg → Nat → Prop) (ef : external_function)
    (a : List (builtin_arg Nat)) (r : builtin_res Nat) : Prop :=
  ∃ ra rr s pc, PTree.get pc f.fn_code = some (.Ibuiltin ef ra rr s) ∧
    (∃ ra', ra'.Sublist ra ∧ (isDebug ef = false → ra' = ra) ∧
      ArgsMatch (K (builtinConstraints ef).1) ra' a) ∧
    ResMatch (fun _ _ => True) rr r ∧
    (∀ x v, rr = .BR x → r = .BR v → K (builtinConstraints ef).2 x v) ∧
    ConsX (params_of_builtin_args a) (builtinConstraints ef).1 ∧
    ConsX (params_of_builtin_res r) (builtinConstraints ef).2 ∧
    ∀ v ∈ params_of_builtin_args a ++ params_of_builtin_res r, G v

def XB (f : RTL.function) (G : Nat → Prop) (K : List (Option mreg) → Registers.reg → Nat → Prop)
    (x : XInstruction) : Prop :=
  ∀ ef a r, x = .builtin ef a r → BuiltinOK f G K ef a r

theorem BuiltinOK.mono {f : RTL.function} {G G' : Nat → Prop}
    {K K' : List (Option mreg) → Registers.reg → Nat → Prop} {ef a r}
    (h : BuiltinOK f G K ef a r) (hg : ∀ v, G v → G' v) (hk : ∀ cs r v, K cs r v → K' cs r v) :
    BuiltinOK f G' K' ef a r := by
  obtain ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, hm⟩, h3, hK, h4, h5, h6⟩ := h
  exact ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, hm.imp fun _ _ => hk _ _ _⟩, h3,
    fun x v hx hv => hk _ _ _ (hK x v hx hv), h4, h5, fun v hv => hg v (h6 v hv)⟩

theorem XB.mono {f : RTL.function} {G G' : Nat → Prop}
    {K K' : List (Option mreg) → Registers.reg → Nat → Prop} {x : XInstruction}
    (h : XB f G K x) (hg : ∀ v, G v → G' v) (hk : ∀ cs r v, K cs r v → K' cs r v) : XB f G' K' x :=
  fun ef a r hx => (h ef a r hx).mono hg hk

theorem allMv_no_builtin {ms : List Tok} (h : AllMv ms) (ef : external_function) :
    Tok.builtin ef ∉ ms := fun hm => by have := h _ hm; cases this

theorem tshaped_no_builtin {i : RTL.instruction} {toks : List Tok} (hT : TShaped i toks)
    (hi : ∀ ef ra rr s, i ≠ .Ibuiltin ef ra rr s) (ef : external_function) :
    Tok.builtin ef ∉ toks := by
  intro hm
  cases i <;> simp only [TShaped] at hT
  case Ibuiltin => exact hi _ _ _ _ rfl
  all_goals
    first
    | (obtain ⟨ms, hms, rfl⟩ := hT
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
         reduceCtorEq] at hm
       exact allMv_no_builtin hms ef hm)
    | (obtain ⟨ms, ms', hms, hms', hT⟩ := hT
       first
       | (rcases hT with rfl | rfl <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq] at hm <;>
          exact hm.elim (allMv_no_builtin hms ef) (allMv_no_builtin hms' ef))
       | (subst hT
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
            reduceCtorEq] at hm
          exact hm.elim (allMv_no_builtin hms ef) (allMv_no_builtin hms' ef)))

theorem xb_of_moves {f : RTL.function} {G : Nat → Prop}
    {K : List (Option mreg) → Registers.reg → Nat → Prop} {r : List XInstruction}
    (h : AllMv (r.map xtok)) {x : XInstruction} (hx : x ∈ r) : XB f G K x := by
  intro ef a b he
  subst he
  have := h _ (List.mem_map_of_mem hx)
  cases this

theorem ret_makeBlock_builtin (cfg : Config.CompilerConfig) (f : RTL.function)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction)
    (pc : Foundation.Numbers.Rocq.Coq.positive) (hpc : PTree.get pc f.fn_code = some i) (G : Nat → Prop)
    (V : Array Variable)
    (hu : ∀ k : Nat, G (rangeRoot ranges.parents ((info.before[k]?).getD 0)))
    (hd : ∀ k : Nat, G (rangeRoot ranges.parents ((info.definitions[k]?).getD 0)))
    (hm : ∀ m, G (machineIndex m))
    (hku : ∀ r : Registers.reg, info.before.contains (regKey r) = true →
      ∃ x, V[rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)]? = some x ∧
        spillClass x = registerClass (types r))
    (hkd : ∀ r : Registers.reg, info.definitions.contains (regKey r) = true →
      ∃ x, V[rangeRoot ranges.parents ((info.definitions[regKey r]?).getD 0)]? = some x ∧
        spillClass x = registerClass (types r)) :
    Ret (makeBlock cfg f.fn_sig types ranges info i) (fun xs => ∀ x ∈ xs, XB f G (TK types V) x) := by
  cases i
  case Ibuiltin ef ra rr s =>
    unfold makeBlock
    simp only
    split
    · rename_i hchk
      refine Ret.bind (ret_moveList _ _) fun r1 h1 => Ret.bind (ret_moveList _ _) fun r2 h2 =>
        ret_pure ?_
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      obtain ⟨hcu, hcd⟩ := hchk
      have hA := ((argsMatch_map (fun register => rangeRoot ranges.parents
        (info.before[regKey register]?.getD 0)) ra).trans
        (constrainBuiltinArgs_pin (List.map (map_builtin_arg fun register =>
          rangeRoot ranges.parents (info.before[regKey register]?.getD 0)) ra)
          (builtinConstraints ef).1).1) |> fun h => ArgsMatch.leaves_left h
        (Q := fun r => info.before.contains (regKey r) = true) fun r hr => hcu r hr
      have hR := (resMatch_map (fun register => rangeRoot ranges.parents
        (info.definitions[regKey register]?.getD 0)) rr).trans
        (constrainBuiltinResult_pin (map_builtin_res (fun register =>
          rangeRoot ranges.parents (info.definitions[regKey register]?.getD 0)) rr)
          (builtinConstraints ef).2).1
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | rfl) | hx) | rfl
      · exact xb_of_moves h1 hx
      · intro ef' a r he
        cases he
        refine ⟨ra, rr, s, pc, hpc, ⟨ra, List.Sublist.refl _, fun _ => rfl,
          hA.imp ?_⟩, hR.imp fun _ _ _ => trivial, ?_,
          (constrainBuiltinArgs_pin _ _).2, (constrainBuiltinResult_pin _ _).2.2, ?_⟩
        · rintro r v ⟨hc, _, rfl, hp⟩
          rcases hp with rfl | hp
          · exact .inr (hku r hc)
          · exact .inl hp
        · intro x v hx hv
          subst hx
          have hc : info.definitions.contains (regKey x) = true := hcd x (by simp [RTL.instr_defs])
          obtain ⟨_, rfl, hp⟩ := hR.br rfl hv
          rcases hp with rfl | hp
          · exact .inr (hkd x hc)
          · exact .inl hp
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨_, _, _, y, rfl, hy⟩ := hA.params.mem v hv
          rcases hy with rfl | ⟨m, _, rfl⟩
          · exact hu _
          · exact hm m
        · obtain ⟨_, _, y, rfl, hy⟩ := hR.params.mem v hv
          rcases hy with rfl | ⟨m, _, rfl⟩
          · exact hd _
          · exact hm m
      · exact xb_of_moves h2 hx
      · intro _ _ _ h; cases h
    · exact ret_throw _ _
  all_goals
    exact (ret_makeBlock cfg f.fn_sig types ranges info _).mono fun xs hT x hx ef a r he =>
      absurd (List.mem_map_of_mem (f := xtok) (he ▸ hx)) (tshaped_no_builtin hT (by
        intro _ _ _ _ h; cases h) ef)

/-! ## The build keeps the range variables as a prefix -/

section
open XTLFixed

/-- The build state extends `V0` and has a fixed-location table. -/
def PreI (V0 : Array Variable) (s : BuildState) : Prop :=
  (∃ locs, s.fixedLocations = some locs) ∧ Extends V0 s.variables

theorem pre_fixed (V0 : Array Variable) (l : loc) : Pres (PreI V0) (fixed l) := by
  unfold Pres
  intro s hs a s' h
  obtain ⟨⟨locs, hfl⟩, hext⟩ := hs
  simp only [fixed, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hfl, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨r, hr, _⟩ := fixed_loop l locs.toList s
  rw [hr] at h
  dsimp only at h
  cases hr1 : r.1 with
  | some k =>
      rw [hr1] at h
      simp [StateT.pure, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨⟨locs, hfl⟩, hext⟩
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨⟨_, rfl⟩, hext.trans (Extends.push _ _)⟩

theorem pre_fresh (V0 : Array Variable) (t : typ) : Pres (PreI V0) (fresh t) := by
  unfold Pres
  intro s hs a s' h
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact ⟨hs.1, hs.2.trans (Extends.push _ _)⟩

theorem pre_fixedPairs (V0 : Array Variable) (L : List (rpair loc)) :
    Pres (PreI V0) (fixedPairs L) := by
  unfold fixedPairs
  refine pres_mapM _ (fun p => ?_) L
  split
  · exact pre_fixed _ _
  · exact pres_throw _ _

theorem pre_resultLocation (V0 : Array Variable) (sg : signature) :
    Pres (PreI V0) (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pre_parallel (V0 : Array Variable) (a b : List Nat) : Pres (PreI V0) (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres (PreI V0) (match a, b with
      | [], [] => pure []
      | [_], [_] => liftM (moveList a b)
      | _, _ => do
        let x ← fresh Tint
        let y ← fresh Tfloat
        pure [XInstruction.parmove a b x y] : BuildM (List XInstruction)) := by
    intro _
    split
    · exact pres_pure _ _
    · exact pres_monadLift _ _
    · exact pres_bind (pre_fresh _ _) fun _ => pres_bind (pre_fresh _ _) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

macro "pre_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply pre_fresh
  | with_reducible apply pre_fixed
  | with_reducible apply pre_fixedPairs
  | with_reducible apply pre_resultLocation
  | with_reducible apply pre_parallel
  | with_reducible apply pres_monadLift
  | with_reducible apply pres_lift
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_bind
  | with_reducible apply pres_ite
  | split))

theorem pre_makeBlock (V0 : Array Variable) cfg sg types ranges info ins :
    Pres (PreI V0) (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  pre_tac

end

theorem splitLiveRanges_rangeOK {f : RTL.function} {types : RTLtyping.regenv} {r}
    (h : splitLiveRanges f types = .ok r) : RangeOK r.1 := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       exact (splitRanges_spec _ _ _ _ _).ok)

theorem splitLiveRanges_types {f : RTL.function} {types : RTLtyping.regenv} {r}
    (h : splitLiveRanges f types = .ok r) : RangeTypes.TI types r.1 := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
       exact RangeTypes.splitRanges_types _ _ _ _)

/-- A range recorded for `r` in a typed map has `r`'s class. -/
theorem root_class {types : RTLtyping.regenv} {R : RangeState} (hT : RangeTypes.TI types R)
    {map : IndexMap} (hmap : RangeTypes.MapT types R.variables map) (r : Registers.reg)
    (hc : map.contains (regKey r) = true) :
    ∃ x, R.variables[rangeRoot R.parents ((map[regKey r]?).getD 0)]? = some x ∧
      spillClass x = registerClass (types r) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    (by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc : (map[regKey r]?).isSome)
  rw [hv]
  exact ⟨_, hT.root hmap r v hv, rfl⟩

theorem xb_of_mem_moves {f : RTL.function} {G : Nat → Prop}
    {K : List (Option mreg) → Registers.reg → Nat → Prop} {r : List XInstruction}
    (h : AllMv (r.map xtok)) (s : RTL.node) : ∀ x ∈ r ++ [.branch s], XB f G K x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact xb_of_moves h hx
  · simp at hx; subst hx; intro _ _ _ h; cases h

/-- Every builtin of `buildXTL`'s output comes from an RTL builtin, with pinned leaves at the
pinned positions and no stack-fixed leaf. -/
theorem buildXTL_xb (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} (h : buildXTL cfg f types = .ok X) :
    ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions,
      XB f (fun v => Provenance.NotStack (variableInfo X v)) (TK types X.variables) x := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := XTLFixed.ex_bind_eq_ok h
  have hok := splitLiveRanges_rangeOK hr
  have hty := splitLiveRanges_types hr
  have hins := splitLiveRanges_instructions hr
  obtain ⟨R, P, I⟩ := r
  simp only at hok hins hty
  subst hins
  dsimp only at h
  obtain ⟨a, hx, h⟩ := XTLFixed.ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hext : Extends R.variables st.variables := by
    have key : ∀ m : BuildM (Array XBlock), XTLFixed.Pres (PreI R.variables) m →
        m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } =
          .ok (blocks, st) → PreI R.variables st := fun m hm hx => by
      unfold XTLFixed.Pres at hm
      exact hm _ ⟨⟨_, rfl⟩, Extends.refl _⟩ _ _ hx
    refine (key _ ?_ hx).2
    refine XTLFixed.pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine XTLFixed.pres_forIn' _ _ _ fun _ _ _ => ?_
      exact XTLFixed.pres_bind (pre_makeBlock ..) fun _ => XTLFixed.pres_pure _ _
    · pre_tac
  let Q : Array XBlock → Prop := fun arr =>
    ∀ b ∈ arr.toList, ∀ x ∈ b.instructions, XB f (GoodIn R.variables) (TK types R.variables) x
  have hQ : Q blocks := by
    refine Ret.bind (P := Q) ?_ ?_ _ _ _ hx
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine (forIn'_ret (fun _ (arr : Array XBlock) => Q arr) _ [] _ _ ?_
        (by intro b hb; simp at hb)).mono fun _ h => h
      intro idx hidx arr pre hpre
      have hlt : idx < (PTree.elements f.fn_code).toArray.size := by
        simp [List.mem_range'_1] at hidx; exact hidx
      refine Ret.bind (ret_makeBlock_builtin cfg f types R _ _
        ((PTree.elements f.fn_code).toArray[idx]'hlt).1
        (PTree.elements_complete_proof _ _ _ (by simp; exact List.getElem_mem _))
        (GoodIn R.variables) R.variables (fun k => hok.root_good (hok.entryOf idx).1 k)
        (fun k => hok.root_good (hok.entryOf idx).2.2.2 k) hok.machine_good
        (root_class hty (RangeTypes.entryOf_T hty idx).1)
        (root_class hty (RangeTypes.entryOf_T hty idx).2.2.2)) fun code hc =>
          ret_pure ⟨_, rfl, ?_⟩
      intro b hb
      rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
      · exact hpre b (Array.mem_toList_iff.mpr hb)
      · exact hc
    · intro arr harr
      split
      · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun code hc =>
          ret_pure fun b hb => ?_
        rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
        · obtain ⟨b0, hb0, _, hi⟩ := mem_modify_same (g := fun first =>
            { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
          rw [hi]; exact harr b0 (Array.mem_toList_iff.mpr hb0)
        · exact xb_of_mem_moves hc _
      · exact ret_throw _ _
  intro blk hb x hx'
  refine (hQ blk hb x hx').mono (fun v hv => ?_) (TK.mono fun i y hy => ?_)
  · have := hv.mono hext
    exact this.2
  · have hi : i < R.variables.size := (Array.getElem?_eq_some_iff.mp hy).1
    rw [hext.2 i hi]; exact hy

/-! ## Dead-code elimination -/

theorem keepDebug_sublist (keep : builtin_arg Nat → Bool) : ∀ (dropped l : List (builtin_arg Nat)),
    (keepDebugArguments.go keep dropped l).Sublist l
  | _, [] => by simp [keepDebugArguments.go]
  | dropped, b :: l => by
      simp only [keepDebugArguments.go]
      split
      · exact (keepDebug_sublist keep [] l).cons₂ b
      · exact (keepDebug_sublist keep _ l).cons b

theorem argsMatch_sublist {α β : Type} {P : α → β → Prop} {ra : List (builtin_arg α)}
    {a a' : List (builtin_arg β)} (h : ArgsMatch P ra a) (hs : a'.Sublist a) :
    ∃ ra', ra'.Sublist ra ∧ ArgsMatch P ra' a' := by
  induction hs generalizing ra with
  | slnil => cases h; exact ⟨[], .slnil, .nil⟩
  | cons x _ ih =>
      cases h with
      | cons _ h =>
          obtain ⟨ra', hs', hm⟩ := ih h
          exact ⟨ra', hs'.cons _, hm⟩
  | cons_cons x _ ih =>
      cases h with
      | cons hx h =>
          obtain ⟨ra', hs', hm⟩ := ih h
          exact ⟨_ :: ra', hs'.cons₂ _, .cons hx hm⟩

theorem params_sublist {α : Type} {a a' : List (builtin_arg α)} (hs : a'.Sublist a) {v : α}
    (hv : v ∈ params_of_builtin_args a') : v ∈ params_of_builtin_args a := by
  obtain ⟨b, hb, hv⟩ := mem_params_args hv
  exact mem_params_args' (hs.subset hb) hv

theorem eliminateInstruction_xb (F : XFunction) (f : RTL.function) (G : Nat → Prop)
    (K : List (Option mreg) → Registers.reg → Nat → Prop)
    (x : XInstruction) (after : IndexSet) (hx : XB f G K x) :
    ∀ y ∈ eliminateInstruction F x after, XB f G K y := by
  have hnb : ∀ y : XInstruction, (∀ ef a r, y ≠ .builtin ef a r) → XB f G K y :=
    fun y hy ef a r he => absurd he (hy ef a r)
  cases x
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      intro y hy
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      intro ef' a r he
      cases he
      obtain ⟨ra, rr, s, pc, h1, ⟨ra', hs, _, hm⟩, h3, hK, _, _, h6⟩ := hx _ _ _ rfl
      have hsub : (keepDebugArguments (fun argument => (params_of_builtin_arg argument).all
          (setRemove (params_of_builtin_res res) after).contains) args).Sublist args :=
        keepDebug_sublist _ [] args
      obtain ⟨ra'', hs'', hm''⟩ := argsMatch_sublist hm hsub
      refine ⟨ra, rr, s, pc, h1, ⟨ra'', hs''.trans hs, fun h => by simp [isDebug] at h, hm''⟩, h3,
        hK, consX_nil _, consX_nil _, fun v hv => h6 v ?_⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ (params_sublist hsub hv)
      · exact List.mem_append_right _ hv
    all_goals
      intro y hy
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy
      exact hx
  case move s d =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · cases hy
  case op _ _ d | load _ _ _ d =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · cases hy
  case parmove ss ds t1 t2 =>
    intro y hy
    simp only [eliminateInstruction] at hy
    split at hy
    · cases hy
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
    · simp at hy; subst hy; exact hnb _ (by intro _ _ _ h; cases h)
  all_goals
    intro y hy
    simp only [eliminateInstruction, List.mem_singleton] at hy
    subst hy
    exact hx


end CompCert4Lean.Allocator.Complete.BuiltinFacts

namespace CompCert4Lean.Allocator.Complete.BuiltinFacts

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.NoFP0 CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Machregs

/-! ## Spill rounds -/

/-- A leaf of the spill round's output: `v`'s, or a fresh variable. -/
def Gt (G0 : Nat → Prop) (N v : Nat) : Prop := G0 v ∨ N ≤ v

/-- The spill-round state invariant, for the original variables `V0` and spilled set `sp`. -/
structure SJ (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop) (V0 : Array Variable)
    (sp : IndexSet) (s : SpillState) : Prop where
  ext0 : VExt V0 s.variables
  size : V0.size ≤ s.variables.size
  temps : ∀ (i : Nat) x, V0.size ≤ i → s.variables[i]? = some x → x.fixed = none
  nofix : ∀ (v : Nat) x m, sp.contains v = true → s.variables[v]? = some x → x.fixed ≠ some (.R m)
  eqs : ∀ e ∈ s.equations, Gt G0 V0.size e.temporary ∧ e.temporary < s.variables.size
  code : ∀ x ∈ s.code.toList, XB f (Gt G0 V0.size) (TK T s.variables) x

section
variable {f : RTL.function} {T : RTLtyping.regenv} {G0 : Nat → Prop} {V0 : Array Variable}
  {sp : IndexSet}

/-- A spill step from invariant states satisfying `Pre`: it keeps the invariant, extends the
variables and ends in a state where `P` holds of its result. -/
def RS (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop) (V0 : Array Variable)
    (sp : IndexSet) {α : Type} (Pre : SpillState → Prop) (m : SpillM α)
    (P : α → SpillState → Prop) : Prop :=
  ∀ s a s', SJ f T G0 V0 sp s → Pre s → m.run s = .ok (a, s') →
    SJ f T G0 V0 sp s' ∧ VExt s.variables s'.variables ∧ P a s'

/-- `RS` without a precondition and with a state-free postcondition. -/
abbrev RJ (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop) (V0 : Array Variable)
    (sp : IndexSet) {α : Type} (m : SpillM α) (P : α → Prop) : Prop :=
  RS f T G0 V0 sp (fun _ => True) m (fun a _ => P a)

theorem RS.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {Pre : SpillState → Prop}
    {P : α → SpillState → Prop} {Q : β → SpillState → Prop}
    (hm : RS f T G0 V0 sp Pre m P) (hk : ∀ a, RS f T G0 V0 sp (P a) (k a) Q) :
    RS f T G0 V0 sp Pre (m >>= k) Q := by
  intro s b s' hs hp h
  simp only [StateT.run_bind] at h
  cases hr : StateT.run m s with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  obtain ⟨h1, h2, h3⟩ := hm s r.1 r.2 hs hp hr
  obtain ⟨k1, k2, k3⟩ := hk r.1 r.2 b s' h1 h3 h
  exact ⟨k1, h2.trans k2, k3⟩

theorem RS.weaken {α : Type} {m : SpillM α} {Pre Pre' : SpillState → Prop}
    {P P' : α → SpillState → Prop} (h : RS f T G0 V0 sp Pre m P) (hpre : ∀ s, Pre' s → Pre s)
    (hpost : ∀ a s, P a s → P' a s) : RS f T G0 V0 sp Pre' m P' := fun s a s' hs hp hr =>
  let ⟨h1, h2, h3⟩ := h s a s' hs (hpre s hp) hr
  ⟨h1, h2, hpost a s' h3⟩

/-- Keep a fact about the variables that survives extension. -/
theorem RS.frame {α : Type} {m : SpillM α} {Pre : SpillState → Prop} {P : α → SpillState → Prop}
    (h : RS f T G0 V0 sp Pre m P) (R : Array Variable → Prop)
    (hR : ∀ V V', VExt V V' → R V → R V') :
    RS f T G0 V0 sp (fun s => Pre s ∧ R s.variables) m (fun a s => P a s ∧ R s.variables) :=
  fun s a s' hs hp hr =>
    let ⟨h1, h2, h3⟩ := h s a s' hs hp.1 hr
    ⟨h1, h2, h3, hR _ _ h2 hp.2⟩

theorem RS.of_rj {α : Type} {m : SpillM α} {P : α → Prop} (h : RJ f T G0 V0 sp m P)
    (Pre : SpillState → Prop) : RS f T G0 V0 sp Pre m (fun a _ => P a) :=
  fun s a s' hs _ hr => h s a s' hs trivial hr

theorem rs_pure {α : Type} {Pre : SpillState → Prop} {P : α → SpillState → Prop} {a : α}
    (h : ∀ s, Pre s → P a s) : RS f T G0 V0 sp Pre (pure a : SpillM α) P := by
  intro s b s' hs hp hr
  simp only [StateT.run_pure] at hr
  cases hr
  exact ⟨hs, VExt.refl _, h s hp⟩

theorem rj_pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    RJ f T G0 V0 sp (pure a : SpillM α) P := rs_pure fun _ _ => h

theorem RJ.bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {P : α → Prop} {Q : β → Prop}
    (hm : RJ f T G0 V0 sp m P) (hk : ∀ a, P a → RJ f T G0 V0 sp (k a) Q) :
    RJ f T G0 V0 sp (m >>= k) Q :=
  RS.bind hm fun a s b s' hs hp h => hk a hp s b s' hs trivial h

theorem RJ.seq {α β : Type} {m : SpillM α} {k : SpillM β} {Q : β → Prop}
    (hm : RJ f T G0 V0 sp m (fun _ => True)) (hk : RJ f T G0 V0 sp k Q) :
    RJ f T G0 V0 sp (m >>= fun _ => k) Q :=
  RJ.bind hm fun _ _ => hk

theorem rs_throw {α : Type} (msg : String) (Pre : SpillState → Prop) (P : α → SpillState → Prop) :
    RS f T G0 V0 sp Pre (throw msg : SpillM α) P := by
  intro s a s' _ _ h
  cases h

theorem rj_throw {α : Type} (msg : String) (P : α → Prop) :
    RJ f T G0 V0 sp (throw msg : SpillM α) P := rs_throw msg _ _

theorem rs_modify {Pre : SpillState → Prop} (g : SpillState → SpillState)
    (hv : ∀ s, (g s).variables = s.variables)
    (hg : ∀ s, SJ f T G0 V0 sp s → Pre s → SJ f T G0 V0 sp (g s)) :
    RS f T G0 V0 sp Pre (modify g : SpillM Unit) (fun _ _ => True) := by
  intro s a s' hs hp h
  simp only [StateT.run_modify] at h
  cases h
  exact ⟨hg s hs hp, by rw [hv]; exact VExt.refl _, trivial⟩

theorem rj_modify (g : SpillState → SpillState) (hv : ∀ s, (g s).variables = s.variables)
    (hg : ∀ s, SJ f T G0 V0 sp s → SJ f T G0 V0 sp (g s)) :
    RJ f T G0 V0 sp (modify g : SpillM Unit) (fun _ => True) :=
  rs_modify g hv fun s hs _ => hg s hs

/-- An `SJ` state with new equations and code over the same variables. -/
theorem SJ.upd {s : SpillState} (hs : SJ f T G0 V0 sp s) (eqs : List Equation) (code : Array XInstruction)
    (re : Nat)
    (heqs : ∀ e ∈ eqs, Gt G0 V0.size e.temporary ∧ e.temporary < s.variables.size)
    (hcode : ∀ x ∈ code.toList, XB f (Gt G0 V0.size) (TK T s.variables) x) :
    SJ f T G0 V0 sp { s with equations := eqs, code := code, reloadsReused := re } :=
  ⟨hs.ext0, hs.size, hs.temps, hs.nofix, heqs, hcode⟩

theorem rj_trim (n m : Nat) :
    RJ f T G0 V0 sp (modify fun state => { state with equations := trimEquations n m state.equations } :
      SpillM Unit) (fun _ => True) :=
  rj_modify _ (fun _ => rfl) fun s hs => hs.upd _ _ _ (fun e he => by
    obtain ⟨e0, h0, _, h2⟩ := trim_sub n m _ e he
    rw [h2]; exact hs.eqs e0 h0) hs.code

theorem rj_clear :
    RJ f T G0 V0 sp (modify fun state => { state with equations := [] } : SpillM Unit)
      (fun _ => True) :=
  rj_modify _ (fun _ => rfl) fun s hs => hs.upd _ _ _ (fun e he => by cases he) hs.code

theorem rj_killValue (v : Nat) : RJ f T G0 V0 sp (killValue v) (fun _ => True) :=
  rj_modify _ (fun _ => rfl) fun s hs =>
    hs.upd _ _ _ (fun e he => hs.eqs e (List.mem_filter.mp he).1) hs.code

theorem rs_rememberValue {v t : Nat} :
    RS f T G0 V0 sp (fun s => Gt G0 V0.size t ∧ t < s.variables.size) (rememberValue v t)
      (fun _ _ => True) :=
  rs_modify _ (fun _ => rfl) fun s hs hp => hs.upd _ _ _ (fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact hs.eqs e he) hs.code

theorem rj_rememberValue {v t : Nat} (ht : Gt G0 V0.size t) (hlt : t < V0.size) :
    RJ f T G0 V0 sp (rememberValue v t) (fun _ => True) := fun s a s' hs _ hr =>
  rs_rememberValue (sp := sp) (f := f) (T := T) s a s' hs ⟨ht, Nat.lt_of_lt_of_le hlt hs.size⟩ hr

/-- `t` exists in `V` and, if `v` is an original variable, has its class. -/
def Copy (V0 V : Array Variable) (v t : Nat) : Prop :=
  (∃ y, V[t]? = some y) ∧ ∀ x, V0[v]? = some x → ∃ y, V[t]? = some y ∧ spillClass y = spillClass x

theorem Copy.mono {V0 V V' : Array Variable} {v t : Nat} (h : Copy V0 V v t) (hV : VExt V V') :
    Copy V0 V' v t :=
  ⟨let ⟨y, hy⟩ := h.1; ⟨y, hV _ _ hy⟩, fun x hx =>
    let ⟨y, hy, hc⟩ := h.2 x hx; ⟨y, hV _ _ hy, hc⟩⟩

/-- Remember a temporary that is a copy. -/
theorem rs_rememberCopy {v w t : Nat} :
    RS f T G0 V0 sp (fun s => Gt G0 V0.size t ∧ Copy V0 s.variables w t) (rememberValue v t)
      (fun _ s => Gt G0 V0.size t ∧ Copy V0 s.variables w t) :=
  (rs_rememberValue.frame (fun V => Gt G0 V0.size t ∧ Copy V0 V w t)
    fun _ _ hV h => ⟨h.1, h.2.mono hV⟩).weaken
    (fun s h => ⟨⟨h.1, let ⟨_, hy⟩ := h.2.1; (Array.getElem?_eq_some_iff.mp hy).1⟩, h⟩)
    (fun _ _ h => h.2)

theorem rs_emitSpill {x : XInstruction} :
    RS f T G0 V0 sp (fun s => XB f (Gt G0 V0.size) (TK T s.variables) x) (emitSpill x)
      (fun _ _ => True) :=
  rs_modify _ (fun _ => rfl) fun s hs hx => hs.upd _ _ _ hs.eqs (by
    intro y hy
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hs.code y hy
    · exact hx)

theorem rj_emitSpill {x : XInstruction} (hx : XB f (Gt G0 V0.size) (TK T V0) x) :
    RJ f T G0 V0 sp (emitSpill x) (fun _ => True) := by
  intro s a s' hs _ hr
  exact rs_emitSpill s a s' hs (hx.mono (fun _ h => h) (TK.mono hs.ext0)) hr

theorem xb_nb {f : RTL.function} {G : Nat → Prop}
    {K : List (Option mreg) → Registers.reg → Nat → Prop} {x : XInstruction}
    (h : ∀ ef a r, x ≠ .builtin ef a r) : XB f G K x := fun ef a r he => absurd he (h ef a r)

theorem rj_emit_nb {x : XInstruction} (hx : ∀ ef a r, x ≠ .builtin ef a r) :
    RJ f T G0 V0 sp (emitSpill x) (fun _ => True) := rj_emitSpill (xb_nb hx)

theorem rj_bumpReused :
    RJ f T G0 V0 sp (modify fun state => { state with reloadsReused := state.reloadsReused + 1 } :
      SpillM Unit) (fun _ => True) :=
  rj_modify _ (fun _ => rfl) fun s hs => hs.upd _ _ _ hs.eqs hs.code

theorem rs_get : RS f T G0 V0 sp (fun _ => True) (get : SpillM SpillState)
    (fun st s => st = s) := by
  intro s a s' hs _ h
  simp only [StateT.run_get] at h
  cases h
  exact ⟨hs, VExt.refl _, rfl⟩

theorem reuseClass_eq {V : Array Variable} {i : Nat} {x : Variable} (h : V[i]? = some x) :
    reuseClass V i = spillClass x := by
  simp only [reuseClass, h, Option.getD_some]; rfl

theorem spillClass_unfixed {x : Variable} (h : ∀ m, x.fixed ≠ some (.R m)) :
    spillClass x = registerClass x.type := by
  unfold spillClass
  split
  · rename_i m hm; exact absurd hm (h m)
  · rfl

/-- A step that keeps any extension-stable fact of the variables. -/
theorem RJ.keep {α : Type} {m : SpillM α} {P : α → Prop} (h : RJ f T G0 V0 sp m P)
    (R : Array Variable → Prop) (hR : ∀ V V', VExt V V' → R V → R V') :
    RS f T G0 V0 sp (fun s => R s.variables) m (fun _ s => R s.variables) :=
  fun s a s' hs hp hr =>
    let ⟨h1, h2, _⟩ := h s a s' hs trivial hr
    ⟨h1, h2, hR _ _ h2 hp⟩

theorem rs_spillTemporary {v : Nat} (hv : sp.contains v = true) :
    RS f T G0 V0 sp (fun _ => True) (spillTemporary v)
      (fun t s => Gt G0 V0.size t ∧ Copy V0 s.variables v t) := by
  intro s a s' hs _ h
  simp only [spillTemporary, StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · rename_i info hinfo
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] at h
    cases h
    have hext := VExt.push s.variables { type := info.type }
    have hnew : (s.variables.push { type := info.type })[s.variables.size]? =
        some { type := info.type } := by simp
    refine ⟨⟨hs.ext0.trans hext, by simp; have := hs.size; omega, fun i x hi hx => ?_,
      fun w x m hw hx => ?_, fun e he => ⟨(hs.eqs e he).1, by simp; have := (hs.eqs e he).2; omega⟩,
      fun y hy => (hs.code y hy).mono (fun _ h => h) (TK.mono hext)⟩, hext,
      .inr hs.size, ⟨_, hnew⟩, fun x hx => ⟨_, hnew, ?_⟩⟩
    · rw [Array.getElem?_push] at hx
      split at hx
      · cases hx; rfl
      · exact hs.temps i x hi hx
    · rw [Array.getElem?_push] at hx
      split at hx
      · cases hx; intro h; cases h
      · exact hs.nofix w x m hw hx
    · rw [hs.ext0 _ _ hx] at hinfo
      cases hinfo
      rw [spillClass_unfixed (fun m => hs.nofix v _ m hv (hs.ext0 _ _ hx))]
      rfl
  · cases h

/-- How the spill round's leaf `v'` relates to the original leaf `v`, in variables `V`. -/
def Lf (G0 : Nat → Prop) (V0 : Array Variable) (sp : IndexSet) (V : Array Variable)
    (v v' : Nat) : Prop :=
  (sp.contains v = false → v' = v) ∧ (sp.contains v = true → Gt G0 V0.size v' ∧ Copy V0 V v v')

theorem Lf.mono {V V' : Array Variable} {v v' : Nat} (h : Lf G0 V0 sp V v v') (hV : VExt V V') :
    Lf G0 V0 sp V' v v' :=
  ⟨h.1, fun hc => ⟨(h.2 hc).1, (h.2 hc).2.mono hV⟩⟩

theorem Lf.gt {V : Array Variable} {v v' : Nat} (h : Lf G0 V0 sp V v v')
    (hv : Gt G0 V0.size v) : Gt G0 V0.size v' := by
  cases hc : sp.contains v
  · rw [h.1 hc]; exact hv
  · exact (h.2 hc).1

theorem rs_reloadValue (v : Nat) :
    RS f T G0 V0 sp (fun _ => True) (reloadValue sp v) (fun v' s => Lf G0 V0 sp s.variables v v') := by
  unfold reloadValue
  split
  · rename_i hc
    exact rs_pure fun _ _ => ⟨fun _ => rfl, fun h => by simp_all⟩
  · rename_i hc
    have hc' : sp.contains v = true := by simpa using hc
    refine RS.bind rs_get fun st => ?_
    split
    · rename_i e he
      intro s a s' hs hst hr
      subst hst
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure] at hr
      cases hr
      have hmem := List.mem_of_find?_eq_some he
      have hpred := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hval, hcls⟩ := hpred
      obtain ⟨hgt, hlt⟩ := hs.eqs e hmem
      have hy : st.variables[e.temporary]? = some st.variables[e.temporary] :=
        Array.getElem?_eq_getElem hlt
      refine ⟨hs.upd _ _ _ hs.eqs hs.code, VExt.refl _, fun h => by simp_all, fun _ =>
        ⟨hgt, ⟨_, hy⟩, fun x hx => ⟨_, hy, ?_⟩⟩⟩
      rw [← reuseClass_eq hy, ← reuseClass_eq (hs.ext0 _ _ hx), hcls]
    · refine (rs_spillTemporary hc').weaken (fun _ _ => trivial) (fun _ _ h => h) |>.bind
        fun t => ?_
      have hR : ∀ V V', VExt V V' → (Gt G0 V0.size t ∧ Copy V0 V v t) →
          (Gt G0 V0.size t ∧ Copy V0 V' v t) := fun _ _ hV h => ⟨h.1, h.2.mono hV⟩
      refine RS.bind ((rj_emit_nb (x := .reload v t) (by intro _ _ _ h; cases h)).keep _ hR)
        fun _ => ?_
      refine RS.bind rs_rememberCopy fun _ => ?_
      exact rs_pure fun s h => ⟨fun h' => by simp_all, fun _ => h⟩

theorem RS.keepWith {α : Type} {m : SpillM α} {Q : α → SpillState → Prop}
    (h : RS f T G0 V0 sp (fun _ => True) m Q) (R : Array Variable → Prop)
    (hR : ∀ V V', VExt V V' → R V → R V') :
    RS f T G0 V0 sp (fun s => R s.variables) m (fun a s => Q a s ∧ R s.variables) :=
  (h.frame R hR).weaken (fun _ h => ⟨trivial, h⟩) (fun _ _ h => h)

theorem RS.toTrue {α : Type} {m : SpillM α} {Pre : SpillState → Prop} {P : α → SpillState → Prop}
    (h : RS f T G0 V0 sp Pre m P) : RS f T G0 V0 sp Pre m (fun _ _ => True) :=
  h.weaken (fun _ h => h) (fun _ _ _ => trivial)

/-- Non-builtin instructions. -/
def NB (x : XInstruction) : Prop := ∀ ef a r, x ≠ .builtin ef a r

theorem rs_saveValue (v : Nat) :
    RS f T G0 V0 sp (fun _ => True) (saveValue sp v)
      (fun r s => Lf G0 V0 sp s.variables v r.1 ∧ ∀ x ∈ r.2, NB x) := by
  unfold saveValue
  refine RS.bind (rj_killValue v) fun _ => ?_
  split
  · rename_i hc
    exact rs_pure fun _ _ => ⟨⟨fun _ => rfl, fun h => by simp_all⟩, fun _ h => by cases h⟩
  · rename_i hc
    have hc' : sp.contains v = true := by simpa using hc
    refine (rs_spillTemporary hc').weaken (fun _ _ => trivial) (fun _ _ h => h) |>.bind
      fun t => ?_
    refine RS.bind rs_rememberCopy fun _ => ?_
    exact rs_pure fun s h => ⟨⟨fun h' => by simp_all, fun _ => h⟩, by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      intro _ _ _ h; cases h⟩

theorem rj_any_mapM {α β : Type} {g : α → SpillM β}
    (hg : ∀ a, RJ f T G0 V0 sp (g a) (fun _ => True)) :
    ∀ (l : List α), RJ f T G0 V0 sp (l.mapM g) (fun _ => True)
  | [] => by rw [List.mapM_nil]; exact rj_pure trivial
  | a :: l => by
      rw [List.mapM_cons]
      exact RJ.bind (hg a) fun _ _ => RJ.bind (rj_any_mapM hg l) fun _ _ => rj_pure trivial

theorem rj_reloads (l : List Nat) :
    RJ f T G0 V0 sp (l.mapM (reloadValue sp)) (fun _ => True) :=
  rj_any_mapM (fun v => (rs_reloadValue v).toTrue) l

theorem rj_forM_emit : ∀ (l : List XInstruction), (∀ x ∈ l, NB x) →
    RJ f T G0 V0 sp (l.forM emitSpill) (fun _ => True)
  | [], _ => by
      simpa using rj_pure (f := f) (T := T) (G0 := G0) (V0 := V0) (sp := sp)
        (P := fun _ : PUnit => True) trivial
  | x :: l, h => by
      unfold List.forM
      exact RJ.seq (rj_emit_nb (h x List.mem_cons_self))
        (rj_forM_emit l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem rj_forM_kill : ∀ (l : List Nat), RJ f T G0 V0 sp (l.forM killValue) (fun _ => True)
  | [] => by
      simpa using rj_pure (f := f) (T := T) (G0 := G0) (V0 := V0) (sp := sp)
        (P := fun _ : PUnit => True) trivial
  | x :: l => by
      unfold List.forM
      exact RJ.seq (rj_killValue x) (rj_forM_kill l)

theorem argMatch_lf_mono {V V' : Array Variable} (hV : VExt V V') {a b : builtin_arg Nat}
    (h : ArgMatch (Lf G0 V0 sp V) a b) : ArgMatch (Lf G0 V0 sp V') a b :=
  h.imp fun _ _ h => h.mono hV

theorem argsMatch_lf_mono {V V' : Array Variable} (hV : VExt V V') {a b : List (builtin_arg Nat)}
    (h : ArgsMatch (Lf G0 V0 sp V) a b) : ArgsMatch (Lf G0 V0 sp V') a b :=
  h.imp fun _ _ h => h.mono hV

theorem resMatch_lf_mono {V V' : Array Variable} (hV : VExt V V') {a b : builtin_res Nat}
    (h : ResMatch (Lf G0 V0 sp V) a b) : ResMatch (Lf G0 V0 sp V') a b :=
  h.imp fun _ _ h => h.mono hV

theorem rs_reloadBuiltin : ∀ (a : builtin_arg Nat),
    RS f T G0 V0 sp (fun _ => True) (reloadBuiltin sp a)
      (fun b s => ArgMatch (Lf G0 V0 sp s.variables) a b)
  | .BA v => by
      simp only [reloadBuiltin]
      exact RS.bind (rs_reloadValue v) fun t => rs_pure fun _ h => .BA h
  | .BA_splitlong x y => by
      simp only [reloadBuiltin]
      exact RS.bind (rs_reloadBuiltin x) fun a =>
        RS.bind (RS.keepWith (rs_reloadBuiltin y) _ fun _ _ hV h => argMatch_lf_mono hV h)
        fun b => rs_pure fun _ h => .BA_splitlong h.2 h.1
  | .BA_addptr x y => by
      simp only [reloadBuiltin]
      exact RS.bind (rs_reloadBuiltin x) fun a =>
        RS.bind (RS.keepWith (rs_reloadBuiltin y) _ fun _ _ hV h => argMatch_lf_mono hV h)
        fun b => rs_pure fun _ h => .BA_addptr h.2 h.1
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack .. | .BA_addrstack _
  | .BA_loadglobal .. | .BA_addrglobal .. => by
      simp only [reloadBuiltin]; exact rs_pure fun _ _ => by constructor

theorem rs_mapM_reloadBuiltin : ∀ (l : List (builtin_arg Nat)),
    RS f T G0 V0 sp (fun _ => True) (l.mapM (reloadBuiltin sp))
      (fun bs s => ArgsMatch (Lf G0 V0 sp s.variables) l bs)
  | [] => by rw [List.mapM_nil]; exact rs_pure fun _ _ => .nil
  | a :: l => by
      rw [List.mapM_cons]
      exact RS.bind (rs_reloadBuiltin a) fun b =>
        RS.bind (RS.keepWith (rs_mapM_reloadBuiltin l) _ fun _ _ hV h => argMatch_lf_mono hV h)
        fun bs => rs_pure fun _ h => .cons h.2 h.1

theorem rs_saveBuiltin : ∀ (a : builtin_res Nat),
    RS f T G0 V0 sp (fun _ => True) (saveBuiltin sp a)
      (fun b s => ResMatch (Lf G0 V0 sp s.variables) a b.1 ∧ ∀ x ∈ b.2, NB x)
  | .BR v => by
      simp only [saveBuiltin]
      exact RS.bind (rs_saveValue v) fun t => rs_pure fun _ h => ⟨.BR h.1, h.2⟩
  | .BR_none => by
      simp only [saveBuiltin]; exact rs_pure fun _ _ => ⟨.BR_none, fun _ h => by cases h⟩
  | .BR_splitlong x y => by
      simp only [saveBuiltin]
      exact RS.bind (rs_saveBuiltin x) fun a =>
        RS.bind (RS.keepWith (rs_saveBuiltin y) (fun V => ResMatch (Lf G0 V0 sp V) x a.1 ∧
            ∀ z ∈ a.2, NB z) fun _ _ hV h => ⟨resMatch_lf_mono hV h.1, h.2⟩)
        fun b => rs_pure fun _ h => ⟨.BR_splitlong h.2.1 h.1.1, fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact h.2.2 z hz
          · exact h.1.2 z hz⟩

end

theorem consX_of_forall2 {G0 : Nat → Prop} {V0 V : Array Variable} {sp : IndexSet} {vs vs' : List Nat}
    {cs : List (Option mreg)} (hc : ConsX vs cs) (h : Forall2 (Lf G0 V0 sp V) vs vs')
    (hsp : ∀ m, sp.contains (machineIndex m) = false) : ConsX vs' cs := by
  intro i v' m hv' hcs
  obtain ⟨v, hv, hl⟩ := h.get i v' hv'
  have := hc i v m hv hcs
  subst this
  exact hl.1 (hsp m)

theorem tk_lf {T : RTLtyping.regenv} {G0 : Nat → Prop} {V0 V : Array Variable} {sp : IndexSet}
    {cs : List (Option mreg)} {r : Registers.reg} {v v' : Nat} (hk : TK T V0 cs r v)
    (hl : Lf G0 V0 sp V v v') (hV0 : VExt V0 V) (hsp : ∀ m, sp.contains (machineIndex m) = false) :
    TK T V cs r v' := by
  cases hc : sp.contains v
  · rw [hl.1 hc]; exact TyLeaf.mono hk hV0
  · rcases hk with ⟨m, _, rfl⟩ | ⟨x, hx, hcl⟩
    · rw [hsp m] at hc; cases hc
    · obtain ⟨y, hy, hcy⟩ := (hl.2 hc).2.2 x hx
      exact .inr ⟨y, hy, hcy.trans hcl⟩

theorem builtinOK_spill {f : RTL.function} {T : RTLtyping.regenv} {G0 : Nat → Prop}
    {V0 V : Array Variable} {sp : IndexSet}
    {ef : external_function} {args args' : List (builtin_arg Nat)} {res res' : builtin_res Nat}
    (h : BuiltinOK f G0 (TK T V0) ef args res) (hV0 : VExt V0 V)
    (ha : ArgsMatch (Lf G0 V0 sp V) args args')
    (hr : ResMatch (Lf G0 V0 sp V) res res') (hsp : ∀ m, sp.contains (machineIndex m) = false) :
    BuiltinOK f (Gt G0 V0.size) (TK T V) ef args' res' := by
  obtain ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, hm⟩, h3, hK, h4, h5, h6⟩ := h
  refine ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, (hm.trans ha).imp fun _ _ ⟨_, hk, hl⟩ =>
    tk_lf hk hl hV0 hsp⟩, (h3.trans hr).imp fun _ _ _ => trivial, ?_,
    consX_of_forall2 h4 ha.params hsp, consX_of_forall2 h5 hr.params hsp, fun v' hv' => ?_⟩
  · intro x v' hx hv'
    subst hx hv'
    cases h3 with
    | BR _ =>
        cases hr with
        | BR hl => exact tk_lf (hK x _ rfl rfl) hl hV0 hsp
  rcases List.mem_append.mp hv' with hv' | hv'
  · obtain ⟨v, hv, hl⟩ := ha.params.mem v' hv'
    exact hl.gt (.inl (h6 v (List.mem_append_left _ hv)))
  · obtain ⟨v, hv, hl⟩ := hr.params.mem v' hv'
    exact hl.gt (.inl (h6 v (List.mem_append_right _ hv)))

/-- The spill round's version of an annotation or debug builtin: the arguments stay, the
result is saved. -/
theorem builtinOK_spill_res {f : RTL.function} {T : RTLtyping.regenv} {G0 : Nat → Prop}
    {V0 V : Array Variable} {sp : IndexSet}
    {ef : external_function} {args : List (builtin_arg Nat)} {res res' : builtin_res Nat}
    (h : BuiltinOK f G0 (TK T V0) ef args res) (hV0 : VExt V0 V)
    (hr : ResMatch (Lf G0 V0 sp V) res res') (hsp : ∀ m, sp.contains (machineIndex m) = false) :
    BuiltinOK f (Gt G0 V0.size) (TK T V) ef args res' := by
  obtain ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, hm⟩, h3, hK, h4, h5, h6⟩ := h
  refine ⟨ra, rr, s, pc, h1, ⟨ra', hs, hd, hm.imp fun _ _ hk => TK.mono hV0 _ _ _ hk⟩,
    (h3.trans hr).imp fun _ _ _ => trivial, ?_, h4, consX_of_forall2 h5 hr.params hsp,
    fun v' hv' => ?_⟩
  · intro x v' hx hv'
    subst hx hv'
    cases h3 with
    | BR _ =>
        cases hr with
        | BR hl => exact tk_lf (hK x _ rfl rfl) hl hV0 hsp
  rcases List.mem_append.mp hv' with hv' | hv'
  · exact .inl (h6 v' (List.mem_append_left _ hv'))
  · obtain ⟨v, hv, hl⟩ := hr.params.mem v' hv'
    exact hl.gt (.inl (h6 v (List.mem_append_right _ hv)))

section
variable {f : RTL.function} {T : RTLtyping.regenv} {G0 : Nat → Prop} {V0 : Array Variable}
  {sp : IndexSet}

/-- Facts about a fresh temporary `t` that every later step keeps. -/
def TmpR (G0 : Nat → Prop) (V0 : Array Variable) (w t : Nat) (V : Array Variable) : Prop :=
  Gt G0 V0.size t ∧ Copy V0 V w t

theorem tmpR_mono {w t : Nat} :
    ∀ V V', VExt V V' → TmpR G0 V0 w t V → TmpR G0 V0 w t V' := fun _ _ hV h => ⟨h.1, h.2.mono hV⟩

theorem RJ.tmp {α : Type} {m : SpillM α} {P : α → Prop} (h : RJ f T G0 V0 sp m P) (w t : Nat) :
    RS f T G0 V0 sp (fun s => TmpR G0 V0 w t s.variables) m
      (fun _ s => TmpR G0 V0 w t s.variables) := h.keep _ tmpR_mono

theorem rs_spillInstruction (maxAge : Nat) (x : XInstruction)
    (hx : XB f G0 (TK T V0) x) (hop : ∀ o args r, x = .op o args r → twoAddress o = true →
      G0 r ∧ r < V0.size)
    (hsp : ∀ m, sp.contains (machineIndex m) = false) :
    RJ f T G0 V0 sp (spillInstruction sp maxAge x) (fun _ => True) := by
  have nb : ∀ y : XInstruction, (∀ ef a r, y ≠ .builtin ef a r) →
      RJ f T G0 V0 sp (emitSpill y) (fun _ => True) := fun y hy => rj_emit_nb hy
  have nb' : ∀ (y : XInstruction) (w t : Nat), (∀ ef a r, y ≠ .builtin ef a r) →
      RS f T G0 V0 sp (fun s => TmpR G0 V0 w t s.variables) (emitSpill y)
        (fun _ s => TmpR G0 V0 w t s.variables) := fun y w t hy => (nb y hy).tmp w t
  unfold spillInstruction
  refine RJ.seq (rj_trim _ _) ?_
  cases x with
  | move a d =>
      simp only
      split
      · exact RJ.seq rj_clear (RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear)
      split
      · rename_i hc
        have hca : sp.contains a = true := by simp_all
        refine RS.bind (rs_reloadValue a) fun t => ?_
        refine RS.bind ((nb' _ a t (by intro _ _ _ h; cases h)).weaken
          (fun _ h => h.2 hca) (fun _ _ h => h)) fun _ => ?_
        refine RS.bind ((rj_killValue d).tmp a t) fun _ => ?_
        exact (rs_rememberCopy (v := d)).toTrue
      · exact RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_killValue d)
  | reload _ _ => exact rj_throw _ _
  | spill _ _ => exact rj_throw _ _
  | parmove ss ds t1 t2 =>
      exact RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_forM_kill ds)
  | op o args r =>
      simp only
      split
      · rename_i first rest htwo
        have hr := hop o _ r rfl (by simp_all)
        split
        · exact RJ.bind (rj_reloads rest) fun _ _ =>
            RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_killValue r)
        · rename_i hrs _
          refine RS.bind (rs_spillTemporary hrs) fun t => ?_
          refine RS.bind ((rj_reloads rest).tmp r t) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind ((rj_killValue r).tmp r t) fun _ => ?_
          exact (rs_rememberCopy (v := r)).toTrue
        · exact RJ.seq (rj_killValue r) (RJ.seq (rj_rememberValue (.inl hr.1) hr.2)
            (RJ.seq (nb _ (by intro _ _ _ h; cases h))
              (RJ.bind (rj_reloads rest) fun _ _ =>
                RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_killValue r))))
        · rename_i hrs _
          refine RS.bind (rs_spillTemporary hrs) fun t => ?_
          refine RS.bind (rs_rememberCopy (v := first)) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind ((rj_reloads rest).tmp r t) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind (nb' _ r t (by intro _ _ _ h; cases h)) fun _ => ?_
          refine RS.bind ((rj_killValue r).tmp r t) fun _ => ?_
          refine RS.bind ((rj_killValue t).tmp r t) fun _ => ?_
          exact (rs_rememberCopy (v := r)).toTrue
      · exact RJ.bind (rj_reloads _) fun _ _ =>
          RJ.bind ((rs_saveValue r).weaken (fun _ h => h) (fun p _ hp => hp.2)) fun p hp =>
            RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_forM_emit _ hp)
  | load ch ad args d =>
      exact RJ.bind (rj_reloads args) fun _ _ =>
        RJ.bind ((rs_saveValue d).weaken (fun _ h => h) (fun p _ hp => hp.2)) fun p hp =>
          RJ.seq (nb _ (by intro _ _ _ h; cases h)) (rj_forM_emit _ hp)
  | store ch ad args src =>
      exact RJ.bind (rj_reloads args) fun _ _ =>
        RJ.bind (rs_reloadValue src).toTrue fun _ _ => nb _ (by intro _ _ _ h; cases h)
  | call sg t args res =>
      refine RJ.seq rj_clear ?_
      cases t with
      | inl v =>
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]
          exact RJ.bind (rs_reloadValue v).toTrue fun _ _ =>
            RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear
      | inr sym =>
          simp only [pure_bind]
          exact RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear
  | tailcall sg t args =>
      refine RJ.seq rj_clear ?_
      cases t with
      | inl v =>
          simp only [map_eq_pure_bind, bind_assoc, pure_bind]
          exact RJ.bind (rs_reloadValue v).toTrue fun _ _ =>
            RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear
      | inr sym =>
          simp only [pure_bind]
          exact RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear
  | builtin ef args res =>
      have gen : RJ f T G0 V0 sp (do
          let arguments ← args.mapM (reloadBuiltin sp)
          let (result, after) ← saveBuiltin sp res
          emitSpill (.builtin ef arguments result)
          after.forM emitSpill
          if clearsAroundBuiltin ef then
            modify fun state => { state with equations := [] }) (fun _ => True) := by
        refine RS.bind (rs_mapM_reloadBuiltin args) fun as => ?_
        refine RS.bind (RS.keepWith (rs_saveBuiltin res) _ fun _ _ hV h =>
          argsMatch_lf_mono hV h) fun p => ?_
        obtain ⟨result, after⟩ := p
        intro s b s' hs hpre hr
        obtain ⟨⟨hres, hnb⟩, hargs⟩ := hpre
        have hxb : XB f (Gt G0 V0.size) (TK T s.variables) (.builtin ef as result) := by
          intro ef' a r he
          cases he
          exact builtinOK_spill (hx _ _ _ rfl) hs.ext0 hargs hres hsp
        refine (RS.bind (Q := fun _ _ => True) rs_emitSpill fun _ =>
          RS.bind (Q := fun _ _ => True) (rj_forM_emit after hnb) fun _ => ?_) s b s' hs hxb hr
        split
        · exact rj_clear
        · exact rj_pure trivial
      have ann : RJ f T G0 V0 sp (do
          let (result, after) ← saveBuiltin sp res
          emitSpill (.builtin ef args result)
          after.forM emitSpill) (fun _ => True) := by
        refine RS.bind (rs_saveBuiltin res) fun p => ?_
        obtain ⟨result, after⟩ := p
        intro s b s' hs hpre hr
        obtain ⟨hres, hnb⟩ := hpre
        have hxb : XB f (Gt G0 V0.size) (TK T s.variables) (.builtin ef args result) := by
          intro ef' a r he
          cases he
          exact builtinOK_spill_res (hx _ _ _ rfl) hs.ext0 hres hsp
        exact (RS.bind (Q := fun _ _ => True) rs_emitSpill fun _ => rj_forM_emit after hnb)
          s b s' hs hxb hr
      cases ef
      all_goals first
        | exact ann
        | exact gen
        | exact RJ.seq rj_clear gen
        | exact RJ.seq (rj_forM_kill _) ann
  | branch _ => exact nb _ (by intro _ _ _ h; cases h)
  | cond c args _ _ =>
      exact RJ.bind (rj_reloads args) fun _ _ => nb _ (by intro _ _ _ h; cases h)
  | jumptable a _ =>
      exact RJ.bind (rs_reloadValue a).toTrue fun _ _ => nb _ (by intro _ _ _ h; cases h)
  | ret _ => exact RJ.seq (nb _ (by intro _ _ _ h; cases h)) rj_clear

theorem rj_forM_spill (maxAge : Nat) (b : Bool) (hsp : ∀ m, sp.contains (machineIndex m) = false) :
    ∀ l : List XInstruction, (∀ x ∈ l, XB f G0 (TK T V0) x ∧
      ∀ o args r, x = .op o args r → twoAddress o = true → G0 r ∧ r < V0.size) →
      RJ f T G0 V0 sp (l.forM (spillStep sp maxAge b)) (fun _ => True)
  | [], _ => by unfold List.forM; exact rj_pure trivial
  | x :: l, h => by
      unfold List.forM
      have hx := rs_spillInstruction maxAge x (h x List.mem_cons_self).1
          (h x List.mem_cons_self).2 hsp
      refine RJ.seq ?_ (rj_forM_spill maxAge b hsp l (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      unfold spillStep
      split
      · exact RJ.seq rj_clear (RJ.seq hx rj_clear)
      · exact hx

end

/-- Spill-round inputs: builtins satisfy `XB f G0 (TK T V0)`, two-address results satisfy `G0`
and are variables of `V0`. -/
def SpillIn (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop) (V0 : Array Variable)
    (x : XInstruction) : Prop :=
  XB f G0 (TK T V0) x ∧ ∀ o args r, x = .op o args r → twoAddress o = true → G0 r ∧ r < V0.size

/-- The invariant facts that survive a change of equations and code. -/
structure SJ0 (G0 : Nat → Prop) (V0 : Array Variable) (sp : IndexSet) (V : Array Variable) : Prop where
  ext0 : VExt V0 V
  size : V0.size ≤ V.size
  temps : ∀ (i : Nat) x, V0.size ≤ i → V[i]? = some x → x.fixed = none
  nofix : ∀ (v : Nat) x m, sp.contains v = true → V[v]? = some x → x.fixed ≠ some (.R m)

theorem spillTraversal_xb (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop)
    (original : XFunction) (sp : IndexSet) (maxAge : Nat)
    (hsp : ∀ m, sp.contains (machineIndex m) = false)
    (ho : ∀ b ∈ original.blocks, ∀ x ∈ b.instructions, SpillIn f T G0 original.variables x)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r)
    (hp : ∀ p ∈ pending, ∀ e ∈ p.2, Gt G0 original.variables.size e.temporary ∧
      e.temporary < state.variables.size)
    (hb : ∀ b ∈ blocks, ∀ x ∈ b.instructions,
      XB f (Gt G0 original.variables.size) (TK T state.variables) x)
    (hs : SJ0 G0 original.variables sp state.variables) :
    spillTraversal original sp maxAge pending visited blocks state = .ok r →
      (∀ b ∈ r.1, ∀ x ∈ b.instructions,
        XB f (Gt G0 original.variables.size) (TK T r.2.1.variables) x) ∧
      SJ0 G0 original.variables sp r.2.1.variables := by
  fun_induction spillTraversal original sp maxAge pending visited blocks state generalizing r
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
    have hsj : SJ f T G0 original.variables sp st :=
      ⟨hs.ext0, hs.size, hs.temps, hs.nofix, hp (index, eqs) List.mem_cons_self, by simp [st]⟩
    have h' := rj_forM_spill maxAge _ hsp block.instructions
      (ho block (Array.mem_of_getElem? hblock)) st () st' hsj trivial hq
    obtain ⟨hj, hV, -⟩ := h'
    refine ih st' r ?_ ?_ ⟨hj.ext0, hj.size, hj.temps, hj.nofix⟩ (by simpa using h)
    · intro p hpm
      simp only [List.mem_append, List.mem_filterMap] at hpm
      rcases hpm with ⟨succ, _, hsucc⟩ | hpm
      · split at hsucc
        · split at hsucc
          · cases hsucc; exact hj.eqs
          · cases hsucc
        · cases hsucc
      · intro e he
        obtain ⟨h1, h2⟩ := hp p (List.mem_cons_of_mem _ hpm) e he
        have : (st.variables[e.temporary]?).isSome := by simp [st, h2]
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp this
        exact ⟨h1, (Array.getElem?_eq_some_iff.mp (hV _ _ hy)).1⟩
    · intro b hbm
      rw [Array.set!_eq_setIfInBounds] at hbm
      rcases Array.mem_or_eq_of_mem_setIfInBounds hbm with hbm | rfl
      · exact fun x hx => (hb b hbm x hx).mono (fun _ h => h) (TK.mono hV)
      · exact hj.code

theorem insertSpills_xb (f : RTL.function) (T : RTLtyping.regenv) (G0 : Nat → Prop)
    (original : XFunction) (sp : IndexSet) (round : Nat) {X : XFunction} {n : Nat}
    (h : insertSpills original sp round = .ok (X, n))
    (hsp : ∀ m, sp.contains (machineIndex m) = false)
    (hspR : ∀ (v : Nat) x m, sp.contains v = true → original.variables[v]? = some x →
      x.fixed ≠ some (.R m))
    (ho : ∀ b ∈ original.blocks.toList, ∀ x ∈ b.instructions, SpillIn f T G0 original.variables x) :
    ∀ b ∈ X.blocks.toList, ∀ x ∈ b.instructions,
      XB f (Gt G0 original.variables.size) (TK T X.variables) x := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i p hp
  obtain ⟨blocks, state, _⟩ := p
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, _⟩ := h
  have ho' : ∀ b ∈ original.blocks, ∀ x ∈ b.instructions, SpillIn f T G0 original.variables x :=
    fun b hb => ho b (Array.mem_toList_iff.mpr hb)
  have := spillTraversal_xb f T G0 original sp _ hsp ho' _ {}
    original.blocks _ _
    (fun p hp => by
      simp only [List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      intro e he; cases he)
    (fun b hb x hx => (ho' b hb x hx).1.mono (fun v hv => .inl hv) fun _ _ _ h => h)
    ⟨VExt.refl _, Nat.le_refl _, fun i x hi hx => by
      have := (Array.getElem?_eq_some_iff.mp hx).1; simp at this; omega, hspR⟩ hp
  exact fun b hb => this.1 b (Array.mem_toList_iff.mp hb)

/-! ## Allocation rounds -/

/-- No spilled variable is fixed to a machine register. -/
def SpR (original : XFunction) (sp : IndexSet) : Prop :=
  ∀ (v : Nat) x m, sp.contains v = true → original.variables[v]? = some x → x.fixed ≠ some (.R m)

theorem SpR.machine {original : XFunction} {sp : IndexSet}
    (hfix0 : ∀ m, (variableInfo original (machineIndex m)).fixed = some (.R m))
    (h : SpR original sp) : ∀ m, sp.contains (machineIndex m) = false := by
  intro m
  cases hc : sp.contains (machineIndex m)
  · rfl
  exfalso
  have hf := hfix0 m
  unfold variableInfo at hf
  cases hx : original.variables[machineIndex m]? with
  | none => rw [hx] at hf; cases hf
  | some x => rw [hx] at hf; exact h _ x m hc hx hf

/-- Variables fixed to machine registers are never spilled: each round spills only
stack-coloured variables, and such a variable is coloured with its register. -/
theorem allocationRounds_final (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (original : XFunction) (dead : Nat)
    (hfix : ∀ X, (X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n)) →
      ∀ m, (variableInfo X (machineIndex m)).fixed = some (.R m)) :
    ∀ round spilled {tf stats}, SpR original spilled →
      allocationRounds cfg ctx original dead round spilled = .ok (tf, stats) →
      ∃ X L col needed r, (X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n) ∧
          SpR original sp) ∧
        findColoring cfg ctx X L = .ok col ∧ neededSpills X col = .ok needed ∧
        needed.isEmpty = true ∧ emitLTL X col = .ok (tf, r)
  | round, spilled, tf, stats, hsp, h => by
      have step : ∀ X, (X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n) ∧
            SpR original sp) → ∀ L col needed,
          findColoring cfg ctx X L = .ok col → neededSpills X col = .ok needed →
          SpR original needed := by
        intro X hX L col needed hcol hn v x m hc hx hfx
        obtain ⟨sl, pos, ty, hS⟩ := Provenance.neededSpills_stack X col needed hn v
          (LivenessSound.contains_iff.mp hc)
        have hvx : variableInfo X v = x := by
          unfold variableInfo
          rcases hX with rfl | ⟨sp, rd, n, h1, _⟩
          · rw [hx]; rfl
          · have hv : v < original.variables.size := (Array.getElem?_eq_some_iff.mp hx).1
            rw [(XTLFixed.insertSpills_ext h1).2.1 v hv, hx]; rfl
        have := findColoring_fixed cfg ctx X L col hcol v _ (by rw [hvx]; exact hfx)
        rw [this] at hS; cases hS
      have hunion : ∀ needed : IndexSet, SpR original needed →
          SpR original (setUnion spilled needed) := by
        intro needed hn v x m hc
        rw [contains_setUnion] at hc
        cases h1 : spilled.contains v
        · rw [h1, Bool.false_or] at hc; exact hn v x m hc
        · exact hsp v x m h1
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
        rename_i needed hneeded
        split at h
        · rename_i hempty
          split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, L, col, needed, _, .inl rfl, hcol, hneeded, hempty, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_final cfg ctx original dead hfix _ _
                (hunion needed (step _ (.inl rfl) L col needed hcol hneeded)) h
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
        rename_i needed hneeded
        split at h
        · rename_i hempty
          split at h
          · cases h
          rename_i q hq
          obtain ⟨res, removed, words⟩ := q
          simp only [pure, Except.pure, Except.ok.injEq] at h
          cases h
          exact ⟨_, L, col, needed, _, .inr ⟨_, _, _, hins, hsp⟩, hcol, hneeded, hempty, hq⟩
        · split at h
          · cases h
          · split at h
            · exact allocationRounds_final cfg ctx original dead hfix _ _
                (hunion needed (step _ (.inr ⟨_, _, _, hins, hsp⟩) L col needed hcol hneeded)) h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

/-! ## Emission -/

open EmissionLocations in
theorem allocatedBuiltinArg_match (col : Coloring) : ∀ {a : builtin_arg Nat} {b : builtin_arg loc},
    allocatedBuiltinArg col a = .ok b → ArgMatch (fun v l => col.locations[v]? = some l) a b
  | .BA v, b, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; rename_i l hl; exact .BA (allocatedLocation_some hl)
  | .BA_splitlong x y, b, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact .BA_splitlong (allocatedBuiltinArg_match col ‹_›) (allocatedBuiltinArg_match col ‹_›)
  | .BA_addptr x y, b, h => by
      simp only [allocatedBuiltinArg, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact .BA_addptr (allocatedBuiltinArg_match col ‹_›) (allocatedBuiltinArg_match col ‹_›)
  | .BA_int _, b, h | .BA_long _, b, h | .BA_float _, b, h | .BA_single _, b, h
  | .BA_loadstack .., b, h | .BA_addrstack _, b, h | .BA_loadglobal .., b, h
  | .BA_addrglobal .., b, h => by
      simp only [allocatedBuiltinArg, pure, Except.pure, Except.ok.injEq] at h
      subst h; constructor

theorem allocatedBuiltinArgs_match (col : Coloring) : ∀ {as : List (builtin_arg Nat)}
    {bs : List (builtin_arg loc)}, as.mapM (allocatedBuiltinArg col) = .ok bs →
    ArgsMatch (fun v l => col.locations[v]? = some l) as bs
  | [], bs, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; exact .nil
  | a :: as, bs, h => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact .cons (allocatedBuiltinArg_match col ‹_›) (allocatedBuiltinArgs_match col ‹_›)

open EmissionLocations in
theorem allocatedBuiltinResult_match (col : Coloring) : ∀ {a : builtin_res Nat} {b : builtin_res mreg},
    allocatedBuiltinResult col a = .ok b → ResMatch (fun v m => col.locations[v]? = some (.R m)) a b
  | .BR v, b, h => by
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; rename_i r hr; exact .BR (allocatedRegister_some hr)
  | .BR_none, b, h => by
      simp only [allocatedBuiltinResult, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .BR_none
  | .BR_splitlong x y, b, h => by
      simp only [allocatedBuiltinResult, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact .BR_splitlong (allocatedBuiltinResult_match col ‹_›)
            (allocatedBuiltinResult_match col ‹_›)

theorem emitInstruction_builtin (col : Coloring) (ef : external_function)
    (xa : List (builtin_arg Nat)) (xr : builtin_res Nat) (n : Nat) {code n'}
    (h : emitInstruction col (.builtin ef xa xr) n = .ok (code, n')) :
    ∃ la lr, code = [.Lbuiltin ef la lr] ∧
      ArgsMatch (fun v l => col.locations[v]? = some l) xa la ∧
      ResMatch (fun v m => col.locations[v]? = some (.R m)) xr lr := by
  simp only [emitInstruction, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h)
  all_goals try (cases h; done)
  cases h
  exact ⟨_, _, rfl, allocatedBuiltinArgs_match col ‹_›, allocatedBuiltinResult_match col ‹_›⟩

theorem faithful_no_builtin {t : Tok} {o : List Tok} (h : Faithful t o)
    (ht : ∀ ef, t ≠ .builtin ef) (ef : external_function) : Tok.builtin ef ∉ o := by
  intro hm
  cases t <;> simp only [Faithful] at h
  case builtin e => exact ht e rfl
  case mv => exact allMv_no_builtin h ef hm
  case branch => subst h; simp at hm
  all_goals first
    | (rcases h with h | ⟨pre, post, hpre, hpost, rfl⟩
       · exact allMv_no_builtin h ef hm
       · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
         exact hm.elim (allMv_no_builtin hpre ef) (allMv_no_builtin hpost ef))
    | (obtain ⟨pre, hpre, rfl⟩ := h
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at hm
       exact allMv_no_builtin hpre ef hm)

theorem emitInstruction_no_builtin (col : Coloring) (x : XInstruction) (n : Nat) {code n'}
    (h : emitInstruction col x n = .ok (code, n')) (hx : ∀ ef a r, x ≠ .builtin ef a r) :
    ∀ i ∈ code, ∀ ef a r, i ≠ .Lbuiltin ef a r := by
  intro i hi ef a r he
  subst he
  refine faithful_no_builtin (emitInstruction_faithful col x n h) ?_ ef
    (List.mem_map_of_mem (f := ltok) hi)
  intro e he
  cases x <;> simp [xtok] at he
  exact hx _ _ _ rfl

/-! ## Builtins of the allocated LTL -/

section
variable {α β : Type}

end

def isAnnotOrDebug : external_function → Bool
  | .EF_annot .. | .EF_debug .. => true
  | _ => false

theorem requiresRegister_builtin {ef : external_function} (h : isAnnotOrDebug ef = false)
    (a : List (builtin_arg Nat)) (r : builtin_res Nat) :
    requiresRegister (.builtin ef a r) = params_of_builtin_args a ++ params_of_builtin_res r := by
  cases ef <;> first | rfl | (simp [isAnnotOrDebug] at h)

theorem subtype_mreg (t : typ) (m : mreg) : subtype t (mreg_type m) = true := by
  cases m <;> cases t <;> rfl

/-- (E2) What an argument leaf `l` of an emitted builtin `ef`, standing for the RTL
register `r`, satisfies. -/
def ArgLeaf (env : RTLtyping.regenv) (ef : external_function) (r : Registers.reg) (l : loc) :
    Prop :=
  l ≠ .R FP0 ∧ (∀ sl ofs ty, l = .S sl ofs ty → sl = .Local) ∧
    (isAnnotOrDebug ef = false → ∃ m, l = .R m) ∧
    (∀ m, l = .R m → subtype (env r) (mreg_type m) = true) ∧
    ∀ m, l = .R m → machineClass m = registerClass (env r) ∨ some m ∈ (builtinConstraints ef).1

/-- (E2) What a result register `m` of an emitted builtin, standing for `r`, satisfies. -/
def ResLeaf (env : RTLtyping.regenv) (r : Registers.reg) (m : mreg) : Prop :=
  m ≠ FP0 ∧ subtype (env r) (mreg_type m) = true

/-- (E3) Every position that `cs` pins to `m` holds `m`. -/
def PinnedLocs (ls : List loc) (cs : List (Option mreg)) : Prop :=
  ∀ (i : Nat) l m, ls[i]? = some l → cs[i]? = some (some m) → l = .R m

def PinnedRegs (rs : List mreg) (cs : List (Option mreg)) : Prop :=
  ∀ (i : Nat) r m, rs[i]? = some r → cs[i]? = some (some m) → r = m

/-- (E1–E3) An emitted builtin `Lbuiltin ef args res` comes from an RTL builtin of `f` with the
same shapes (for `EF_debug`, a sublist of its arguments), with the E2 leaf facts, and holds the
pinned registers of `builtinConstraints ef` at the pinned positions. A single-register result
has its RTL register's class unless it is pinned. -/
def EmittedBuiltinOK (f : RTL.function) (env : RTLtyping.regenv) (ef : external_function)
    (args : List (builtin_arg loc)) (res : builtin_res mreg) : Prop :=
  ∃ rargs rres s pc, PTree.get pc f.fn_code = some (.Ibuiltin ef rargs rres s) ∧
    (∃ rargs', rargs'.Sublist rargs ∧ (isDebug ef = false → rargs' = rargs) ∧
      ArgsMatch (ArgLeaf env ef) rargs' args) ∧
    ResMatch (ResLeaf env) rres res ∧
    (∀ r m, rres = .BR r → res = .BR m →
      machineClass m = registerClass (env r) ∨ some m ∈ (builtinConstraints ef).2) ∧
    PinnedLocs (params_of_builtin_args args) (builtinConstraints ef).1 ∧
    PinnedRegs (params_of_builtin_res res) (builtinConstraints ef).2

theorem ResMatch.br_right {α β : Type} {P : α → β → Prop} {a : builtin_res α} {y : β}
    (h : ResMatch P a (.BR y)) : ∃ x, a = .BR x ∧ P x y := by
  generalize hb : (builtin_res.BR y : builtin_res β) = b at h
  cases h with
  | BR hp => cases hb; exact ⟨_, rfl, hp⟩
  | BR_none => cases hb
  | BR_splitlong => cases hb

/-- A leaf the colouring puts in a register has its class, unless it is a pinned register. -/
theorem tyLeaf_class (cfg : Config.CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (Lv : Liveness) (col : Coloring) (hcol : findColoring cfg ctx X Lv = .ok col)
    (hpin : ∀ m, col.locations[machineIndex m]? = some (.R m))
    {cs : List (Option mreg)} {t : typ} {v : Nat} {m : mreg}
    (h : TyLeaf X.variables cs t v) (hl : col.locations[v]? = some (.R m)) :
    machineClass m = registerClass t ∨ some m ∈ cs := by
  rcases h with ⟨m', hm', rfl⟩ | ⟨x, hx, hc⟩
  · rw [hpin m'] at hl; cases hl; exact .inr hm'
  · left
    have hvx : variableInfo X v = x := by unfold variableInfo; rw [hx]; rfl
    rw [← hc]
    unfold spillClass
    split
    · rename_i m' hm'
      have h2 := findColoring_fixed cfg ctx X Lv col hcol v (.R m') (by rw [hvx]; exact hm')
      rw [hl] at h2; cases h2; rfl
    · rename_i hnot
      cases hf : x.fixed with
      | none =>
          have := LTLReady.findColoring_classRespecting cfg ctx X Lv col hcol v m
            (Array.getElem?_eq_some_iff.mp hx).1 (by rw [hvx]; exact hf)
            (by unfold ColoringSound.locOf; rw [hl]; rfl)
          rw [hvx] at this; exact this
      | some l =>
          have h2 := findColoring_fixed cfg ctx X Lv col hcol v l (by rw [hvx]; exact hf)
          rw [hl] at h2; cases h2
          exact absurd hf (hnot m)

theorem emitInstruction_builtinOK (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (f : RTL.function) (env : RTLtyping.regenv) (X : XFunction) (Lv : Liveness)
    (col : Coloring) (hcolor : findColoring cfg ctx X Lv = .ok col)
    (hloc : ∀ v sl o t, col.locations[v]? = some (.S sl o t) →
      Provenance.NotStack (variableInfo X v) → sl = .Local)
    (hpin : ∀ m, col.locations[machineIndex m]? = some (.R m))
    (x : XInstruction)
    (hx : XB f (fun v => Provenance.NotStack (variableInfo X v)) (TK env X.variables) x)
    (hreq : ∀ v ∈ requiresRegister x, ∃ m, col.locations[v]? = some (.R m))
    (n : Nat) {code n'} (h : emitInstruction col x n = .ok (code, n')) :
    ∀ i ∈ code, (∀ l ∈ emittedLocations i, l ≠ .R FP0) →
      ∀ ef a r, i = .Lbuiltin ef a r → EmittedBuiltinOK f env ef a r := by
  by_cases hb : ∃ ef xa xr, x = .builtin ef xa xr
  · obtain ⟨ef, xa, xr, rfl⟩ := hb
    obtain ⟨la, lr, rfl, hA, hR⟩ := emitInstruction_builtin col ef xa xr n h
    intro i hi hF ef' a r he
    simp only [List.mem_singleton] at hi
    subst hi
    cases he
    simp only [emittedLocations, List.mem_append, List.mem_map] at hF
    obtain ⟨ra, rr, s, pc, hpc, ⟨ra', hs, hd, hm⟩, hres, hK, hc1, hc2, hG⟩ := hx ef xa xr rfl
    have hA' := (hA.leaves_left (Q := fun v => Provenance.NotStack (variableInfo X v) ∧
      (isAnnotOrDebug ef = false → ∃ m, col.locations[v]? = some (.R m)))
      fun v hv => ⟨hG v (List.mem_append_left _ hv), fun hn => hreq v (by
        rw [requiresRegister_builtin hn]; exact List.mem_append_left _ hv)⟩).leaves
      (Q := fun l => l ≠ .R FP0) fun l hl => hF l (.inl hl)
    have hR' := hR.leaves (Q := fun m => m ≠ FP0) fun m hm e =>
      hF (.R m) (.inr ⟨m, hm, rfl⟩) (by rw [e])
    refine ⟨ra, rr, s, pc, hpc, ⟨ra', hs, hd, (hm.trans hA').imp ?_⟩,
      (hres.trans hR').imp fun _ m ⟨_, _, _, hne⟩ => ⟨hne, subtype_mreg _ _⟩, ?_, ?_, ?_⟩
    · rintro r l ⟨v, hk, ⟨⟨hns, hreg⟩, hcol⟩, hne⟩
      refine ⟨hne, fun sl o t he => ?_, fun hn => ?_, fun m _ => subtype_mreg _ _,
        fun m he => ?_⟩
      · subst he; exact hloc v sl o t hcol hns
      · obtain ⟨m, hm⟩ := hreg hn
        rw [hm] at hcol; cases hcol; exact ⟨m, rfl⟩
      · subst he; exact tyLeaf_class cfg ctx X Lv col hcolor hpin hk hcol
    · intro r m hr hm
      subst hr hm
      obtain ⟨v, rfl, hcol⟩ := ResMatch.br_right hR
      exact tyLeaf_class cfg ctx X Lv col hcolor hpin (hK r v rfl rfl) hcol
    · intro i l m hl hc
      obtain ⟨v, hv, hcol⟩ := hA.params.get i l hl
      rw [hc1 i v m hv hc, hpin m] at hcol
      cases hcol; rfl
    · intro i r m hr hc
      obtain ⟨v, hv, hcol⟩ := hR.params.get i r hr
      rw [hc2 i v m hv hc, hpin m] at hcol
      cases hcol; rfl
  · intro i hi _ ef a r he
    exact absurd he (emitInstruction_no_builtin col x n h
      (fun ef a r he => hb ⟨ef, a, r, he⟩) i hi ef a r)

/-! ## The whole allocator -/

/-- A stack location outside `Local`. -/
def NonLocal (l : loc) : Prop := ∃ sl o t, l = .S sl o t ∧ sl ≠ .Local

/-- No variable that is not fixed to a stack slot is coloured with a non-`Local` slot. -/
theorem findColoring_local (cfg : Config.CompilerConfig) (ctx : AllocationContext) (X : XFunction)
    (L : Liveness) (col : Coloring) (h : findColoring cfg ctx X L = .ok col) :
    ∀ v sl o t, col.locations[v]? = some (.S sl o t) → Provenance.NotStack (variableInfo X v) →
      sl = .Local := by
  intro v sl o t hcol hns
  by_cases hsl : sl = .Local
  · exact hsl
  exfalso
  refine findColoring_goodB (B := NonLocal) cfg ctx X L col h ?_ ?_ ?_ v _ hcol ?_ ⟨sl, o, t, rfl, hsl⟩
  · intro x hx l hl ⟨sl', o', t', he, _⟩
    subst he
    simp [registerNode, hl] at hx
  · rintro r ⟨_, _, _, he, _⟩; cases he
  · rintro o' t' ⟨_, _, _, he, hne⟩; cases he; exact hne rfl
  · rintro l hl ⟨sl', o', t', rfl, _⟩
    exact hns sl' o' t' hl

theorem notStack_ext {V V' : Array Variable} (hV : XTLFixed.Ext V V') {v : Nat}
    (h : Gt (fun v => Provenance.NotStack (V[v]?.getD { type := .Tint })) V.size v) :
    Provenance.NotStack (V'[v]?.getD { type := .Tint }) := by
  by_cases hv : v < V.size
  · rw [hV.2.1 v hv]
    rcases h with h | h
    · exact h
    · omega
  · cases hx : V'[v]? with
    | none => intro sl d t he; cases he
    | some x =>
        have := hV.2.2 v x (by omega) hx
        intro sl d t he
        simp only [Option.getD_some] at he
        rw [this] at he; cases he

/-- **Builtins of the allocated function** (completeness plan E1–E3): every `Lbuiltin` that a
successful `allocate` emits satisfies `EmittedBuiltinOK` relative to the RTL source and its
register typing `env`. -/
theorem allocate_builtins (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (f : RTL.function) {tf : LTL.function} {stats : AllocationStats}
    (h : allocate cfg ctx f = .ok (tf, stats)) (env : RTLtyping.regenv)
    (henv : RTLtyping.type_function cfg f = .OK env) :
    ∀ pc (L : List LTL.instruction), PTree.get pc tf.fn_code = some L →
      ∀ ef args res, LTL.instruction.Lbuiltin ef args res ∈ L →
        EmittedBuiltinOK f env ef args res := by
  have hF := allocate_noFP0 cfg ctx f h
  have key : ∀ X0 types lv, (∃ t, RTLtyping.type_function cfg f = .OK t ∧
        (pure t : Except String RTLtyping.regenv) = .ok types) →
      buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 lv).1 (eliminateDeadCode X0 lv).2 0 ∅ =
        .ok (tf, stats) → ∀ pc (L : List LTL.instruction), PTree.get pc tf.fn_code = some L →
      ∀ i ∈ L, (∀ l ∈ emittedLocations i, l ≠ .R FP0) →
        ∀ ef a r, i = .Lbuiltin ef a r → EmittedBuiltinOK f env ef a r := by
    intro X0 types lv hty hb hr
    obtain ⟨t, hty, ht⟩ := hty
    simp only [pure, Except.pure, Except.ok.injEq] at ht
    subst ht
    rw [henv] at hty
    cases hty
    generalize ho : (eliminateDeadCode X0 lv).1 = original at hr
    have hvars : original.variables = X0.variables := by rw [← ho]; rfl
    have hvi : ∀ v, variableInfo original v = variableInfo X0 v := fun v => by
      unfold variableInfo; rw [hvars]
    -- Fixed machine registers.
    have hfv : XTLFixed.FixedV original.variables := by
      rw [hvars]; exact XTLFixed.buildXTL_binv hb
    have hfix : ∀ X, (X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n)) →
        ∀ m, (variableInfo X (machineIndex m)).fixed = some (.R m) := by
      intro X hX m
      have hX' : XTLFixed.FixedV X.variables := by
        rcases hX with rfl | ⟨sp, rd, n, hs⟩
        · exact hfv
        · exact hfv.ext (XTLFixed.insertSpills_ext hs)
      exact XTLFixed.variableInfo_of_fixedAt (hX'.2 m).2
    -- Builtins of the spill-free original.
    let G0 : Nat → Prop := fun v => Provenance.NotStack (variableInfo original v)
    let K0 := TK env original.variables
    have hxb0 : ∀ b ∈ original.blocks.toList, ∀ x ∈ b.instructions, XB f G0 K0 x := by
      rw [← ho]
      refine eliminateDeadCode_preserves X0 lv (XB f G0 K0) ?_ ?_
      · intro x after hx y hy
        exact eliminateInstruction_xb X0 f G0 K0 x after hx y hy
      · intro b hb' x hx
        exact (buildXTL_xb cfg f _ hb b hb' x hx).mono (fun v hv => by
          show Provenance.NotStack (variableInfo original v); rw [hvi]; exact hv)
          fun cs r v h => by show TK env original.variables cs r v; rw [hvars]; exact h
    have hready : Provenance.SpillReady original := by
      rw [← ho]
      have hwt := RTLtyping.type_function_correct cfg f _ henv
      exact eliminateDeadCode_spillReady X0 lv (Outcome.of_ok (buildXTL_spec cfg f _ hwt) hb).2.2.2.1
    have hin : ∀ b ∈ original.blocks.toList, ∀ x ∈ b.instructions,
        SpillIn f env G0 original.variables x :=
      fun b hb' x hx => ⟨hxb0 b hb' x hx, fun o args r he ht =>
        ⟨((hready b hb' x hx).2 o args r he ht).2, ((hready b hb' x hx).2 o args r he ht).1⟩⟩
    -- The final round.
    obtain ⟨X, Lv, col, needed, rr, hX, hcol, hneed, hempty, hem⟩ :=
      allocationRounds_final cfg ctx original _ hfix 0 ∅ (fun _ _ _ h => by cases h) hr
    let GX : Nat → Prop := fun v => Provenance.NotStack (variableInfo X v)
    have hxb : ∀ b ∈ X.blocks.toList, ∀ x ∈ b.instructions, XB f GX (TK env X.variables) x := by
      rcases hX with rfl | ⟨sp, rd, n, hs, hspR⟩
      · exact hxb0
      · intro b hb' x hx
        exact (insertSpills_xb f env G0 original sp rd hs
          (hspR.machine (hfix original (.inl rfl))) hspR hin b hb' x hx).mono
          (fun v hv => notStack_ext (XTLFixed.insertSpills_ext hs) hv) fun _ _ _ h => h
    have hX' : X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n) := by
      rcases hX with hX | ⟨sp, rd, n, hs, _⟩
      · exact .inl hX
      · exact .inr ⟨sp, rd, n, hs⟩
    have hpin : ∀ m, col.locations[machineIndex m]? = some (.R m) := fun m =>
      findColoring_fixed cfg ctx X Lv col hcol _ _ (hfix X hX' m)
    refine EmissionLocations.emitLTL_forall X col
      (fun x => XB f GX (TK env X.variables) x ∧ ∀ v ∈ requiresRegister x, ∃ m, col.locations[v]? = some (.R m))
      (fun i => (∀ l ∈ emittedLocations i, l ≠ .R FP0) →
        ∀ ef a r, i = .Lbuiltin ef a r → EmittedBuiltinOK f env ef a r) ?_ ?_ hem
    · intro x n code n' ⟨hx, hreq⟩ he
      exact emitInstruction_builtinOK cfg ctx f env X Lv col hcol
        (findColoring_local cfg ctx X Lv col hcol) hpin
        x hx hreq n he
    · intro b hb' x hx
      exact ⟨hxb b hb' x hx, neededSpills_register X col needed hneed hempty b hb' x hx⟩
  intro pc L hL ef args res hi
  unfold allocate at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | contradiction
    | exact key _ _ _ ⟨_, by assumption, by assumption⟩ (by assumption) h pc L hL _ hi
        (hF pc L hL _ hi) ef args res rfl

end CompCert4Lean.Allocator.Complete.BuiltinFacts
