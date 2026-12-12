import CompCert4Lean.Allocator.ShapeWebsProof
import CompCert4Lean.Allocator.OperandChains
import CompCert4Lean.Allocator.SpillReuseTrace

set_option autoImplicit false

/-!
# Operand chains before spilling (proof of `OperandChains.ElimOperands`)

Work in progress.

## Range-map roots are labelled with their key
-/

namespace CompCert4Lean.Allocator.ElimOperandsProof

open CompCert4Lean.Allocator BudgetAnnotation XTLFixed
open CompCert4Lean.Backend CompCert4Lean.Backend.Registers

section ForIn

variable {α β : Type} (f : α → β → Except String (ForInStep β)) (P : α → β → Prop)

theorem forIn_keep (hy : ∀ v s st, f v s = .ok st → ∃ s', st = .yield s')
    (hkeep : ∀ v w s s', P w s → f v s = .ok (.yield s') → P w s') (w : α) :
    ∀ (l : List α) (s o : β), P w s → forIn l s f = .ok o → P w o
  | [], s, o, h, ho => by simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at ho; exact ho ▸ h
  | v :: l, s, o, h, ho => by
      rw [List.forIn_cons] at ho
      cases hf : f v s with
      | error e => rw [hf] at ho; cases ho
      | ok st =>
          obtain ⟨s', rfl⟩ := hy v s st hf
          rw [hf] at ho
          exact forIn_keep hy hkeep w l s' o (hkeep v w s s' h hf) ho

theorem forIn_all (hy : ∀ v s st, f v s = .ok st → ∃ s', st = .yield s')
    (hset : ∀ v s s', f v s = .ok (.yield s') → P v s')
    (hkeep : ∀ v w s s', P w s → f v s = .ok (.yield s') → P w s') :
    ∀ (l : List α) (s o : β), forIn l s f = .ok o → ∀ v ∈ l, P v o
  | [], _, _, _, v, hv => nomatch hv
  | v :: l, s, o, ho, w, hw => by
      rw [List.forIn_cons] at ho
      cases hf : f v s with
      | error e => rw [hf] at ho; cases ho
      | ok st =>
          obtain ⟨s', rfl⟩ := hy v s st hf
          rw [hf] at ho
          rcases List.mem_cons.1 hw with rfl | hw
          · exact forIn_keep f P hy hkeep w l s' o (hset w s s' hf) ho
          · exact forIn_all hy hset hkeep l s' o ho w hw

end ForIn

/-- The label of `r` is not empty (when `r` is in range). -/
def Labelled (origin : Array (List Nat)) (r : Nat) : Prop := ∀ l, origin[r]? = some l → l ≠ []

theorem labelled_set {origin : Array (List Nat)} {r r' : Nat} {l' : List Nat} (hl' : l' ≠ [])
    (h : r = r' ∨ Labelled origin r) : Labelled (origin.set! r' l') r := by
  intro l hl
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl
  by_cases hr : r' = r
  · simp only [hr, ite_true] at hl
    by_cases hb : r < origin.size
    · simp only [hb, ite_true, Option.some.injEq] at hl; exact hl ▸ hl'
    · simp [hb] at hl
  · simp only [hr, ite_false] at hl
    rcases h with rfl | h
    · exact absurd rfl hr
    · exact h l hl

/-- One step of the inner `rangeOrigins` loop. -/
def InnerStep (root key : Nat) (s s' : Array (List Nat)) : Prop :=
  (s[root]? = some [] ∧ s' = s.set! root [key]) ∨ (s[root]? ≠ some [] ∧ s' = s)

theorem innerStep_keep {root key r : Nat} {s s' : Array (List Nat)} (h : InnerStep root key s s')
    (hr : Labelled s r) : Labelled s' r := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact labelled_set (List.cons_ne_nil _ _) (.inr hr)
  · exact hr

theorem innerStep_set {root key : Nat} {s s' : Array (List Nat)} (h : InnerStep root key s s') :
    Labelled s' root := by
  rcases h with ⟨_, rfl⟩ | ⟨hne, rfl⟩
  · exact labelled_set (List.cons_ne_nil _ _) (.inl rfl)
  · intro l hl hnil; subst hnil; exact hne hl

theorem inner_loop {g : Nat → Nat}
    {f : Nat × Nat → Array (List Nat) → Except String (ForInStep (Array (List Nat)))}
    (hstep : ∀ x s st, f x s = .ok st → ∃ s', st = .yield s' ∧ InnerStep (g x.2) x.1 s s')
    (l : List (Nat × Nat)) (s o : Array (List Nat)) (ho : forIn l s f = .ok o) :
    (∀ r, Labelled s r → Labelled o r) ∧ ∀ x ∈ l, Labelled o (g x.2) := by
  have hy : ∀ x s st, f x s = .ok st → ∃ s', st = .yield s' := fun x s st h =>
    let ⟨s', h1, _⟩ := hstep x s st h; ⟨s', h1⟩
  refine ⟨fun r hr => forIn_keep f (fun _ s => Labelled s r) hy ?_ (0, 0) l s o hr ho,
    forIn_all f (fun x s => Labelled s (g x.2)) hy ?_ ?_ l s o ho⟩
  · intro v _ s s' h hf
    obtain ⟨_, he, hs⟩ := hstep v s _ hf
    cases he; exact innerStep_keep hs h
  · intro v s s' hf
    obtain ⟨_, he, hs⟩ := hstep v s _ hf
    cases he; exact innerStep_set hs
  · intro v w s s' h hf
    obtain ⟨_, he, hs⟩ := hstep v s _ hf
    cases he; exact innerStep_keep hs h

theorem outer_loop {g : Nat → Nat}
    {f : IndexMap → Array (List Nat) → Except String (ForInStep (Array (List Nat)))}
    (hout : ∀ m s st, f m s = .ok st → ∃ s', st = .yield s' ∧
      (∀ r, Labelled s r → Labelled s' r) ∧
      ∀ (key index : Nat), m[key]? = some index → Labelled s' (g index))
    (l : List IndexMap) (s o : Array (List Nat)) (ho : forIn l s f = .ok o) :
    ∀ m ∈ l, ∀ (key index : Nat), m[key]? = some index → Labelled o (g index) := by
  have hy : ∀ x s st, f x s = .ok st → ∃ s', st = .yield s' := fun x s st h =>
    let ⟨s', h1, _⟩ := hout x s st h; ⟨s', h1⟩
  refine forIn_all f (fun m s => ∀ (key index : Nat), m[key]? = some index → Labelled s (g index))
    hy ?_ ?_ l s o ho
  · intro v s s' hf
    obtain ⟨_, he, _, hs⟩ := hout v s _ hf
    cases he; exact hs
  · intro v w s s' h hf key index hk
    obtain ⟨_, he, hs, _⟩ := hout v s _ hf
    cases he; exact hs _ (h key index hk)

/-- **Every key of a range map labels the root of its index.** -/
theorem rangeOrigins_labelled {t : Trace} {origin : Array (List Nat)}
    (hor : rangeOrigins t = .ok origin) :
    ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
    ∀ (key index : Nat), (m : IndexMap)[key]? = some index →
      Labelled origin (rangeRoot t.ranges.parents index) := by
  unfold rangeOrigins at hor
  simp only [bind, Except.bind] at hor
  split at hor
  · cases hor
  rename_i o ho
  simp only [pure, Except.pure, Except.ok.injEq] at hor
  subst hor
  refine outer_loop ?_ _ _ _ ho
  · intro m s st h
    split at h
    · cases h
    rename_i v hv
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨v, rfl, ?_⟩
    refine (inner_loop (g := rangeRoot t.ranges.parents) ?hs _ _ _ hv).elim fun h1 h2 =>
      ⟨h1, fun key index hk => h2 (key, index) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 hk)⟩
    case hs =>
      intro x s st h
      split at h
      · rename_i heq
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm, .inl ⟨heq, rfl⟩⟩
      · rename_i previous heq
        split at h
        · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          exact ⟨_, h.symm, .inr ⟨by rw [heq]; simp, rfl⟩⟩
      · rename_i hn1 hn2
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm, .inr ⟨hn1, rfl⟩⟩


theorem rangeOrigins_size {t : Trace} {origin : Array (List Nat)}
    (ho : rangeOrigins t = .ok origin) : origin.size = t.function.variables.size := by
  let Inv : Array (List Nat) → Prop := fun o => o.size = t.function.variables.size
  have hO : EntryObligation.OkThen Inv (rangeOrigins t) := by
    unfold rangeOrigins
    refine EntryObligation.OkThen.bind (EntryObligation.OkThen.forIn Inv _ _ _ (by simp [Inv])
      fun m hm origin hinv => ?_) fun o ho => EntryObligation.OkThen.pure ho
    refine EntryObligation.OkThen.bind (EntryObligation.OkThen.forIn Inv _ _ _ hinv
      fun p hp' origin hinv => ?_) fun o ho => EntryObligation.OkThen.pure ho
    dsimp only
    split
    · exact EntryObligation.OkThen.pure (by simp [Inv, ForInStep.value] at hinv ⊢; exact hinv)
    · split
      · exact EntryObligation.OkThen.throw
      · exact EntryObligation.OkThen.pure hinv
    · exact EntryObligation.OkThen.pure hinv
  exact hO _ ho

open SpillReuse SpillTraversal LivenessSound EntryPremises TraceConflicts SpillLiveness in
theorem trace_parents_le {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    t.ranges.parents.size ≤ t.function.variables.size := by
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := SpillLiveness.trace_initial h
  have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
  obtain ⟨-, -, hvars1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  obtain ⟨R, P, I, -, -, -, hsplit, -, -, -, -, -, hRV, -⟩ := EntryBlockProof.buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, -, -⟩ := hsplit
  subst hR
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hpsize : t.ranges.parents.size ≤ t.initial.variables.size := hown.sizes ▸ hRV
  have hfin := trace_final h
  rcases hfin.1 with e | ⟨sp, rd, n, hs⟩
  · rw [e, hvars1]; exact hpsize
  · have := (insertSpills_ext hs).1
    rw [hvars1] at this; omega

/-- **Origin conjunct.** A key of an entry map is in the label of its root. -/
theorem origin_key {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} {origin : Array (List Nat)}
    (h : allocateTrace cfg context source = .ok t) (hor : rangeOrigins t = .ok origin)
    {m : IndexMap} (hm : m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList)
    {key index : Nat} (hk : m[key]? = some index) :
    key ∈ (origin[rangeRoot t.ranges.parents index]?.getD []) := by
  have hR : EntryPremises.RangeOf t (rangeRoot t.ranges.parents index) key := ⟨m, hm, index, hk, rfl⟩
  obtain ⟨types, instrs, hs⟩ := RangeOrigins.trace_split h
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hs
  have hlt := SpillReuseTrace.rangeOf_lt ho hg hR
  have hlt' : rangeRoot t.ranges.parents index < origin.size := by
    rw [rangeOrigins_size hor]; exact Nat.lt_of_lt_of_le hlt (trace_parents_le h)
  have hl := Array.getElem?_eq_getElem hlt'
  have hne := rangeOrigins_labelled hor m hm key index hk _ hl
  rcases EntryObligation.origin_sound hor _ _ hl with h0 | ⟨k, hk', hRk⟩
  · exact absurd h0 hne
  · rw [hl, Option.getD_some, hk', EntryObligation.rangeOf_functional h hR hRk]
    exact List.mem_singleton_self _

end CompCert4Lean.Allocator.ElimOperandsProof
