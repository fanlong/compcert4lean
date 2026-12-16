import CompCert4Lean.Allocator.Complete.ShapeWebsProof
import CompCert4Lean.Allocator.Complete.OperandChains
import CompCert4Lean.Allocator.Complete.SpillReuseTrace
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.MoveStep
import CompCert4Lean.Allocator.Complete.DstsNodupProof

set_option autoImplicit false

/-!
# Operand chains before spilling (proof of `OperandChains.ElimOperands`)

`elimOperands` proves `OperandChains.ElimOperands` with no premises:
- `rangeOrigins` labels the root of every range-map entry with its key (`rangeOrigins_labelled`,
  `origin_key`), which gives the origin conjunct;
- `makeBlock` builds every covered or call-like block as moves (constraint moves, or one
  parallel move into distinct fixed locations) into the operands of a core instruction, then
  moves and a branch (`makeBlock_core`); the constraint registers are distinct and range roots
  are neither machine variables, fresh temporaries nor fixed locations (`owner`);
- dead-code elimination keeps the chains of the core instruction's operands (`elim_moves`,
  `elim_PS`), and drops the core instruction only together with its operand pairs
  (`coreShape_goal`).

## Range-map roots are labelled with their key
-/

namespace CompCert4Lean.Allocator.Complete.ElimOperandsProof

open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed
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


/-! ## Move chains and dead-code elimination -/

section Chains

open ShapeKeys OperandChains LivenessSound

/-- The moves `moveList` emits for the pairs `Z`. -/
def movesOf (Z : List (Nat × Nat)) : List XInstruction :=
  Z.filterMap fun (s, d) => if s == d then none else some (.move s d)

theorem moveList_eq {S D : List Nat} {M : List XInstruction} (h : moveList S D = .ok M) :
    S.length = D.length ∧ M = movesOf (S.zip D) := by
  unfold moveList at h
  by_cases hl : S.length = D.length
  · simp only [hl, beq_self_eq_true, ↓reduceIte] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨hl, h.symm⟩
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem movesOf_cons (s d : Nat) (Z : List (Nat × Nat)) :
    movesOf ((s, d) :: Z) = if s = d then movesOf Z else .move s d :: movesOf Z := by
  by_cases h : s = d <;> simp [movesOf, h]

theorem chain_cons (y : XInstruction) (M : List XInstruction) (v : Nat) :
    chain (y :: M) v = flowSrc y (chain M v) := rfl

theorem chain_nil (v : Nat) : chain [] v = v := rfl

theorem chain_append (A B : List XInstruction) (v : Nat) :
    chain (A ++ B) v = chain A (chain B v) := by
  simp [chain, List.foldr_append]

theorem flowSrc_move (s d z : Nat) : flowSrc (.move s d) z = if z = d then s else z := rfl

theorem chain_movesOf_not : ∀ (Z : List (Nat × Nat)) (v : Nat), (∀ p ∈ Z, p.2 ≠ v) →
    chain (movesOf Z) v = v
  | [], _, _ => rfl
  | (s, d) :: Z, v, h => by
      have hq : d ≠ v := h (s, d) List.mem_cons_self
      have ih := chain_movesOf_not Z v fun p hp => h p (List.mem_cons_of_mem _ hp)
      rw [movesOf_cons]
      split
      · exact ih
      · rw [chain_cons, ih, flowSrc_move, if_neg (fun e => hq e.symm)]

/-- **Chains through `moveList`.** If equal destinations have equal sources, and no written
destination is a source, every destination's chain ends at its source. -/
theorem chain_movesOf : ∀ (Z : List (Nat × Nat)),
    (∀ p ∈ Z, ∀ q ∈ Z, p.2 = q.2 → p.1 = q.1) →
    (∀ p ∈ Z, p.1 ≠ p.2 → ∀ q ∈ Z, p.2 ≠ q.1) →
    ∀ p ∈ Z, chain (movesOf Z) p.2 = p.1
  | [], _, _, p, hp => nomatch hp
  | (s, d) :: Z, hA, hB, p, hp => by
      have hA' : ∀ p ∈ Z, ∀ q ∈ Z, p.2 = q.2 → p.1 = q.1 := fun p hp q hq =>
        hA p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
      have hB' : ∀ p ∈ Z, p.1 ≠ p.2 → ∀ q ∈ Z, p.2 ≠ q.1 := fun p hp hne q hq =>
        hB p (List.mem_cons_of_mem _ hp) hne q (List.mem_cons_of_mem _ hq)
      have ih := chain_movesOf Z hA' hB'
      have key : chain (movesOf Z) d = s ∨ chain (movesOf Z) d = d := by
        by_cases hex : ∃ q ∈ Z, q.2 = d
        · obtain ⟨q, hq, hqd⟩ := hex
          have := ih q hq
          rw [hqd] at this
          rw [this]
          exact .inl (hA q (List.mem_cons_of_mem _ hq) (s, d) List.mem_cons_self hqd)
        · exact .inr (chain_movesOf_not Z d fun q hq e => hex ⟨q, hq, e⟩)
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [movesOf_cons]
        dsimp only
        split
        · rename_i hsd
          rcases key with h | h
          · exact h
          · rw [h, hsd]
        · rw [chain_cons, flowSrc_move]
          rcases key with h | h <;> rw [h] <;> simp
      · have h1 := ih p hp
        rw [movesOf_cons]
        split
        · exact h1
        · rename_i hsd
          rw [chain_cons, h1, flowSrc_move]
          have := hB (s, d) List.mem_cons_self hsd p (List.mem_cons_of_mem _ hp)
          rw [if_neg (fun e => this e.symm)]

theorem zip_self : ∀ (l : List Nat) (p : Nat × Nat), p ∈ l.zip l → p.2 = p.1
  | [], _, h => nomatch h
  | a :: l, p, h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact zip_self l p h

/-- The code of a parallel move (`parallel`, or its dead-code elimination). -/
def PS (S D : List Nat) (c : List XInstruction) : Prop :=
  (c = [] ∧ S = D) ∨ (∃ s d, c = [.move s d] ∧ S = [s] ∧ D = [d]) ∨
    ∃ it ft, c = [.parmove S D it ft] ∧ S.length = D.length

theorem chain_PS {S D : List Nat} {c : List XInstruction} (h : PS S D c) (hD : D.Nodup) :
    (∀ p ∈ S.zip D, chain c p.2 = p.1) ∧ ∀ v, v ∉ D → chain c v = v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl, rfl⟩ | ⟨it, ft, rfl, hl⟩
  · exact ⟨fun p hp => zip_self S p hp, fun v _ => rfl⟩
  · refine ⟨fun p hp => ?_, fun v hv => ?_⟩
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      simp [chain_cons, chain_nil, flowSrc_move]
    · simp only [List.mem_singleton] at hv
      simp [chain_cons, chain_nil, flowSrc_move, hv]
  · refine ⟨fun p hp => ?_, fun v hv => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [List.length_zip] at hj
      have hj1 : j < S.length := by omega
      have hj2 : j < D.length := by omega
      simp only [List.getElem_zip]
      obtain ⟨j', hj', hf, hd⟩ := MoveStep.findIdx_mem (List.getElem_mem hj2 : D[j] ∈ D)
      have : j' = j := (List.Nodup.getElem_inj hD).1 hd
      subst this
      simp only [chain_cons, chain_nil, flowSrc, hf]
      rw [List.getElem?_eq_getElem hj1]; rfl
    · simp only [chain_cons, chain_nil, flowSrc, MoveStep.findIdx_not_mem hv]

theorem eliminateBlock_nil (f : XFunction) (A : IndexSet) : eliminateBlock f [] A = [] := rfl

theorem eliminateBlock_single (f : XFunction) (y : XInstruction) (A : IndexSet) :
    eliminateBlock f [y] A = eliminateInstruction f y A := by
  rw [SlotShape.eliminateBlock_cons, eliminateBlock_nil, List.append_nil]; rfl

theorem eliminateBlock_append (f : XFunction) (A : IndexSet) :
    ∀ (P Q : List XInstruction), eliminateBlock f (P ++ Q) A =
      eliminateBlock f P (Q.foldr (liveBefore f) A) ++ eliminateBlock f Q A
  | [], Q => rfl
  | y :: P, Q => by
      rw [List.cons_append, SlotShape.eliminateBlock_cons, SlotShape.eliminateBlock_cons,
        eliminateBlock_append f A P Q, List.foldr_append, List.append_assoc]

/-- Dead-code elimination keeps a parallel move whose destinations are all live. -/
theorem elim_PS (f : XFunction) {S D : List Nat} {c : List XInstruction} (h : PS S D c)
    (L : IndexSet) (hL : ∀ d ∈ D, d ∈ L) : PS S D (eliminateBlock f c L) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl, rfl⟩ | ⟨it, ft, rfl, hl⟩
  · exact .inl ⟨rfl, rfl⟩
  · rw [eliminateBlock_single]
    have : L.contains d = true := contains_iff.2 (hL d (List.mem_singleton_self _))
    simp only [eliminateInstruction, this, Bool.true_or, ↓reduceIte]
    exact .inr (.inl ⟨s, d, rfl, rfl, rfl⟩)
  · rw [eliminateBlock_single]
    unfold eliminateInstruction
    dsimp only
    generalize hp : List.filter _ (S.zip D) = pairs
    have hpz : pairs = S.zip D := by
      rw [← hp]
      apply List.filter_eq_self.2
      intro q hq
      have := hL q.2 (List.of_mem_zip hq).2
      simp [contains_iff.2 this]
    subst hpz
    split
    · rename_i heq
      have h1 := congrArg List.length heq
      simp only [List.length_zip, List.length_nil] at h1
      have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hS; subst hD
      exact .inl ⟨rfl, rfl⟩
    · rename_i s d heq
      cases S with
      | nil => simp at heq
      | cons a S =>
          cases D with
          | nil => simp at heq
          | cons b D =>
              simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at heq
              obtain ⟨⟨rfl, rfl⟩, h2⟩ := heq
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
              have h1 := congrArg List.length h2
              simp only [List.length_zip, List.length_nil] at h1
              have hS : S = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hD : D = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hS; subst hD
              exact .inr (.inl ⟨_, _, rfl, rfl, rfl⟩)
    · refine .inr (.inr ⟨it, ft, ?_, hl⟩)
      rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]

/-- **Dead-code elimination keeps move chains of live variables.** -/
theorem elim_moves (f : XFunction) : ∀ (M : List XInstruction), (∀ y ∈ M, ∃ s d, y = .move s d) →
    ∀ (L : IndexSet) (v : Nat), v ∈ L →
      chain (eliminateBlock f M L) v = chain M v ∧ chain M v ∈ M.foldr (liveBefore f) L
  | [], _, L, v, hv => ⟨rfl, hv⟩
  | y :: M, hM, L, v, hv => by
      obtain ⟨s, d, rfl⟩ := hM y List.mem_cons_self
      obtain ⟨ih1, ih2⟩ := elim_moves f M (fun y hy => hM y (List.mem_cons_of_mem _ hy)) L v hv
      rw [SlotShape.eliminateBlock_cons, chain_append, ih1, chain_cons, List.foldr_cons]
      generalize chain M v = w at ih2
      generalize M.foldr (liveBefore f) L = L1 at ih2
      simp only [eliminateInstruction, liveBefore, flowSrc_move]
      by_cases hc : (L1.contains d || fixedStack f s) = true
      · simp only [hc, ↓reduceIte, chain_cons, chain_nil, flowSrc_move]
        refine ⟨by first | rfl | trivial, ?_⟩
        by_cases hw : w = d
        · simp only [hw, ↓reduceIte]; exact mem_insert'.2 (.inl rfl)
        · simp only [hw, ↓reduceIte]; exact mem_insert'.2 (.inr (mem_erase'.2 ⟨hw, ih2⟩))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, chain_nil]
        have hw : w ≠ d := fun e => by
          subst e; apply hc; simp [contains_iff.2 ih2]
        simp only [hw, ↓reduceIte]
        exact ⟨by first | rfl | trivial, ih2⟩

end Chains


/-! ## Assembling a block -/

section Assembly

open ShapeKeys OperandChains LivenessSound ShapeMatching

theorem elim_mv (f : XFunction) (A : IndexSet) (x : XInstruction) (hx : xtok x = .mv) :
    ∀ y ∈ eliminateInstruction f x A, xtok y = .mv := by
  intro y hy
  cases x with
  | move s d =>
      simp only [eliminateInstruction] at hy
      split at hy
      · simp only [List.mem_singleton] at hy; subst hy; rfl
      · cases hy
  | reload s d => simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; rfl
  | spill s d => simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; rfl
  | parmove ss ds it ft =>
      unfold eliminateInstruction at hy
      dsimp only at hy
      generalize List.filter _ _ = pairs at hy
      split at hy
      · cases hy
      · simp only [List.mem_singleton] at hy; subst hy; rfl
      · simp only [List.mem_singleton] at hy; subst hy; rfl
  | _ => simp [xtok] at hx

theorem elimBlock_mv (f : XFunction) (A : IndexSet) (M : List XInstruction)
    (hM : ∀ y ∈ M, xtok y = .mv) : ∀ y ∈ eliminateBlock f M A, xtok y = .mv := by
  intro y hy
  obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock f A M y hy
  exact elim_mv f A' x (hM x hx) y hy'

theorem elimBlock_tail (f : XFunction) (A : IndexSet) (R : List XInstruction)
    (hR : ∀ y ∈ R, xtok y = .mv ∨ ∃ n, y = .branch n) :
    ∀ y ∈ eliminateBlock f R A, xtok y = .mv ∨ ∃ n, y = .branch n := by
  intro y hy
  obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock f A R y hy
  rcases hR x hx with h | ⟨n, rfl⟩
  · exact .inl (elim_mv f A' x h y hy')
  · simp only [eliminateInstruction, List.mem_singleton] at hy'
    exact .inr ⟨n, hy'⟩

theorem operandPairs_branch (ins : Backend.RTL.instruction) (n : Backend.RTL.node) :
    operandPairs ins (.branch n) = [] := by
  cases ins with
  | Ibuiltin ef _ _ _ => cases ef <;> rfl
  | Ireturn o => cases o <;> rfl
  | _ => rfl

theorem operandPairs_mv (ins : Backend.RTL.instruction) (y : XInstruction) (hy : xtok y = .mv) :
    operandPairs ins y = [] := by
  cases y <;> simp [xtok] at hy <;>
  · cases ins with
    | Ibuiltin ef _ _ _ => cases ef <;> rfl
    | Ireturn o => cases o <;> rfl
    | _ => rfl

theorem split_mv {pre post A B : List XInstruction} {x : XInstruction}
    (h : pre ++ x :: post = A ++ B) (hA : ∀ y ∈ A, xtok y = .mv) (hx : xtok x ≠ .mv) :
    ∃ B1, pre = A ++ B1 ∧ B = B1 ++ x :: post := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · cases a' with
    | nil => exact ⟨[], by simp, by simpa using h2.symm⟩
    | cons y a' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact absurd (hA x (by simp)) hx
  · exact ⟨c', rfl, h2⟩

/-- The goal of `ElimOperands` for the code `c` of one block, reading operands through `U`. -/
def Goal (ins : Backend.RTL.instruction) (U : Backend.Registers.reg → Nat) (c : List XInstruction) :
    Prop :=
  ∀ pre x post, c = pre ++ x :: post → xtok x ≠ .mv → operandPairs ins x ≠ [] →
    (∀ y ∈ pre, xtok y = .mv) ∧ ∀ p ∈ operandPairs ins x, chain pre p.2 = U p.1

theorem assemble (ins : Backend.RTL.instruction) (U : Backend.Registers.reg → Nat) (f : XFunction)
    (A : IndexSet) (M R : List XInstruction) (x0 : XInstruction)
    (hM : ∀ y ∈ M, xtok y = .mv) (hR : ∀ y ∈ R, xtok y = .mv ∨ ∃ n, y = .branch n)
    (hcore : eliminateInstruction f x0 (R.foldr (liveBefore f) A) = [] ∨
      (eliminateInstruction f x0 (R.foldr (liveBefore f) A) = [x0] ∧
        ∀ p ∈ operandPairs ins x0, chain (eliminateBlock f M
          (liveBefore f x0 (R.foldr (liveBefore f) A))) p.2 = U p.1)) :
    Goal ins U (eliminateBlock f (M ++ x0 :: R) A) := by
  intro pre x post h hx hp
  rw [eliminateBlock_append, SlotShape.eliminateBlock_cons, List.foldr_cons] at h
  obtain ⟨B1, rfl, hB⟩ := split_mv h.symm (elimBlock_mv f _ M hM) hx
  have hR' := elimBlock_tail f A R hR
  have hxR : x ∈ eliminateBlock f R A → False := fun hm => by
    rcases hR' x hm with h1 | ⟨n, rfl⟩
    · exact hx h1
    · exact hp (operandPairs_branch ins n)
  rcases hcore with he | ⟨he, hch⟩
  · rw [he, List.nil_append] at hB
    exact (hxR (by rw [hB]; simp)).elim
  · rw [he, List.singleton_append] at hB
    cases B1 with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hB
        obtain ⟨rfl, -⟩ := hB
        exact ⟨by simpa using elimBlock_mv f _ M hM, by simpa using hch⟩
    | cons b B1 =>
        simp only [List.cons_append, List.cons.injEq] at hB
        exact (hxR (by rw [hB.2]; simp)).elim

/-- The core instruction is a debug annotation. -/
def IsDebug : XInstruction → Prop
  | .builtin (.EF_debug ..) _ _ => True
  | _ => False

theorem elim_core (f : XFunction) (L : IndexSet) (x0 : XInstruction) (hx : xtok x0 ≠ .mv)
    (hd : ¬ IsDebug x0) :
    eliminateInstruction f x0 L = [] ∨ (eliminateInstruction f x0 L = [x0] ∧
      ∀ v ∈ instructionUses x0, v ∈ liveBefore f x0 L) := by
  cases x0 with
  | move | reload | spill | parmove => exact absurd rfl hx
  | op o args d =>
      simp only [eliminateInstruction, liveBefore, instructionUses]
      by_cases hc : L.contains d = true
      · simp only [hc, ↓reduceIte]
        exact .inr ⟨by first | rfl | trivial, fun v hv => (mem_addUses _ _ _).2 (.inr hv)⟩
      · simp [hc]
  | load ch ad args d =>
      simp only [eliminateInstruction, liveBefore, instructionUses]
      by_cases hc : L.contains d = true
      · simp only [hc, ↓reduceIte]
        exact .inr ⟨by first | rfl | trivial, fun v hv => (mem_addUses _ _ _).2 (.inr hv)⟩
      · simp [hc]
  | store ch ad args src =>
      refine .inr ⟨rfl, fun v hv => ?_⟩
      simp only [instructionUses, List.mem_cons] at hv
      simp only [liveBefore]
      rcases hv with rfl | hv
      · exact (mem_addUses _ _ _).2 (.inl (mem_insert'.2 (.inl rfl)))
      · exact (mem_addUses _ _ _).2 (.inr hv)
  | call sg tg args res =>
      exact .inr ⟨rfl, fun v hv => (mem_addUses _ _ _).2 (.inr hv)⟩
  | tailcall sg tg args =>
      exact .inr ⟨rfl, fun v hv => (mem_setOfList _ _).2 hv⟩
  | builtin ef args res =>
      cases ef
      case EF_debug => exact absurd trivial hd
      all_goals exact .inr ⟨rfl, fun v hv => (mem_addUses _ _ _).2 (.inr hv)⟩
  | branch n => exact .inr ⟨rfl, fun v hv => by simp [instructionUses] at hv⟩
  | cond c args t e => exact .inr ⟨rfl, fun v hv => (mem_addUses _ _ _).2 (.inr hv)⟩
  | jumptable a ts =>
      refine .inr ⟨rfl, fun v hv => ?_⟩
      simp only [instructionUses, List.mem_singleton] at hv
      subst hv; exact mem_insert'.2 (.inl rfl)
  | ret args => exact .inr ⟨rfl, fun v hv => (mem_setOfList _ _).2 hv⟩

/-- The shape of a block built for a covered or call-like RTL instruction: moves `M` into the
operands of a core instruction `x0`, then moves and a branch. -/
def CoreShape (ins : Backend.RTL.instruction) (U : Backend.Registers.reg → Nat)
    (code : List XInstruction) : Prop :=
  ∃ M x0 R, code = M ++ x0 :: R ∧ xtok x0 ≠ .mv ∧ ¬ IsDebug x0 ∧
    (∀ y ∈ R, xtok y = .mv ∨ ∃ n, y = .branch n) ∧
    (∀ p ∈ operandPairs ins x0, p.2 ∈ instructionUses x0) ∧
    (((∀ y ∈ M, ∃ s d, y = .move s d) ∧ ∀ p ∈ operandPairs ins x0, chain M p.2 = U p.1) ∨
      ∃ S D, PS S D M ∧ D.Nodup ∧ (∀ d ∈ D, d ∈ instructionUses x0) ∧
        ∀ p ∈ operandPairs ins x0, (U p.1, p.2) ∈ S.zip D ∨ (p.2 ∉ D ∧ p.2 = U p.1))

theorem coreShape_goal {ins : Backend.RTL.instruction} {U : Backend.Registers.reg → Nat}
    {code : List XInstruction} (h : CoreShape ins U code) (f : XFunction) (A : IndexSet) :
    Goal ins U (eliminateBlock f code A) := by
  obtain ⟨M, x0, R, rfl, hx, hd, hR, hu, hM⟩ := h
  have hMmv : ∀ y ∈ M, xtok y = .mv := by
    rcases hM with ⟨hm, -⟩ | ⟨S, D, hps, -, -, -⟩
    · intro y hy; obtain ⟨s, d, rfl⟩ := hm y hy; rfl
    · rcases hps with ⟨rfl, -⟩ | ⟨s, d, rfl, -⟩ | ⟨it, ft, rfl, -⟩ <;> intro y hy <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hy <;> subst hy <;> rfl
  refine assemble ins U f A M R x0 hMmv hR ?_
  rcases elim_core f (R.foldr (liveBefore f) A) x0 hx hd with he | ⟨he, hlive⟩
  · exact .inl he
  refine .inr ⟨he, fun p hp => ?_⟩
  have hpL := hlive p.2 (hu p hp)
  rcases hM with ⟨hm, hch⟩ | ⟨S, D, hps, hnd, hD, hpairs⟩
  · rw [(elim_moves f M hm _ p.2 hpL).1]; exact hch p hp
  · have hps' := elim_PS f hps _ fun d hd => hlive d (hD d hd)
    obtain ⟨h1, h2⟩ := chain_PS hps' hnd
    rcases hpairs p hp with hz | ⟨hn, he⟩
    · exact h1 _ hz
    · rw [h2 _ hn]; exact he

end Assembly


/-! ## Constraint moves -/

section Constraints

open X86.Machregs

/-- The machine variables a constraint list names. -/
def mis (cs : List (Option mreg)) : List Nat := (cs.filterMap id).map machineIndex

theorem mis_none (cs : List (Option mreg)) : mis (none :: cs) = mis cs := by simp [mis]

theorem mis_some (m : mreg) (cs : List (Option mreg)) :
    mis (some m :: cs) = machineIndex m :: mis cs := by simp [mis]

theorem mis_tail_sub (cs : List (Option mreg)) : (mis cs.tail).Sublist (mis cs) := by
  cases cs with
  | nil => exact List.Sublist.refl _
  | cons c cs =>
      cases c with
      | none => rw [mis_none]; exact List.Sublist.refl _
      | some m => rw [mis_some]; exact List.sublist_cons_self _ _

theorem constrain_class : ∀ (vs : List Nat) (cs : List (Option mreg)) (q : Nat × Nat),
    q ∈ vs.zip (constrainRegisters vs cs) → q.2 = q.1 ∨ q.2 ∈ mis cs
  | [], _, _, h => by simp [constrainRegisters] at h
  | v :: vs, [], q, h => by
      simp only [constrainRegisters] at h
      exact .inl (zip_self _ q h)
  | v :: vs, c :: cs, q, h => by
      simp only [constrainRegisters, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · cases c with
        | none => exact .inl rfl
        | some m => exact .inr (by rw [mis_some]; exact List.mem_cons_self)
      · rcases constrain_class vs cs q h with h | h
        · exact .inl h
        · refine .inr ?_
          cases c with
          | none => rw [mis_none]; exact h
          | some m => rw [mis_some]; exact List.mem_cons_of_mem _ h

theorem constrain_nil (vs : List Nat) : constrainRegisters vs [] = vs := by
  cases vs <;> rfl

theorem constrain_tail (vs : List Nat) (cs : List (Option mreg)) :
    (constrainRegisters vs cs).tail = constrainRegisters vs.tail cs.tail := by
  cases vs with
  | nil => simp [constrainRegisters]
  | cons v vs =>
      cases cs with
      | nil => simp [constrainRegisters, constrain_nil]
      | cons c cs => simp [constrainRegisters]

theorem constrain_A : ∀ (vs : List Nat) (cs : List (Option mreg)), (∀ v ∈ vs, v ∉ mis cs) →
    (mis cs).Nodup → ∀ p ∈ vs.zip (constrainRegisters vs cs),
      ∀ q ∈ vs.zip (constrainRegisters vs cs), p.2 = q.2 → p.1 = q.1
  | [], _, _, _, p, hp, _, _, _ => by simp [constrainRegisters] at hp
  | v :: vs, [], _, _, p, hp, q, hq, he => by
      simp only [constrainRegisters] at hp hq
      rw [← zip_self _ p hp, ← zip_self _ q hq]; exact he
  | v :: vs, c :: cs, hr, hnd, p, hp, q, hq, he => by
      have hr' : ∀ v ∈ vs, v ∉ mis cs := fun x hx hm => hr x (List.mem_cons_of_mem _ hx) (by
        cases c with
        | none => rw [mis_none]; exact hm
        | some m => rw [mis_some]; exact List.mem_cons_of_mem _ hm)
      have hnd' : (mis cs).Nodup := by
        cases c with
        | none => rw [mis_none] at hnd; exact hnd
        | some m => rw [mis_some] at hnd; exact (List.nodup_cons.1 hnd).2
      -- the head pair against a tail pair
      have head : ∀ q ∈ vs.zip (constrainRegisters vs cs),
          q.2 = (c.map machineIndex |>.getD v) → q.1 = v := by
        intro q hq hqe
        have hq1 : q.1 ∈ vs := (List.of_mem_zip hq).1
        rcases constrain_class vs cs q hq with h | h
        · cases c with
          | none => simp only [Option.map_none, Option.getD_none] at hqe; rw [← h, hqe]
          | some m =>
              simp only [Option.map_some, Option.getD_some] at hqe
              exact absurd (by rw [mis_some, ← hqe, h]; exact List.mem_cons_self)
                (hr q.1 (List.mem_cons_of_mem _ hq1))
        · cases c with
          | none =>
              simp only [Option.map_none, Option.getD_none] at hqe
              rw [hqe] at h
              exact absurd (by rw [mis_none]; exact h) (hr v List.mem_cons_self)
          | some m =>
              simp only [Option.map_some, Option.getD_some] at hqe
              rw [hqe] at h
              rw [mis_some] at hnd
              exact absurd h (List.nodup_cons.1 hnd).1
      simp only [constrainRegisters, List.zip_cons_cons, List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact (head q hq he.symm).symm
      · exact head p hp he
      · exact constrain_A vs cs hr' hnd' p hp q hq he

theorem constrain_B (vs : List Nat) (cs : List (Option mreg)) (hr : ∀ v ∈ vs, v ∉ mis cs) :
    ∀ p ∈ vs.zip (constrainRegisters vs cs), p.1 ≠ p.2 →
      ∀ q ∈ vs.zip (constrainRegisters vs cs), p.2 ≠ q.1 := by
  intro p hp hne q hq he
  rcases constrain_class vs cs p hp with h | h
  · exact hne h.symm
  · exact hr q.1 (List.of_mem_zip hq).1 (he ▸ h)

/-- The same with a fresh temporary `t` in place of the first operand. -/
theorem constrainT_AB (vs : List Nat) (cs : List (Option mreg)) (t : Nat)
    (hr : ∀ v ∈ vs, v ∉ mis cs) (hnd : (mis cs).Nodup) (ht : ∀ v ∈ vs, v ≠ t)
    (hmt : t ∉ mis cs) :
    (∀ p ∈ vs.zip (t :: (constrainRegisters vs cs).tail),
      ∀ q ∈ vs.zip (t :: (constrainRegisters vs cs).tail), p.2 = q.2 → p.1 = q.1) ∧
    (∀ p ∈ vs.zip (t :: (constrainRegisters vs cs).tail), p.1 ≠ p.2 →
      ∀ q ∈ vs.zip (t :: (constrainRegisters vs cs).tail), p.2 ≠ q.1) := by
  cases vs with
  | nil => simp
  | cons v vs =>
      rw [constrain_tail]
      simp only [List.tail_cons, List.zip_cons_cons]
      have hsub := mis_tail_sub cs
      have hr' : ∀ x ∈ vs, x ∉ mis cs.tail := fun x hx hm =>
        hr x (List.mem_cons_of_mem _ hx) (hsub.subset hm)
      have hnd' : (mis cs.tail).Nodup := hnd.sublist hsub
      have hmt' : t ∉ mis cs.tail := fun hm => hmt (hsub.subset hm)
      have hA := constrain_A vs cs.tail hr' hnd'
      have hB := constrain_B vs cs.tail hr'
      have head : ∀ q ∈ vs.zip (constrainRegisters vs cs.tail), q.2 ≠ t := by
        intro q hq hqt
        rcases constrain_class vs cs.tail q hq with h | h
        · exact ht q.1 (List.mem_cons_of_mem _ (List.of_mem_zip hq).1) (h ▸ hqt)
        · exact hmt' (hqt ▸ h)
      refine ⟨fun p hp q hq he => ?_, fun p hp hne q hq he => ?_⟩
      · simp only [List.mem_cons] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · rfl
        · exact absurd he.symm (head q hq)
        · exact absurd he (head p hp)
        · exact hA p hp q hq he
      · simp only [List.mem_cons] at hp hq
        rcases hp with rfl | hp
        · rcases hq with rfl | hq
          · exact ht _ List.mem_cons_self he.symm
          · exact ht q.1 (List.mem_cons_of_mem _ (List.of_mem_zip hq).1) he.symm
        · rcases constrain_class vs cs.tail p hp with h | h
          · exact hne h.symm
          · rcases hq with rfl | hq
            · exact hr v List.mem_cons_self (hsub.subset (by simpa [he] using h))
            · exact hr' q.1 (List.of_mem_zip hq).1 (he ▸ h)

theorem constrain_append : ∀ (L1 L2 : List Nat) (cs : List (Option mreg)),
    constrainRegisters (L1 ++ L2) cs =
      constrainRegisters L1 cs ++ constrainRegisters L2 (cs.drop L1.length)
  | [], L2, cs => by simp [constrainRegisters]
  | v :: L1, L2, [] => by simp [constrain_nil]
  | v :: L1, L2, c :: cs => by
      simp only [List.cons_append, constrainRegisters, List.length_cons, List.drop_succ_cons,
        constrain_append L1 L2 cs]

theorem params_constrainBuiltinArg : ∀ (a : Common.AST.builtin_arg Nat) (cs : List (Option mreg)),
    Common.AST.params_of_builtin_arg (constrainBuiltinArg a cs).1 =
      constrainRegisters (Common.AST.params_of_builtin_arg a) cs ∧
    (constrainBuiltinArg a cs).2 = cs.drop (Common.AST.params_of_builtin_arg a).length
  | .BA v, [] => by simp [constrainBuiltinArg, Common.AST.params_of_builtin_arg, constrainRegisters]
  | .BA v, c :: cs => by
      simp [constrainBuiltinArg, Common.AST.params_of_builtin_arg, constrainRegisters]
  | .BA_splitlong hi lo, cs => by
      obtain ⟨h1, h2⟩ := params_constrainBuiltinArg hi cs
      obtain ⟨h3, h4⟩ := params_constrainBuiltinArg lo (constrainBuiltinArg hi cs).2
      simp only [constrainBuiltinArg, Common.AST.params_of_builtin_arg]
      refine ⟨by rw [h1, h3, h2, constrain_append], ?_⟩
      rw [h4, h2, List.drop_drop, List.length_append]
  | .BA_addptr hi lo, cs => by
      obtain ⟨h1, h2⟩ := params_constrainBuiltinArg hi cs
      obtain ⟨h3, h4⟩ := params_constrainBuiltinArg lo (constrainBuiltinArg hi cs).2
      simp only [constrainBuiltinArg, Common.AST.params_of_builtin_arg]
      refine ⟨by rw [h1, h3, h2, constrain_append], ?_⟩
      rw [h4, h2, List.drop_drop, List.length_append]
  | .BA_int _, cs | .BA_long _, cs | .BA_float _, cs | .BA_single _, cs | .BA_loadstack _ _, cs
  | .BA_addrstack _, cs | .BA_loadglobal _ _ _, cs | .BA_addrglobal _ _, cs => by
      simp [constrainBuiltinArg, Common.AST.params_of_builtin_arg, constrainRegisters]

theorem params_cons {α : Type} (a : Common.AST.builtin_arg α) (l : List (Common.AST.builtin_arg α)) :
    Common.AST.params_of_builtin_args (a :: l) =
      Common.AST.params_of_builtin_arg a ++ Common.AST.params_of_builtin_args l := rfl

theorem params_constrainBuiltinArgs : ∀ (A : List (Common.AST.builtin_arg Nat))
    (cs : List (Option mreg)),
    Common.AST.params_of_builtin_args (constrainBuiltinArgs A cs).1 =
      constrainRegisters (Common.AST.params_of_builtin_args A) cs
  | [], cs => by simp [constrainBuiltinArgs, Common.AST.params_of_builtin_args, constrainRegisters]
  | a :: A, cs => by
      obtain ⟨h1, h2⟩ := params_constrainBuiltinArg a cs
      simp only [constrainBuiltinArgs, params_cons]
      rw [h1, params_constrainBuiltinArgs A, h2, constrain_append]

theorem params_map {β : Type} (g : β → Nat) : ∀ (A : List (Common.AST.builtin_arg β)),
    Common.AST.params_of_builtin_args (A.map (Common.AST.map_builtin_arg g)) =
      (Common.AST.params_of_builtin_args A).map g
  | [] => rfl
  | a :: A => by
      rw [List.map_cons, params_cons, params_cons, params_map g A, List.map_append]
      congr 1
      clear A
      induction a with
      | BA v => rfl
      | BA_splitlong hi lo ih1 ih2 =>
          simp only [Common.AST.map_builtin_arg, Common.AST.params_of_builtin_arg, ih1, ih2,
            List.map_append]
      | BA_addptr hi lo ih1 ih2 =>
          simp only [Common.AST.map_builtin_arg, Common.AST.params_of_builtin_arg, ih1, ih2,
            List.map_append]
      | _ => rfl

theorem operationConstraints_nodup (op : X86.Op.operation) :
    (mis (operationConstraints op).1).Nodup := by
  have key : (operationConstraints op).1 = [some .AX, none] ∨
      (operationConstraints op).1 = [some .AX, some .CX] ∨
      (operationConstraints op).1 = [none, some .CX] ∨
      (operationConstraints op).1 = [some .AX] ∨ (operationConstraints op).1 = [] := by
    cases op <;> simp [operationConstraints]
  rcases key with h | h | h | h | h <;> rw [h] <;> decide

theorem builtinConstraints_nodup (ef : Common.AST.external_function) :
    (mis (builtinConstraints ef).1).Nodup := by
  cases ef <;> simp only [builtinConstraints]
  all_goals (repeat' split) <;> decide

end Constraints

/-! ## The blocks `makeBlock` builds -/

section MakeBlock

open ShapeKeys OperandChains ShapeMatching XTLFixed EntryBlockProof EntryLiveRoots SlotBuild
open CompCert4Lean.Backend.Registers

theorem zip_map_self {α : Type} (g : α → Nat) : ∀ (l : List α) (p : α × Nat),
    p ∈ l.zip (l.map g) → p.2 = g p.1
  | [], _, h => nomatch h
  | a :: l, p, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact zip_map_self g l p h

theorem mem_zip_map {α : Type} (g : α → Nat) : ∀ (l : List α) (l' : List Nat) (p : α × Nat),
    p ∈ l.zip l' → (g p.1, p.2) ∈ (l.map g).zip l'
  | [], _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | a :: l, b :: l', p, h => by
      simp only [List.zip_cons_cons, List.mem_cons, List.map_cons] at h ⊢
      rcases h with rfl | h
      · exact .inl rfl
      · exact .inr (mem_zip_map g l l' p h)

/-- The RTL instruction is a debug annotation. -/
def DebugIns : Backend.RTL.instruction → Prop
  | .Ibuiltin (.EF_debug ..) _ _ _ => True
  | _ => False

theorem makeBlock_uses {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {ins : Backend.RTL.instruction}
    {s s' : BuildState} {code : List XInstruction}
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) (r : reg)
    (hr : r ∈ Backend.RTL.instr_uses ins) : info.before.contains (regKey r) = true := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  · rename_i hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    exact hchk.1 r hr
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1

theorem owner_useV {owner : Nat → Option Nat} {R : RangeState} {info : RangeInfo}
    (hown : RangeOrigins.Owned owner R) (hgood : RangeOrigins.EntryGood owner info) {r : reg}
    (hc : info.before.contains (regKey r) = true) : owner (useV R info r) = some (regKey r) := by
  obtain ⟨i, hi⟩ : ∃ i, info.before[regKey r]? = some i := Option.isSome_iff_exists.1
    (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
  unfold useV
  rw [hi, Option.getD_some, RangeOrigins.owner_rangeRoot hown]
  exact hgood.1 _ _ hi

theorem core_direct {ins : Backend.RTL.instruction} {U : reg → Nat} {code R : List XInstruction}
    {x0 : XInstruction} (hc : code = x0 :: R) (hx : xtok x0 ≠ .mv) (hd : ¬ IsDebug x0)
    (hR : ∀ y ∈ R, xtok y = .mv ∨ ∃ n, y = .branch n)
    (hp : ∀ p ∈ operandPairs ins x0, p.2 ∈ instructionUses x0 ∧ p.2 = U p.1) :
    CoreShape ins U code :=
  ⟨[], x0, R, by simp [hc], hx, hd, hR, fun p hp' => (hp p hp').1,
    .inl ⟨by simp, fun p hp' => by rw [chain_nil]; exact (hp p hp').2⟩⟩

theorem branch_tail (n : Backend.RTL.node) :
    ∀ y ∈ [XInstruction.branch n], xtok y = .mv ∨ ∃ n, y = .branch n := by
  intro y hy; simp only [List.mem_singleton] at hy; exact .inr ⟨n, hy⟩

theorem ps_of_parShape {V : Array Variable} {S D : List Nat} {c : List XInstruction}
    (h : ParShape V S D c) : PS S D c := by
  rcases h with h | h | ⟨it, ft, h1, -, -, h4⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨it, ft, h1, h4⟩)

theorem run_parallel {S D : List Nat} {s s' : BuildState} {c : List XInstruction} (hs : BInv s)
    (h : (parallel S D).run s = .ok (c, s')) : BInv s' ∧ Prefix s.variables s'.variables ∧ PS S D c := by
  obtain ⟨h1, h2, -, h3⟩ := ht_parallel (Inv := fun _ => True) (fun _ _ _ _ => trivial) S D s hs
    trivial c s' h
  exact ⟨h1, h2, ps_of_parShape h3⟩

theorem ps_mv {S D : List Nat} {c : List XInstruction} (h : PS S D c) :
    ∀ y ∈ c, xtok y = .mv := by
  rcases h with ⟨rfl, -⟩ | ⟨s, d, rfl, -⟩ | ⟨it, ft, rfl, -⟩ <;> intro y hy <;>
    simp only [List.mem_singleton, List.not_mem_nil] at hy <;> subst hy <;> rfl

theorem call_core {ins : Backend.RTL.instruction} {U : reg → Nat} {args : List reg}
    {locs T : List Nat} {TP : List (reg × Nat)} {c1 R : List XInstruction} {x0 : XInstruction}
    (hps : PS (args.map U) locs c1) (hnd : locs.Nodup)
    (hx : xtok x0 ≠ .mv) (hd : ¬ IsDebug x0) (hR : ∀ y ∈ R, xtok y = .mv ∨ ∃ n, y = .branch n)
    (huses : instructionUses x0 = locs ++ T) (hpairs : operandPairs ins x0 = args.zip locs ++ TP)
    (hTP : ∀ p ∈ TP, p.2 ∈ T ∧ p.2 ∉ locs ∧ p.2 = U p.1) :
    CoreShape ins U (c1 ++ x0 :: R) := by
  refine ⟨c1, x0, R, rfl, hx, hd, hR, fun p hp => ?_, .inr ⟨args.map U, locs, hps, hnd,
    fun d hd => by rw [huses]; exact List.mem_append_left _ hd, fun p hp => ?_⟩⟩
  · rw [hpairs] at hp
    rw [huses]
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (List.of_mem_zip hp).2
    · exact List.mem_append_right _ (hTP p hp).1
  · rw [hpairs] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact .inl (mem_zip_map U args locs p hp)
    · exact .inr (hTP p hp).2

theorem operandPairs_builtin {ef ef' : Common.AST.external_function}
    {args : List (Common.AST.builtin_arg reg)} {res : Common.AST.builtin_res reg}
    {succ : Backend.RTL.node} {xargs : List (Common.AST.builtin_arg Nat)}
    {xres : Common.AST.builtin_res Nat} (hnd : ¬ DebugIns (.Ibuiltin ef args res succ)) :
    operandPairs (.Ibuiltin ef args res succ) (.builtin ef' xargs xres) =
      (Common.AST.params_of_builtin_args args).zip (Common.AST.params_of_builtin_args xargs) := by
  cases ef
  case EF_debug => exact absurd trivial hnd
  all_goals rfl

theorem notDebug_builtin {ef : Common.AST.external_function}
    {args : List (Common.AST.builtin_arg reg)} {res : Common.AST.builtin_res reg}
    {succ : Backend.RTL.node} {xargs : List (Common.AST.builtin_arg Nat)}
    {xres : Common.AST.builtin_res Nat} (hnd : ¬ DebugIns (.Ibuiltin ef args res succ)) :
    ¬ IsDebug (.builtin ef xargs xres) := by
  cases ef
  case EF_debug => exact absurd trivial hnd
  all_goals exact id

theorem makeBlock_core {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {ins : Backend.RTL.instruction}
    {s s' : BuildState} {code : List XInstruction} {owner : Nat → Option Nat}
    (hown : RangeOrigins.Owned owner R) (hgood : RangeOrigins.EntryGood owner info)
    (hs : BInv s) (hpre : Prefix R.variables s.variables)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s'))
    (hci : Covered ins ∨ CallPremises.CallLike ins) (hnd : ¬ DebugIns ins) :
    CoreShape ins (useV R info) code := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  have hroot : ∀ r ∈ Backend.RTL.instr_uses ins, owner (useV R info r) = some (regKey r) :=
    fun r hr => owner_useV hown hgood (makeBlock_uses h r hr)
  have hG : ∀ x, Gs s s' x → owner x = none := fun x hx => owner_none_of_Gs hown hpre hP hx
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  cases ins
  case Inop succ _ =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact core_direct (R := []) rfl (by simp [xtok]) (by simp [IsDebug]) (by simp)
      (by simp [operandPairs_branch])
  case Iload chunk addr args dst succ _ =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine core_direct rfl (by simp [xtok]) (by simp [IsDebug]) (branch_tail _) fun p hp => ?_
    simp only [operandPairs, ShapeWebs.argPairs] at hp
    exact ⟨(List.of_mem_zip hp).2, zip_map_self (useV R info) args p hp⟩
  case Istore chunk addr args src succ _ =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine core_direct rfl (by simp [xtok]) (by simp [IsDebug]) (branch_tail _) fun p hp => ?_
    simp only [operandPairs, ShapeWebs.argPairs] at hp
    refine ⟨?_, zip_map_self (useV R info) (src :: args) p hp⟩
    have := (List.of_mem_zip hp).2
    simpa [instructionUses] using this
  case Icond cond args ifso ifnot _ =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine core_direct (R := []) rfl (by simp [xtok]) (by simp [IsDebug]) (by simp) fun p hp => ?_
    simp only [operandPairs, ShapeWebs.argPairs] at hp
    exact ⟨(List.of_mem_zip hp).2, zip_map_self (useV R info) args p hp⟩
  case Ijumptable arg tbl _ =>
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine core_direct (R := []) rfl (by simp [xtok]) (by simp [IsDebug]) (by simp) fun p hp => ?_
    simp only [operandPairs, ShapeWebs.argPairs, List.mem_singleton] at hp
    subst hp
    exact ⟨by simp [instructionUses], rfl⟩
  case Ireturn res _ =>
    cases res with
    | none =>
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := run_pure h
        exact core_direct (R := []) rfl (by simp [xtok]) (by simp [IsDebug]) (by simp)
          (by simp [operandPairs, ShapeWebs.argPairs])
    | some arg =>
        dsimp only at h
        obtain ⟨m, -, hm'⟩ := resultLocation_eq' sg
        rw [hm', pure_bind] at h
        obtain ⟨c, s2, h2, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        obtain ⟨-, -, hps⟩ := run_parallel hs h2
        refine ⟨c, .ret [machineIndex m], [], rfl, by simp [xtok], by simp [IsDebug], by simp,
          ?_, .inr ⟨[useV R info arg], [machineIndex m], hps, by simp, by simp [instructionUses], ?_⟩⟩
        · intro p hp
          simp only [operandPairs, ShapeWebs.argPairs, List.zip_cons_cons, List.zip_nil_right,
            List.mem_singleton] at hp
          subst hp; simp [instructionUses]
        · intro p hp
          simp only [operandPairs, ShapeWebs.argPairs, List.zip_cons_cons, List.zip_nil_right,
            List.mem_singleton] at hp
          subst hp; exact .inl (by simp)
  case Icall sig fn args dst succ _ =>
    dsimp only at h
    obtain ⟨m, -, hm'⟩ := resultLocation_eq' sig
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hs1, he1, -, hF⟩ := ht_fixedPairs (X86.Conventions1.loc_arguments cfg sig)
      (Inv := fun _ => True) (fun _ _ _ _ => trivial) s hs trivial locs s1 h1
    simp only [hm', pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨hs2, he2, hps1⟩ := run_parallel hs1 h2
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨-, he3, hps2⟩ := run_parallel hs2 h3
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hnd' := DstsNodup.fixedList_nodup hF (ConventionsFacts.loc_arguments_disjoint cfg sig).2
    have hlocs : ∀ x ∈ locs, owner x = none := fun x hx => by
      obtain ⟨q, -, l, -, hfx⟩ := hF.mem x hx
      exact hG x (.inr ⟨l, Prefix.fixedAt (he2.trans he3) hfx⟩)
    have hR : ∀ y ∈ c2 ++ [XInstruction.branch succ], xtok y = .mv ∨ ∃ n, y = .branch n := by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact .inl (ps_mv hps2 y hy)
      · exact branch_tail succ y hy
    rw [List.append_assoc, List.append_assoc, List.singleton_append]
    cases fn with
    | inl r =>
        refine call_core (TP := [(r, useV R info r)]) (T := [useV R info r]) hps1 hnd'
          (by simp [xtok]) (by simp [IsDebug]) hR (by simp [instructionUses, targetUses, useV])
          (by simp [operandPairs, targetPairs, useV]) ?_
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨List.mem_singleton_self _, fun hm => ?_, rfl⟩
        have h1 := hlocs _ hm
        rw [hroot r (by simp [Backend.RTL.instr_uses])] at h1
        cases h1
    | inr id =>
        exact call_core (TP := []) (T := []) hps1 hnd' (by simp [xtok]) (by simp [IsDebug]) hR
          (by simp [instructionUses, targetUses]) (by simp [operandPairs, targetPairs])
          (by simp)
  case Itailcall sig fn args _ =>
    dsimp only at h
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨hs1, he1, -, hF⟩ := ht_fixedPairs (X86.Conventions1.loc_arguments cfg sig)
      (Inv := fun _ => True) (fun _ _ _ _ => trivial) s hs trivial locs s1 h1
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨hs2, he2, hps1⟩ := run_parallel hs1 h2
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hnd' := DstsNodup.fixedList_nodup hF (ConventionsFacts.loc_arguments_disjoint cfg sig).2
    have hlocs : ∀ x ∈ locs, owner x = none := fun x hx => by
      obtain ⟨q, -, l, -, hfx⟩ := hF.mem x hx
      exact hG x (.inr ⟨l, Prefix.fixedAt he2 hfx⟩)
    cases fn with
    | inl r =>
        refine call_core (R := []) (TP := [(r, useV R info r)]) (T := [useV R info r]) hps1 hnd'
          (by simp [xtok]) (by simp [IsDebug]) (by simp) (by simp [instructionUses, targetUses, useV])
          (by simp [operandPairs, targetPairs, useV]) ?_
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨List.mem_singleton_self _, fun hm => ?_, rfl⟩
        have h1 := hlocs _ hm
        rw [hroot r (by simp [Backend.RTL.instr_uses])] at h1
        cases h1
    | inr id =>
        exact call_core (R := []) (TP := []) (T := []) hps1 hnd' (by simp [xtok]) (by simp [IsDebug])
          (by simp) (by simp [instructionUses, targetUses]) (by simp [operandPairs, targetPairs])
          (by simp)
  case Iop op args dst succ _ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      simp [Covered, X86.Op.is_move_operation, CallPremises.CallLike] at hci
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have hrm : ∀ v ∈ args.map (useV R info), v ∉ mis (operationConstraints op).1 := by
        intro v hv hm
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
        obtain ⟨m, -, hm'⟩ := List.mem_map.1 hm
        have h1 := hroot r (by simpa [Backend.RTL.instr_uses] using hr)
        rw [← hm', hG _ (Gs.machine hs hP m)] at h1
        cases h1
      have fin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ p ∈ (args.map (useV R info)).zip aa, ∀ q ∈ (args.map (useV R info)).zip aa,
            p.2 = q.2 → p.1 = q.1) →
          (∀ p ∈ (args.map (useV R info)).zip aa, p.1 ≠ p.2 →
            ∀ q ∈ (args.map (useV R info)).zip aa, p.2 ≠ q.1) →
          CoreShape (.Iop op args dst succ) (useV R info)
            (c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ]) := by
        intro aa ar c1 c2 hm1 hm2 hA hB
        have hmv := (moveList_ok hm1).2
        have hmv2 := (moveList_ok hm2).2
        obtain ⟨-, rfl⟩ := moveList_eq hm1
        refine ⟨movesOf ((args.map (useV R info)).zip aa), .op op aa ar, c2 ++ [.branch succ], by simp, by simp [xtok], by simp [IsDebug],
          ?_, ?_, .inl ⟨fun y hy => ?_, fun p hp => ?_⟩⟩
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · obtain ⟨a, b, rfl, -⟩ := hmv2 y hy; exact .inl rfl
          · exact branch_tail succ y hy
        · intro p hp
          simp only [operandPairs, ShapeWebs.argPairs] at hp
          simpa [instructionUses] using (List.of_mem_zip hp).2
        · obtain ⟨a, b, rfl, -⟩ := hmv y hy; exact ⟨a, b, rfl⟩
        · simp only [operandPairs, ShapeWebs.argPairs] at hp
          exact chain_movesOf _ hA hB _ (mem_zip_map (useV R info) args aa p hp)
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, -⟩ := run_fresh_eq _ h1
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        have hts : owner t = none := hG t (.inl (by omega))
        obtain ⟨_, _, _, _, _, hmach⟩ := hs
        have hAB := constrainT_AB (args.map (useV R info)) (operationConstraints op).1 t hrm
          (operationConstraints_nodup op) (fun v hv he => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
            have h1 := hroot r (by simpa [Backend.RTL.instr_uses] using hr)
            rw [he, hts] at h1; cases h1)
          (fun hm => by
            obtain ⟨m, -, hm'⟩ := List.mem_map.1 hm
            have := (hmach m).1
            omega)
        exact fin _ _ c1 c2 hm1 hm2 hAB.1 hAB.2
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact fin _ _ c1 c2 hm1 hm2
          (constrain_A _ _ hrm (operationConstraints_nodup op))
          (constrain_B _ _ hrm)
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef args res succ _ =>
    dsimp only at h
    have hu : (fun register => rangeRoot R.parents ((info.before[regKey register]?).getD 0)) =
      useV R info := rfl
    rw [hu] at h
    generalize hA : moveList (Common.AST.params_of_builtin_args _) _ = e1 at h
    generalize hB : moveList (Common.AST.params_of_builtin_res _) _ = e2 at h
    cases e1 with
    | error e => simp [StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
        StateT.lift, Except.bind] at h
    | ok c1 =>
    cases e2 with
    | error e => simp [StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
        StateT.lift, Except.bind, pure, Except.pure] at h
    | ok c2 =>
    simp only [StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
        StateT.lift, Except.bind, pure, Except.pure, StateT.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hm1 := hA
    have hm2 := hB
    have e1 := params_constrainBuiltinArgs (args.map (Common.AST.map_builtin_arg (useV R info)))
      (builtinConstraints ef).1
    rw [params_map] at e1
    rw [e1, params_map] at hm1
    have hmv := (moveList_ok hm1).2
    have hmv2 := (moveList_ok hm2).2
    obtain ⟨-, hc1⟩ := moveList_eq hm1
    have hrm : ∀ v ∈ (Common.AST.params_of_builtin_args args).map (useV R info),
        v ∉ mis (builtinConstraints ef).1 := by
      intro v hv hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
      obtain ⟨m, -, hm'⟩ := List.mem_map.1 hm
      have h1 := hroot r (by simpa [Backend.RTL.instr_uses] using hr)
      rw [← hm', hG _ (Gs.machine hs hP m)] at h1
      cases h1
    refine ⟨c1, .builtin ef _ _, c2 ++ [.branch succ],
      (by simp only [List.append_assoc, List.singleton_append]; rfl), by simp [xtok],
      notDebug_builtin hnd, ?_, ?_, .inl ⟨fun y hy => ?_, fun p hp => ?_⟩⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, b, rfl, -⟩ := hmv2 y hy; exact .inl rfl
      · exact branch_tail succ y hy
    · intro p hp
      rw [operandPairs_builtin hnd] at hp
      simpa [instructionUses] using (List.of_mem_zip hp).2
    · obtain ⟨a, b, rfl, -⟩ := hmv y hy; exact ⟨a, b, rfl⟩
    · rw [operandPairs_builtin hnd, e1] at hp
      rw [hc1]
      exact chain_movesOf _ (constrain_A _ _ hrm (builtinConstraints_nodup ef))
        (constrain_B _ _ hrm) _ (mem_zip_map (useV R info) _ _ p hp)

end MakeBlock


/-! ## The theorem -/

section Main

open ShapeKeys OperandChains ShapeMatching XTLFixed EntryBlockProof EntryLiveRoots LivenessSound
open CompCert4Lean.Backend.Registers ShapeWebsProof

theorem operandPairs_debug {ins : Backend.RTL.instruction} (h : DebugIns ins) (x : XInstruction) :
    operandPairs ins x = [] := by
  cases ins
  all_goals (try exact absurd h id)
  rename_i ef _ _ _
  cases ef
  all_goals first | rfl | exact absurd h id

theorem operandPairs_uses {ins : Backend.RTL.instruction} {x : XInstruction} {p : reg × Nat}
    (h : p ∈ operandPairs ins x) : p.1 ∈ Backend.RTL.instr_uses ins := by
  unfold operandPairs at h
  split at h
  · rename_i sg ros args d s sg' tgt xargs res
    rcases List.mem_append.1 h with h | h
    · have := (List.of_mem_zip h).1
      cases ros <;> simp [Backend.RTL.instr_uses, this]
    · cases ros <;> cases tgt <;> simp [targetPairs] at h
      subst h; simp [Backend.RTL.instr_uses]
  · rename_i sg ros args sg' tgt xargs
    rcases List.mem_append.1 h with h | h
    · have := (List.of_mem_zip h).1
      cases ros <;> simp [Backend.RTL.instr_uses, this]
    · cases ros <;> cases tgt <;> simp [targetPairs] at h
      subst h; simp [Backend.RTL.instr_uses]
  · cases h
  · exact (List.of_mem_zip h).1
  · unfold ShapeWebs.argPairs at h
    split at h
    all_goals first
      | (simp only [List.not_mem_nil] at h)
      | (simp only [Backend.RTL.instr_uses]; exact (List.of_mem_zip h).1)
      | (simp only [List.mem_singleton] at h; subst h; simp [Backend.RTL.instr_uses])

/-- **`OperandChains.ElimOperands`.** -/
theorem elimOperands (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : Backend.RTL.function) : ElimOperands cfg context f := by
  intro t origin ht hor i b hb hi ins hget hcov pre x post hcode hx hne
  by_cases hdbg : DebugIns ins
  · exact absurd (operandPairs_debug hdbg x) hne
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, -⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have hDb := eliminateDeadCode_blocks t.initial t.initialLiveness i
  rw [hDb] at hb
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      b = eliminatedBlock t.initial t.initialLiveness i bX := by
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hb; cases hb
    | some bX => rw [hX'] at hb; cases hb; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, -⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    simp only [eliminatedBlock] at hget
    rw [hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  subst hins
  have hshape := makeBlock_core ho (ho.entries i) hBI hpre1 hmk hcov hdbg
  have hgoal := coreShape_goal hshape t.initial (t.initialLiveness.after[i]?.getD {})
  have hbins : (eliminatedBlock t.initial t.initialLiveness i bX).instructions =
      eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}) := by
    simp only [eliminatedBlock]; rw [hinsX]
  rw [hbins] at hcode
  obtain ⟨hpre, hch⟩ := hgoal pre x post hcode hx hne
  refine ⟨hpre, fun p hp => ⟨hch p hp, ?_⟩⟩
  -- the origin conjunct
  have hc := makeBlock_uses hmk p.1 (operandPairs_uses hp)
  obtain ⟨index, hidx⟩ : ∃ index, (entryOf t.ranges i).before[regKey p.1]? = some index :=
    Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
  cases he : t.ranges.entries[i]? with
  | none =>
      simp [entryOf, he] at hidx
  | some e =>
      have hidx' : e.before[regKey p.1]? = some index := by
        simpa [entryOf, he] using hidx
      have hm : e.before ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
          [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList := by
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, ?_, by simp⟩)
        exact Array.mem_toList_iff.2 (Array.mem_of_getElem? he)
      have := origin_key ht hor hm hidx'
      simpa [useRoot, he, hidx'] using this

end Main

end CompCert4Lean.Allocator.Complete.ElimOperandsProof
