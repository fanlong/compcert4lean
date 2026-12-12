import CompCert4Lean.Allocator.BudgetAnnotation
import CompCert4Lean.Allocator.LivenessRounds

/-!
# Block-boundary annotation edges (completeness plan §5.3 → §5.7)

The budget's `edge` field asks that, along every edge, the equations at the start of the
successor are among those at the end of the predecessor. At the XTL level this follows from
liveness alone, independent of how blocks are emitted:

* `equationsOf_spec`: a successful `equationsOf` holds exactly one equation `key = location(x)`
  per live variable `x` and RTL key that `x` holds.
* `holdsAtBlocks_spec`: under `PredWF`, a block with one predecessor starts with the holds its
  predecessor ends with, and every other block starts empty.
* `annotation_edge`, `trace_annotation_edge`: along each XTL edge `i → j`, the start equations of
  `j` are among the end equations of `i` (`EqsLe`), given that liveness is a post-fixpoint
  (§5.3).

Matching XTL edges to RTL successors (`pair_codes`, `successors_block_shape`) is left to the
emission track (§5.6–§5.7).
-/

namespace CompCert4Lean.Allocator.AnnotationEdges
open CompCert4Lean.Backend.Allocation CompCert4Lean.Allocator.BudgetAnnotation
open CompCert4Lean.Backend.AllocationComplete
open LivenessSound

/-- The equation `key = l`. -/
def eqOf (key : Nat) (l : Backend.Locations.loc) : equation :=
  { ekind := .Full, ereg := Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat key, eloc := l }

theorem forIn_ok_yield {α σ ε : Type} (l : List α) (s : σ) (F : α → σ → σ) :
    forIn (m := Except ε) l s (fun x s => .ok (.yield (F x s))) = .ok (l.foldl (fun s x => F x s) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons]; exact ih (F x s)

theorem mem_foldl_add (keys : List Nat) (l : Backend.Locations.loc) (e : eqs) (q : equation) :
    EqSet.In q (keys.foldl (fun e key => add_equation (eqOf key l) e) e).eqs1 ↔
      EqSet.In q e.eqs1 ∨ ∃ key ∈ keys, q = eqOf key l := by
  induction keys generalizing e with
  | nil => simp
  | cons k keys ih =>
      rw [List.foldl_cons, ih, mem_add_equation]
      constructor
      · rintro ((h | h) | ⟨key, hk, rfl⟩)
        · exact .inr ⟨k, by simp, h⟩
        · exact .inl h
        · exact .inr ⟨key, by simp [hk], rfl⟩
      · rintro (h | ⟨key, hk, rfl⟩)
        · exact .inl (.inr h)
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact .inl (.inl rfl)
          · exact .inr ⟨key, hk, rfl⟩

theorem loop_spec {α : Type} (Pre : α → Prop) (Add : α → equation → Prop)
    (body : α → eqs → Except String (ForInStep eqs))
    (hbody : ∀ x s s', body x s = .ok s' → Pre x ∧ ∃ s'', s' = .yield s'' ∧
      ∀ q, EqSet.In q s''.eqs1 ↔ EqSet.In q s.eqs1 ∨ Add x q) :
    ∀ (L : List α) (e0 e : eqs), forIn L e0 body = .ok e →
      (∀ x ∈ L, Pre x) ∧ ∀ q, EqSet.In q e.eqs1 ↔ EqSet.In q e0.eqs1 ∨ ∃ x ∈ L, Add x q := by
  intro L
  induction L with
  | nil => intro e0 e h; simp at h; cases h; simp
  | cons x L ih =>
      intro e0 e h
      rw [List.forIn_cons] at h
      cases hb : body x e0 with
      | error err => rw [hb] at h; cases h
      | ok st =>
          obtain ⟨hpre, s'', rfl, hmem⟩ := hbody x e0 st hb
          rw [hb] at h
          obtain ⟨h1, h2⟩ := ih s'' e h
          refine ⟨fun y hy => ?_, fun q => ?_⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact hpre
            · exact h1 y hy
          · rw [h2, hmem]
            constructor
            · rintro ((h | h) | ⟨y, hy, hq⟩)
              · exact .inl h
              · exact .inr ⟨x, by simp, h⟩
              · exact .inr ⟨y, by simp [hy], hq⟩
            · rintro (h | ⟨y, hy, hq⟩)
              · exact .inl (.inl h)
              · rcases List.mem_cons.1 hy with rfl | hy
                · exact .inl (.inr hq)
                · exact .inr ⟨y, hy, hq⟩

/-- `equationsOf` has, for each live variable with a location, one equation per RTL key it
holds. -/
theorem equationsOf_spec (t : Trace) (origin : Array (List Nat)) (H : Holds) (live : IndexSet)
    (w : String) (e : eqs) (h : equationsOf t origin H live w = .ok e) :
    ∀ q, EqSet.In q e.eqs1 ↔ ∃ x ∈ live, ∃ l, t.coloring.locations[x]? = some l ∧
      ∃ key ∈ holdsOf origin H x, q = eqOf key l := by
  unfold equationsOf at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · next v hv =>
    cases h
    refine (fun hres => ?_) (loop_spec (fun _ => True)
      (fun x q => ∃ l, t.coloring.locations[x]? = some l ∧ ∃ key ∈ holdsOf origin H x, q = eqOf key l)
      _ ?_ _ _ _ hv)
    · obtain ⟨-, h2⟩ := hres
      intro q
      rw [h2]
      simp only [Std.TreeSet.mem_toList]
      constructor
      · rintro (h | h)
        · exact False.elim (EqSet.empty_1 q h)
        · exact h
      · exact .inr
    · intro x s s' hb
      split at hb
      · next l hl =>
        rw [forIn_ok_yield] at hb
        cases hb
        refine ⟨trivial, _, rfl, fun q => ?_⟩
        refine (mem_foldl_add _ l s q).trans ?_
        constructor
        · rintro (h | ⟨key, hkey, rfl⟩)
          · exact .inl h
          · exact .inr ⟨l, hl, key, hkey, rfl⟩
        · rintro (h | ⟨l', hl', key, hkey, rfl⟩)
          · exact .inl h
          · rw [hl] at hl'; cases hl'; exact .inr ⟨key, hkey, rfl⟩
      · next hl =>
        cases hb
        refine ⟨trivial, _, rfl, fun q => ⟨.inl, ?_⟩⟩
        rintro (h | ⟨l, hl', _⟩)
        · exact h
        · first | (rw [hl] at hl'; cases hl') | exact (hl _ hl').elim

theorem forIn_ne_error {α σ : Type} (L : List α) (body : α → σ → Except String (ForInStep σ))
    (hb : ∀ x ∈ L, ∀ s, ∃ r, body x s = .ok r) :
    ∀ (s : σ) (m : String), forIn L s body ≠ .error m := by
  induction L with
  | nil => intro s m h; cases h
  | cons x L ih =>
      intro s m h
      rw [List.forIn_cons] at h
      obtain ⟨r, hr⟩ := hb x (by simp) s
      rw [hr] at h
      cases r with
      | done b => cases h
      | yield b => exact ih (fun y hy => hb y (by simp [hy])) b m h

/-- `equationsOf` always succeeds. -/
theorem equationsOf_ok (t : Trace) (origin : Array (List Nat)) (H : Holds) (live : IndexSet)
    (w : String) : ∃ e, equationsOf t origin H live w = .ok e := by
  unfold equationsOf
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · next err h =>
    refine absurd h (forIn_ne_error _ _ (fun x _ s => ?_) _ _)
    split
    · rw [forIn_ok_yield]; exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Equation sets built from fewer live variables holding fewer keys are smaller. -/
theorem equationsOf_le (t : Trace) (origin : Array (List Nat)) {Hj Hi : Holds} {lj li : IndexSet}
    {wj wi : String} {ej ei : eqs} (hj : equationsOf t origin Hj lj wj = .ok ej)
    (hi : equationsOf t origin Hi li wi = .ok ei) (hsub : Sub lj li)
    (hkeys : ∀ x ∈ lj, ∀ key ∈ holdsOf origin Hj x, key ∈ holdsOf origin Hi x) : EqsLe ej ei := by
  intro q hq
  have sj := equationsOf_spec t origin Hj lj wj ej hj
  have si := equationsOf_spec t origin Hi li wi ei hi
  obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := (sj q).1 hq
  exact (si _).2 ⟨x, hsub x hx, l, hl, key, hkeys x hx key hkey, rfl⟩

theorem forIn_id_all {α σ : Type} (P : σ → Prop) (l : List α) (body : α → σ → Id (ForInStep σ))
    (h : ∀ x s, P s → P (body x s).run.value) : ∀ s, P s → P (forIn l s body).run := by
  induction l with
  | nil => intro s hs; exact hs
  | cons x l ih =>
      intro s hs
      rw [List.forIn_cons]
      have := h x s hs
      cases hb : (body x s).run with
      | done b => simp only [Id.run] at hb ⊢; rw [hb]; simp only [Id.run] at this; rw [hb] at this; exact this
      | yield b => simp only [Id.run] at hb ⊢; rw [hb]; simp only [Id.run] at this; rw [hb] at this; exact ih b this

theorem inner_loop (single : Nat → Bool) (v : Holds) :
    ∀ (l : List Nat) (st : Array Holds) (pend : List Nat),
      (forIn (m := Id) l (st, pend) (fun successor s =>
        if single successor = true then pure (ForInStep.yield (s.1.setIfInBounds successor v, successor :: s.2))
        else pure (ForInStep.yield (s.1, s.2)))).run.1.size = st.size ∧
      ∀ j, (forIn (m := Id) l (st, pend) (fun successor s =>
        if single successor = true then pure (ForInStep.yield (s.1.setIfInBounds successor v, successor :: s.2))
        else pure (ForInStep.yield (s.1, s.2)))).run.1[j]?.getD {} =
        if j ∈ l ∧ single j = true ∧ j < st.size then v else st[j]?.getD {} := by
  intro l
  induction l with
  | nil => intro st pend; simp
  | cons x l ih =>
      intro st pend
      rw [List.forIn_cons]
      by_cases hx : single x = true
      · simp only [hx, ite_true, pure_bind]
        obtain ⟨h1, h2⟩ := ih (st.setIfInBounds x v) (x :: pend)
        refine ⟨by rw [Array.size_setIfInBounds] at h1; exact h1, fun j => ?_⟩
        rw [h2]
        simp only [Array.size_setIfInBounds, Array.getElem?_setIfInBounds, List.mem_cons]
        by_cases hj : j = x
        · subst hj; by_cases hs : j < st.size <;> simp [hs, hx]
        · simp only [Ne.symm hj, hj, false_or, ite_false]
      · simp only [hx, ite_false, pure_bind, Bool.false_eq_true]
        obtain ⟨h1, h2⟩ := ih st pend
        refine ⟨h1, fun j => ?_⟩
        rw [h2]
        simp only [List.mem_cons]
        by_cases hj : j = x
        · subst hj; simp [hx]
        · simp [hj]

/-- Block `j` has exactly one predecessor. -/
def single (f : XFunction) (j : Nat) : Bool :=
  (f.blocks[j]?.map (·.predecessors.length == 1)).getD false

/-- The holds-at-start/end invariant of `holdsAtBlocks`. -/
def HoldsInv (f : XFunction) (st fi : Array Holds) : Prop :=
  st.size = f.blocks.size ∧ fi.size = f.blocks.size ∧
  (∀ j, single f j = false → st[j]?.getD {} = {}) ∧
  ∀ (i j : Nat) (bi : XBlock), f.blocks[i]? = some bi → j ∈ bi.successors → single f j = true →
    st[j]?.getD {} = fi[i]?.getD {}

/-- A block with one predecessor starts with what its predecessor ends with; other blocks start
empty. -/
theorem holdsAtBlocks_spec (t : Trace) (origin : Array (List Nat)) (hpred : PredWF t.function) :
    HoldsInv t.function (holdsAtBlocks t origin).1 (holdsAtBlocks t origin).2 := by
  unfold holdsAtBlocks
  simp only [Id.run_bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_all (fun (s : Array Holds × Array Holds × IndexSet × List Nat) => HoldsInv t.function s.1 s.2.1) _ _ ?_ _ ?_
  · intro x s hs
    obtain ⟨st, fi, vis, pend⟩ := s
    dsimp only at hs ⊢
    split
    · exact hs
    · split
      · exact hs
      · split
        · next index rest _ _ block hblock =>
          simp only [Array.set!_eq_setIfInBounds]
          have hin := inner_loop (single t.function)
            (List.foldl (holdsStep origin) (st[index]?.getD ∅) block.instructions) block.successors st rest
          obtain ⟨hsz, hget⟩ := hin
          simp only [Id.run_bind]
          obtain ⟨hs1, hs2, hsA, hsB⟩ := hs
          have hidx : index < t.function.blocks.size := (Array.getElem?_eq_some_iff.1 hblock).1
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [Id.run_pure, ForInStep.value]
            exact hsz.trans hs1
          · simp only [Id.run_pure, ForInStep.value]
            rw [Array.size_setIfInBounds, hs2]
          · intro j hj
            simp only [Id.run_pure, ForInStep.value]
            refine (hget j).trans ?_
            have : ¬ single t.function j = true := by rw [hj]; simp
            split
            · next h => exact absurd h.2.1 this
            · exact hsA j hj
          · intro i j bi hbi hj hsj
            simp only [Id.run_pure, ForInStep.value]
            refine (hget j).trans ?_
            rw [Array.getElem?_setIfInBounds]
            have hsj' := hsj
            simp only [single] at hsj'
            have hjlt : j < st.size := by
              rw [hs1]
              cases hb : t.function.blocks[j]? with
              | none => rw [hb] at hsj'; simp at hsj'
              | some _ => exact (Array.getElem?_eq_some_iff.1 hb).1
            by_cases hi : i = index
            · subst hi
              rw [hbi] at hblock; cases hblock
              split
              · split
                · split
                  · rfl
                  · next h => exact absurd (by omega) h
                · next h => exact absurd rfl h
              · next h => exact absurd ⟨hj, hsj, hjlt⟩ h
            · have hother : ¬ (j ∈ block.successors ∧ single t.function j = true ∧ j < st.size) := by
                rintro ⟨hj', _, _⟩
                cases hb : t.function.blocks[j]? with
                | none => rw [hb] at hsj'; simp at hsj'
                | some bj =>
                    rw [hb] at hsj'
                    simp at hsj'
                    have h1 := hpred i bi hbi j hj bj hb
                    have h2 := hpred index block hblock j hj' bj hb
                    obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 hsj'
                    rw [hp] at h1 h2
                    simp at h1 h2
                    exact hi (h1.trans h2.symm)
              rw [ite_eq_right hother, ite_eq_right (fun e => hi e.symm)]
              exact hsB i j bi hbi hj hsj
        · exact hs
  · refine ⟨by simp, by simp, fun j _ => ?_, fun i j bi _ _ _ => ?_⟩ <;>
      simp only [Array.getElem?_replicate] <;> (try split) <;> (try split) <;> rfl


theorem holdsOf_empty {origin : Array (List Nat)} {x : Nat} (h : holdsOf origin {} x ≠ []) (H : Holds) :
    holdsOf origin H x = holdsOf origin {} x := by
  unfold holdsOf at h ⊢
  split
  · rfl
  · next hx => exact absurd (by simp) h

/-- **Block edges.** Along every XTL edge `i → j`, the annotation's equations at the start of `j`
are among those at the end of `i`: liveness is a post-fixpoint, and `j` either starts with what
`i` ends with (one predecessor) or holds only range roots' keys, which every point agrees on. -/
theorem annotation_edge (t : Trace) (origin : Array (List Nat)) (hpred : PredWF t.function)
    (hpost : PostFixpoint t.function t.liveness) {i j : Nat} {bi : XBlock}
    (hbi : t.function.blocks[i]? = some bi) (hj : j ∈ bi.successors) {ej ei : eqs} {wj wi : String}
    (hej : equationsOf t origin ((holdsAtBlocks t origin).1[j]?.getD {})
      (t.liveness.before[j]?.getD {}) wj = .ok ej)
    (hei : equationsOf t origin ((holdsAtBlocks t origin).2[i]?.getD {})
      (t.liveness.after[i]?.getD {}) wi = .ok ei) :
    EqsLe ej ei := by
  have hspec := holdsAtBlocks_spec t origin hpred
  refine equationsOf_le t origin hej hei ((hpost i bi hbi).1 j hj) ?_
  intro x hx key hkey
  cases hs : single t.function j with
  | true => rw [← hspec.2.2.2 i j bi hbi hj hs]; exact hkey
  | false =>
      rw [hspec.2.2.1 j hs] at hkey
      rw [holdsOf_empty (List.ne_nil_of_mem hkey)]
      exact hkey

/-- `annotation_edge` for the final round of a successful allocation, given `PredWF` of the
built XTL function. -/
theorem trace_annotation_edge (cfg : Config.CompilerConfig) (context : AllocationContext)
    (source : Backend.RTL.function) (t : Trace) (ht : allocateTrace cfg context source = .ok t)
    (hpred : PredWF t.initial) (origin : Array (List Nat)) {i j : Nat} {bi : XBlock}
    (hbi : t.function.blocks[i]? = some bi) (hj : j ∈ bi.successors) {ej ei : eqs} {wj wi : String}
    (hej : equationsOf t origin ((holdsAtBlocks t origin).1[j]?.getD {})
      (t.liveness.before[j]?.getD {}) wj = .ok ej)
    (hei : equationsOf t origin ((holdsAtBlocks t origin).2[i]?.getD {})
      (t.liveness.after[i]?.getD {}) wi = .ok ei) :
    EqsLe ej ei := by
  obtain ⟨_, hpost, hsame⟩ := trace_liveness cfg context source t ht hpred
  exact annotation_edge t origin (predWF_of_sameCFG hsame hpred) hpost hbi hj hej hei

end CompCert4Lean.Allocator.AnnotationEdges