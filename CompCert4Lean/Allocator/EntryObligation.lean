import CompCert4Lean.Allocator.EntryMoves
import CompCert4Lean.Allocator.EntryPremises

/-!
# The entry obligation (completeness plan §5.8)

Discharges `BudgetObligation.entry` from the shared emitted-move lemma (`ParmoveTrack`), the
entry-block and entry-liveness premises (`EntryPremises`) and `SlotBlocks`.
-/

namespace CompCert4Lean.Allocator.EntryObligation

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation CompCert4Lean.Backend.Locations
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs

/-! ## Completeness of the validator's checks -/

theorem compat_left_of {r : reg} {l : loc} {e : eqs}
    (h : ∀ q, EqSet.In q e.eqs1 → q.ereg = r → q.ekind = .Full ∧ q.eloc = l) :
    compat_left r l e = true := by
  unfold compat_left
  have hp : ∀ x1 x2 : EqSet.elt, EqSet.E.eq x1 x2 →
      (fun q : equation => match q.ekind with | .Full => decide (l = q.eloc) | _ => false) x1 =
      (fun q : equation => match q.ekind with | .Full => decide (l = q.eloc) | _ => false) x2 :=
    fun x1 x2 (h : x1 = x2) => h ▸ rfl
  refine (EqSet.for_all_between_iff_proof _ (select_reg_l r) (select_reg_h r) hp
    (Allocproof.select_reg_l_monotone r) (Allocproof.select_reg_h_monotone r) _).2
    fun q hq hl hh => ?_
  obtain ⟨hk, hloc⟩ := h q hq ((Allocproof.select_reg_charact r q).1 ⟨hl, hh⟩)
  simp [hk, hloc]

theorem loc_unconstrained_of {l : loc} {e : eqs}
    (h : ∀ q, EqSet.In q e.eqs1 → Loc.diff l q.eloc) : loc_unconstrained l e = true := by
  unfold loc_unconstrained
  cases hm : EqSet2.mem_between (select_loc_l l) (select_loc_h l) e.eqs2 with
  | false => rfl
  | true =>
      obtain ⟨q, hq, hl, hh⟩ := Lib.FSetAVLplus.Make.mem_between_1 _ _ _ _ hm
      have hd := h q ((AllocationComplete.mem2_iff q e).1 hq)
      rcases (Allocproof.select_loc_charact l q).2 hd with h' | h'
      · rw [hl] at h'; cases h'
      · rw [hh] at h'; cases h'

theorem can_undef_of {ml : List mreg} {e : eqs}
    (h : ∀ m ∈ ml, ∀ q, EqSet.In q e.eqs1 → Loc.diff (.R m) q.eloc) : can_undef ml e = true := by
  induction ml with
  | nil => rfl
  | cons m ml ih =>
      simp only [can_undef, Bool.and_eq_true]
      exact ⟨loc_unconstrained_of (h m (by simp)), ih fun m' hm' => h m' (by simp [hm'])⟩

theorem compat_entry_of {e : eqs} :
    ∀ (rs : List reg) (ls : List (rpair loc)), rs.length = ls.length →
      (∀ i (hr : i < rs.length) (hl : i < ls.length), ∃ l, ls[i] = .One l ∧
        ∀ q, EqSet.In q e.eqs1 → q.ereg = rs[i] → q.ekind = .Full ∧ q.eloc = l) →
      compat_entry rs ls e = true
  | [], [], _, _ => rfl
  | r :: rs, p :: ls, hlen, h => by
      obtain ⟨l, hp, hq⟩ := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hp hq
      subst hp
      simp only [compat_entry, Bool.and_eq_true]
      exact ⟨compat_left_of hq, compat_entry_of rs ls (by simpa using hlen) fun i hr hl =>
        h (i + 1) (by simp; omega) (by simp; omega)⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-! ## E2: the annotation at a node is the equations of its block -/

open CompCert4Lean.Allocator BudgetAnnotation in
/-- Every entry `annotation` records at node `n` is the start (`.1`) or end (`.2`) equations of
a non-entry block whose source is `n`. -/
theorem annotation_get {t : Trace} {ann : Lib.Maps.PTree.t eqs × Lib.Maps.PTree.t eqs}
    (h : annotation t = .ok ann) {origin : Array (List Nat)} (ho : rangeOrigins t = .ok origin)
    {n : RTL.node} :
    (∀ e, Lib.Maps.PTree.get n ann.1 = some e → ∃ idx b w, t.function.blocks[idx]? = some b ∧
      b.source = n ∧ idx ≠ t.function.entry ∧
      equationsOf t origin ((holdsAtBlocks t origin).1[idx]?.getD {})
        (t.liveness.before[idx]?.getD {}) w = .ok e) ∧
    (∀ e, Lib.Maps.PTree.get n ann.2 = some e → ∃ idx b w, t.function.blocks[idx]? = some b ∧
      b.source = n ∧ idx ≠ t.function.entry ∧
      equationsOf t origin ((holdsAtBlocks t origin).2[idx]?.getD {})
        (t.liveness.after[idx]?.getD {}) w = .ok e) := by
  let Inv : Lib.Maps.PTree.t eqs × Lib.Maps.PTree.t eqs → Prop := fun s =>
    (∀ e, Lib.Maps.PTree.get n s.1 = some e → ∃ idx b w, t.function.blocks[idx]? = some b ∧
      b.source = n ∧ idx ≠ t.function.entry ∧
      equationsOf t origin ((holdsAtBlocks t origin).1[idx]?.getD {})
        (t.liveness.before[idx]?.getD {}) w = .ok e) ∧
    (∀ e, Lib.Maps.PTree.get n s.2 = some e → ∃ idx b w, t.function.blocks[idx]? = some b ∧
      b.source = n ∧ idx ≠ t.function.entry ∧
      equationsOf t origin ((holdsAtBlocks t origin).2[idx]?.getD {})
        (t.liveness.after[idx]?.getD {}) w = .ok e)
  have hO : Outcome [] Inv (annotation t) := by
    have hinit : Inv (Lib.Maps.PTree.empty eqs, Lib.Maps.PTree.empty eqs) := by
      constructor <;> intro e he <;> erw [Lib.Maps.PTree.gempty] at he <;> cases he
    unfold annotation
    rw [ho]
    refine Outcome.bind (P := fun o => o = origin) rfl fun o hoo => ?_
    subst o
    split
    next start finish hsf =>
    refine Outcome.bind (P := Inv) ?_ fun v hv => Outcome.pure hv
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine Outcome.forIn Inv _ _ _ hinit ?_
    all_goals
        intro index hidxm st hst
        split
        · exact hst
        · next hne =>
          split
          · next block hblock =>
            have hok : ∀ (H : Holds) (live : IndexSet) (w : String), Outcome []
                (fun e => ∃ w, equationsOf t origin H live w = .ok e) (equationsOf t origin H live w) :=
              fun H live w => by
                obtain ⟨v, hv⟩ := AnnotationEdges.equationsOf_ok t origin H live w
                rw [hv]; exact ⟨w, hv⟩
            refine Outcome.bind (hok _ _ _) fun e1 ⟨w1, hv⟩ => ?_
            refine Outcome.bind (hok _ _ _) fun e2 ⟨w2, hv1⟩ => ?_
            refine Outcome.pure ?_
            have hidx : index ≠ t.function.entry := by simpa using hne
            constructor
            · intro e he
              erw [Lib.Maps.PTree.gsspec_proof] at he
              split at he
              · next hn _ => cases he; exact ⟨index, block, _, hblock, hn.symm, hidx, by rw [hsf]; exact hv⟩
              · exact hst.1 e he
            · intro e he
              erw [Lib.Maps.PTree.gsspec_proof] at he
              split at he
              · next hn _ => cases he; exact ⟨index, block, _, hblock, hn.symm, hidx, by rw [hsf]; exact hv1⟩
              · exact hst.2 e he
          · next hnone =>
            exfalso
            have hlt : index < t.function.blocks.size := by
              simp [Std.Legacy.Range.size, List.mem_range'] at hidxm; omega
            exact hnone _ (Array.getElem?_eq_getElem hlt)
  exact hO.of_ok h

/-! ## Holds at the end of a block with no single predecessor -/

open CompCert4Lean.Allocator BudgetAnnotation AnnotationEdges

/-- Blocks without a single predecessor start empty and end with their instructions' holds from
empty (or nothing). -/
def FinishInv (t : Trace) (origin : Array (List Nat)) (st fi : Array Holds) : Prop :=
  (∀ j, single t.function j = false → st[j]?.getD {} = {}) ∧
  ∀ (i : Nat) (bi : XBlock), t.function.blocks[i]? = some bi → single t.function i = false →
    fi[i]?.getD {} = {} ∨ fi[i]?.getD {} = bi.instructions.foldl (holdsStep origin) {}

theorem holdsAtBlocks_finish (t : Trace) (origin : Array (List Nat)) :
    FinishInv t origin (holdsAtBlocks t origin).1 (holdsAtBlocks t origin).2 := by
  unfold holdsAtBlocks
  simp only [Id.run_bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_all (fun (s : Array Holds × Array Holds × IndexSet × List Nat) =>
    FinishInv t origin s.1 s.2.1) _ _ ?_ _ ?_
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
          obtain ⟨_, hget⟩ := inner_loop (single t.function)
            (List.foldl (holdsStep origin) (st[index]?.getD ∅) block.instructions) block.successors st rest
          simp only [Id.run_bind]
          obtain ⟨hsA, hsB⟩ := hs
          refine ⟨?_, ?_⟩
          · intro j hj
            simp only [Id.run_pure, ForInStep.value]
            refine (hget j).trans ?_
            have : ¬ single t.function j = true := by rw [hj]; simp
            split
            · next h => exact absurd h.2.1 this
            · exact hsA j hj
          · intro i bi hbi hsi
            simp only [Id.run_pure, ForInStep.value]
            rw [Array.getElem?_setIfInBounds]
            by_cases hi : index = i
            · subst hi
              rw [hbi] at hblock; cases hblock
              split
              · rw [hsA index hsi]; by_cases hlt : index < fi.size <;> simp [hlt]
              · exact hsB index block hbi hsi
            · simp only [hi, ↓reduceIte]
              exact hsB i bi hbi hsi
        · exact hs
  · refine ⟨fun j _ => ?_, fun i bi _ _ => .inl ?_⟩ <;>
      simp only [Array.getElem?_replicate] <;> (try split) <;> rfl

/-! ## Origins are the range maps' keys -/

/-- Partial correctness of an `Except` computation: every successful result satisfies `P`. -/
def OkThen {α : Type} (P : α → Prop) (x : Except String α) : Prop := ∀ v, x = .ok v → P v

theorem OkThen.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Except String α}
    {f : α → Except String β} (hx : OkThen P x) (hf : ∀ a, P a → OkThen Q (f a)) :
    OkThen Q (x >>= f) := by
  intro v hv
  cases hc : x with
  | ok a => rw [hc] at hv; exact hf a (hx a hc) v hv
  | error e => rw [hc] at hv; cases hv

theorem OkThen.pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    OkThen P (Pure.pure a : Except String α) := fun v hv => by cases hv; exact h

theorem OkThen.throw {α : Type} {P : α → Prop} {m : String} :
    OkThen P (MonadExcept.throw m : Except String α) := fun v hv => by cases hv

theorem OkThen.forIn {γ β : Type} (inv : β → Prop) (f : γ → β → Except String (ForInStep β)) :
    ∀ (values : List γ) (init : β), inv init →
      (∀ value ∈ values, ∀ state, inv state → OkThen (fun step => inv step.value) (f value state)) →
      OkThen inv (ForIn.forIn values init f)
  | [], _, hinit, _ => fun v hv => by cases hv; exact hinit
  | value :: rest, init, hinit, h => by
      rw [List.forIn_cons]
      refine OkThen.bind (h value (by simp) init hinit) fun step hstep => ?_
      cases step with
      | done result => exact OkThen.pure hstep
      | yield result =>
          exact OkThen.forIn inv f rest result hstep fun other hother =>
            h other (by simp [hother])

open EntryPremises in
/-- A nonempty origin is a single key whose live-range map names the variable. -/
theorem origin_sound {t : Trace} {origin : Array (List Nat)} (ho : rangeOrigins t = .ok origin) :
    ∀ r l, origin[r]? = some l → l = [] ∨ ∃ k, l = [k] ∧ RangeOf t r k := by
  let Inv : Array (List Nat) → Prop := fun origin =>
    ∀ r l, origin[r]? = some l → l = [] ∨ ∃ k, l = [k] ∧ RangeOf t r k
  have hinit : Inv (Array.replicate t.function.variables.size []) := by
    intro r l hl
    rw [Array.getElem?_replicate] at hl
    split at hl
    · cases hl; exact .inl rfl
    · cases hl
  have hO : OkThen Inv (rangeOrigins t) := by
    unfold rangeOrigins
    refine OkThen.bind (OkThen.forIn Inv _ _ _ hinit fun m hm origin hinv => ?_)
      fun o ho => OkThen.pure ho
    refine OkThen.bind (OkThen.forIn Inv _ _ _ hinv fun p hp' origin hinv => ?_)
      fun o ho => OkThen.pure ho
    obtain ⟨key, index⟩ := p
    have hR : RangeOf t (rangeRoot t.ranges.parents index) key :=
      ⟨m, hm, index, Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp', rfl⟩
    dsimp only
    split
    · refine OkThen.pure fun r l hl => ?_
      simp only [ForInStep.value, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl
      split at hl
      · next he =>
        split at hl
        · cases hl; exact .inr ⟨key, rfl, he ▸ hR⟩
        · cases hl
      · exact hinv r l hl
    · split
      · exact OkThen.throw
      · exact OkThen.pure hinv
    · exact OkThen.pure hinv
  exact hO _ ho

end CompCert4Lean.Allocator.EntryObligation
