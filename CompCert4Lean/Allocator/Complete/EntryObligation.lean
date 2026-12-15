import CompCert4Lean.Allocator.Complete.EntryMoves
import CompCert4Lean.Allocator.Complete.EntryPremises

set_option autoImplicit false

/-!
# The entry obligation (completeness plan §5.8)

Discharges `BudgetObligation.entry` from the shared emitted-move lemma (`ParmoveTrack`), the
entry-block and entry-liveness premises (`EntryPremises`) and `SlotBlocks`.
-/

namespace CompCert4Lean.Allocator.Complete.EntryObligation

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

open CompCert4Lean.Allocator.Complete BudgetAnnotation in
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

open CompCert4Lean.Allocator.Complete BudgetAnnotation AnnotationEdges

/-- Blocks without a single predecessor start empty and end with their instructions' holds from
empty (or nothing). -/
def FinishInv (t : Trace) (origin : Array (List Nat)) (st fi : Array Holds) : Prop :=
  (∀ j, single t.function j = false → st[j]?.getD {} = {}) ∧
  ∀ (i : Nat) (bi : XBlock), t.function.blocks[i]? = some bi → single t.function i = false →
    fi[i]?.getD {} = {} ∨ fi[i]?.getD {} = blockHolds (holdsStep origin) (holdsClose t origin) bi {}

theorem holdsAtBlocks_finish (t : Trace) (origin : Array (List Nat)) :
    FinishInv t origin (holdsAtBlocks t origin).1 (holdsAtBlocks t origin).2 := by
  unfold holdsAtBlocks
  refine holdsTraversal_inv _ _ _ (FinishInv t origin) ?_ _ _ _ _ ?_
  · intro st fi index block hblock hs
    obtain ⟨_, hget⟩ := pushSingles_get t.function.blocks _ block.successors st
    obtain ⟨hsA, hsB⟩ := hs
    refine ⟨?_, ?_⟩
    · intro j hj
      refine (hget j).trans ?_
      have : ¬ single t.function j = true := by rw [hj]; simp
      split
      · next h => exact absurd h.2.1 this
      · exact hsA j hj
    · intro i bi hbi hsi
      simp only [Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds]
      by_cases hi : index = i
      · subst hi
        rw [hbi] at hblock; cases hblock
        split
        · rw [hsA index hsi]; by_cases hlt : index < fi.size <;> simp [hlt]
        · exact hsB index block hbi hsi
      · simp only [hi, ↓reduceIte]
        exact hsB i bi hbi hsi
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

open EntryPremises RangeOrigins in
/-- A variable is a live range of at most one RTL register. -/
theorem rangeOf_functional {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    {x k k' : Nat} (hk : RangeOf t x k) (hk' : RangeOf t x k') : k = k' := by
  obtain ⟨types, instrs, hs⟩ := trace_split h
  obtain ⟨owner, ho, hg⟩ := splitLiveRanges_owned hs
  have hmaps : ∀ m ∈ t.parameters :: List.flatMap (fun entry : RangeInfo =>
      [entry.before, entry.after, entry.uses, entry.definitions]) t.ranges.entries.toList,
      Good owner m := by
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hg
    · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hgj := ho.entries j
      rw [Array.getElem?_eq_getElem (by simpa using hj)] at hgj
      simp only [Option.getD_some, Array.getElem_toList] at hgj hm ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact hgj.1
      · exact hgj.2.1
      · exact hgj.2.2.1
      · exact hgj.2.2.2
  have own : ∀ k, RangeOf t x k → owner x = some k := by
    rintro k ⟨m, hm, i, hi, rfl⟩
    exact (owner_rangeRoot ho i).trans (hmaps m hm k i hi)
  have := (own k hk).symm.trans (own k' hk')
  simpa using this

/-! ## Holds through the entry block -/

open EntryPremises

/-- Every key `H` records for `x` satisfies `K x`. -/
def HoldsIn (H : Holds) (K : Nat → Nat → Prop) : Prop := ∀ x k, k ∈ H.getD x [] → K x k

theorem holdsIn_empty (K : Nat → Nat → Prop) : HoldsIn {} K := by
  intro x k hk; simp [Std.TreeMap.getD_emptyc] at hk

theorem setHolds_in {origin : Array (List Nat)} {H : Holds} {K : Nat → Nat → Prop} {x : Nat}
    {keys : List Nat} (hH : HoldsIn H K) (hk : ∀ k ∈ keys, K x k) :
    HoldsIn (setHolds origin x keys H) K := by
  intro y k hy
  unfold setHolds at hy
  split at hy
  · rw [Std.TreeMap.getD_map] at hy
    cases hg : H[y]? with
    | none => rw [hg] at hy; simp at hy
    | some held =>
        rw [hg] at hy
        simp only [Option.map_some, Option.getD_some, List.mem_filter] at hy
        exact hH y k (by rw [Std.TreeMap.getD_eq_getD_getElem?, hg]; exact hy.1)
  · rw [Std.TreeMap.getD_insert] at hy
    split at hy
    · next he => rw [Nat.compare_eq_eq] at he; subst he; exact hk k hy
    · exact hH y k hy

theorem holdsIn_close {t : Trace} {origin : Array (List Nat)} {b : XBlock} {H : Holds}
    {K : Nat → Nat → Prop} (hH : HoldsIn H K) : HoldsIn (holdsClose t origin b H) K := by
  intro y k hy
  unfold holdsClose at hy
  split at hy
  · exact hH y k hy
  · rw [Std.TreeMap.getD_map] at hy
    cases hg : H[y]? with
    | none => rw [hg] at hy; simp at hy
    | some held =>
        rw [hg] at hy
        simp only [Option.map_some, Option.getD_some] at hy
        refine hH y k ?_
        rw [Std.TreeMap.getD_eq_getD_getElem?, hg]
        split at hy
        · exact (List.mem_filter.1 hy).1
        · exact hy

theorem holdsOf_mem {origin : Array (List Nat)} {H : Holds} {x k : Nat}
    (h : k ∈ holdsOf origin H x) : (∃ l, origin[x]? = some l ∧ k ∈ l) ∨ k ∈ H.getD x [] := by
  unfold holdsOf at h
  split at h
  · next heq => exact .inl ⟨_, heq, h⟩
  · exact .inr h

/-- `x` has no origin. -/
def NoOrigin (origin : Array (List Nat)) (x : Nat) : Prop := ∀ l, origin[x]? = some l → l = []

theorem holdsOf_noOrigin {origin : Array (List Nat)} {H : Holds} {K : Nat → Nat → Prop} {x : Nat}
    (hH : HoldsIn H K) (hx : NoOrigin origin x) : ∀ k ∈ holdsOf origin H x, K x k := by
  intro k hk
  rcases holdsOf_mem hk with ⟨l, hl, hkl⟩ | h
  · rw [hx l hl] at hkl; cases hkl
  · exact hH x k h

theorem parmove_fold_in {origin : Array (List Nat)} {K : Nat → Nat → Prop} :
    ∀ (L : List (Nat × List Nat)) (H : Holds), HoldsIn H K → (∀ p ∈ L, ∀ k ∈ p.2, K p.1 k) →
      HoldsIn (L.foldl (fun holds (d, keys) => setHolds origin d keys holds) H) K
  | [], _, hH, _ => hH
  | p :: L, H, hH, hL => by
      simp only [List.foldl_cons]
      exact parmove_fold_in L _ (setHolds_in hH (hL p (by simp))) fun q hq => hL q (by simp [hq])

/-- With sources that have no origin, the entry moves leave no holds. -/
theorem entryCode_holds {origin : Array (List Nat)} (pairs : List (Nat × Nat)) (it ft : Nat) (e : RTL.node)
    (hs : ∀ p ∈ pairs, NoOrigin origin p.1) :
    HoldsIn ((entryCode pairs it ft ++ [XInstruction.branch e]).foldl (holdsStep origin) {}) fun _ _ => False := by
  have hb : ∀ H, HoldsIn H (fun _ _ => False) → HoldsIn (holdsStep origin H (.branch e)) fun _ _ => False :=
    fun H hH => hH
  unfold entryCode
  split
  · exact holdsIn_empty _
  · next s d =>
    simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
    refine hb _ (setHolds_in (holdsIn_empty _) ?_)
    exact holdsOf_noOrigin (K := fun _ _ => False) (holdsIn_empty _) (hs (s, d) (by simp))
  · simp only [List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
    refine hb _ (parmove_fold_in _ _ (holdsIn_empty _) ?_)
    intro p hp k hk
    obtain ⟨d, v, hdv, rfl⟩ : ∃ d v, (d, v) ∈ (pairs.map Prod.snd).zip
        ((pairs.map Prod.fst).map (holdsOf origin {})) ∧ p = (d, v) := ⟨p.1, p.2, hp, rfl⟩
    have hv := List.of_mem_zip hdv
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.1 hv.2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hsm
    exact holdsOf_noOrigin (K := fun _ _ => False) (holdsIn_empty _) (hs q hq) k hk

/-- The reload/spill entry block leaves only the parameter's origin key in the temporary. -/
theorem reloadSpill_holds {origin : Array (List Nat)} (s tmp d : Nat) (e : RTL.node) (hs : NoOrigin origin s)
    (ht : NoOrigin origin tmp) :
    HoldsIn ([XInstruction.reload s tmp, .spill tmp d, .branch e].foldl (holdsStep origin) {})
      fun x k => x = tmp ∧ ∃ l, origin[d]? = some l ∧ k ∈ l := by
  simp only [List.foldl_cons, List.foldl_nil]
  show HoldsIn (holdsStep origin (holdsStep origin (holdsStep origin {} (.reload s tmp)) (.spill tmp d)) (.branch e)) _
  have h1 : HoldsIn (holdsStep origin {} (.reload s tmp)) fun _ _ => False :=
    setHolds_in (holdsIn_empty _) (holdsOf_noOrigin (K := fun _ _ => False) (holdsIn_empty _) hs)
  have h2 : HoldsIn (setHolds origin d [] (holdsStep origin {} (.reload s tmp))) fun _ _ => False :=
    setHolds_in h1 (by simp)
  refine setHolds_in (fun x k hk => (h2 x k hk).elim) ?_
  intro k hk
  rcases List.mem_append.1 hk with hk | hk
  · exact (holdsOf_noOrigin h2 ht k hk).elim
  · rcases holdsOf_mem (List.mem_filter.1 hk).1 with ⟨l, hl, hkl⟩ | h
    · exact ⟨rfl, l, hl, hkl⟩
    · exact (h2 d k h).elim

/-! ## The equations at the RTL entry -/

open EntryPremises BudgetObligations in
/-- The equations the annotation requires at the RTL entry node are those of the variables live at
the start of the entry block's successor, at their colors, for the keys they hold. -/
theorem entry_start_eqs {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (A : Annotated cfg context f) (eb : EntryBlock cfg f A.trace) :
    ∀ q, EqSet.In q (A.before f.fn_entrypoint).eqs1 →
      ∃ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∃ l,
        A.trace.coloring.locations[x]? = some l ∧
        ∃ key ∈ holdsOf A.origin ((holdsAtBlocks A.trace A.origin).1[eb.successor]?.getD {}) x,
          q = AnnotationEdges.eqOf key l := by
  intro q hq
  unfold Annotated.before at hq
  cases hg : Lib.Maps.PTree.get f.fn_entrypoint A.ann.1 with
  | none => rw [hg] at hq; exact False.elim (EqSet.empty_1 q hq)
  | some e =>
      rw [hg] at hq
      obtain ⟨idx, b, w, hb, hsrc, _, he⟩ := (annotation_get A.ann_ok A.origin_ok).1 e hg
      have hidx := eb.sources_unique idx eb.successor b eb.successorBlock hb eb.successor_get
        (hsrc.trans eb.successor_source.symm)
      subst hidx
      exact (AnnotationEdges.equationsOf_spec _ _ _ _ _ _ he q).1 hq

/-! ## Holds keys are origin keys -/

/-- `k` is a key of some range root. -/
def Label (origin : Array (List Nat)) (k : Nat) : Prop := ∃ w : Nat, k ∈ origin[w]?.getD []

theorem holdsOf_label {origin : Array (List Nat)} {H : Holds} {x k : Nat}
    (hH : HoldsIn H fun _ k => Label origin k) (hk : k ∈ holdsOf origin H x) : Label origin k := by
  rcases holdsOf_mem hk with ⟨l, hl, hkl⟩ | h
  · exact ⟨x, by rw [hl]; exact hkl⟩
  · exact hH x k h

theorem list_fold_in {origin : Array (List Nat)} {K : Nat → Nat → Prop} :
    ∀ (L : List Nat) (H : Holds), HoldsIn H K →
      HoldsIn (L.foldl (fun holds d => setHolds origin d [] holds) H) K
  | [], _, hH => hH
  | d :: L, H, hH => by
      simp only [List.foldl_cons]
      exact list_fold_in L _ (setHolds_in hH (by simp))

theorem holdsStep_label {origin : Array (List Nat)} {H : Holds} (ins : XInstruction)
    (hH : HoldsIn H fun _ k => Label origin k) :
    HoldsIn (holdsStep origin H ins) fun _ k => Label origin k := by
  cases ins with
  | move s d | reload s d => exact setHolds_in hH fun k hk => holdsOf_label hH hk
  | spill t v =>
      simp only [holdsStep]
      have h1 := setHolds_in (origin := origin) (x := v) (keys := []) hH (by simp)
      refine setHolds_in h1 fun k hk => ?_
      rcases List.mem_append.1 hk with hk | hk
      · exact holdsOf_label h1 hk
      · exact holdsOf_label h1 (List.mem_filter.1 hk).1
  | parmove sources destinations _ _ =>
      simp only [holdsStep]
      refine parmove_fold_in _ _ hH fun p hp k hk => ?_
      obtain ⟨-, h2⟩ := List.of_mem_zip hp
      obtain ⟨src, -, he⟩ := List.mem_map.1 h2
      exact holdsOf_label hH (he ▸ hk)
  | op _ _ d | load _ _ _ d => exact setHolds_in hH (by simp)
  | call _ _ _ results => exact list_fold_in _ _ hH
  | builtin _ _ result => exact list_fold_in _ _ hH
  | store | tailcall | cond | jumptable | ret | branch => exact hH

theorem blockHolds_label {t : Trace} {origin : Array (List Nat)} (b : XBlock) {H : Holds}
    (hH : HoldsIn H fun _ k => Label origin k) :
    HoldsIn (blockHolds (holdsStep origin) (holdsClose t origin) b H) fun _ k => Label origin k := by
  unfold blockHolds
  refine holdsIn_close ?_
  induction b.instructions generalizing H with
  | nil => exact hH
  | cons ins rest ih => exact ih (holdsStep_label ins hH)

/-- Every key the annotation's holds record, at a block's start or end, is a range root's key. -/
theorem holdsAtBlocks_keys (t : Trace) (origin : Array (List Nat)) (i z k : Nat)
    (h : k ∈ ((holdsAtBlocks t origin).1[i]?.getD {}).getD z [] ∨
      k ∈ ((holdsAtBlocks t origin).2[i]?.getD {}).getD z []) :
    ∃ w : Nat, k ∈ origin[w]?.getD [] := by
  let L : Nat → Nat → Prop := fun _ k => Label origin k
  have hinv : (∀ i : Nat, HoldsIn ((holdsAtBlocks t origin).1[i]?.getD {}) L) ∧
      ∀ i : Nat, HoldsIn ((holdsAtBlocks t origin).2[i]?.getD {}) L := by
    unfold holdsAtBlocks
    refine holdsTraversal_inv _ _ _ (fun st fi => (∀ i : Nat, HoldsIn (st[i]?.getD {}) L) ∧
      ∀ i : Nat, HoldsIn (fi[i]?.getD {}) L) ?_ _ _ _ _ ?_
    · intro st fi index block _ ⟨hst, hfi⟩
      have hout := blockHolds_label (t := t) block (hst index)
      obtain ⟨_, hget⟩ := pushSingles_get t.function.blocks
        (blockHolds (holdsStep origin) (holdsClose t origin) block (st[index]?.getD {}))
        block.successors st
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [hget j]; split
        · exact hout
        · exact hst j
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        split
        · split
          · exact hout
          · exact holdsIn_empty L
        · exact hfi j
    · exact ⟨fun j => by simp only [Array.getElem?_replicate]; split <;> exact holdsIn_empty L,
        fun j => by simp only [Array.getElem?_replicate]; split <;> exact holdsIn_empty L⟩
  rcases h with h | h
  · exact hinv.1 i z k h
  · exact hinv.2 i z k h

open EntryPremises LivenessSound in
/-- The holds at the start of the entry block's successor are within what the entry block's
instructions produce from empty. -/
theorem succ_holdsIn {cfg : Config.CompilerConfig} {f : RTL.function} {t : Trace}
    (origin : Array (List Nat)) (hpred : PredWF t.function) (eb : EntryBlock cfg f t)
    (hpreds : eb.block.predecessors = []) {K : Nat → Nat → Prop}
    (hK : HoldsIn (eb.block.instructions.foldl (holdsStep origin) {}) K) :
    HoldsIn ((holdsAtBlocks t origin).1[eb.successor]?.getD {}) K := by
  have hspec := holdsAtBlocks_spec t origin hpred
  cases hs : single t.function eb.successor with
  | false => rw [hspec.2.2.1 _ hs]; exact holdsIn_empty K
  | true =>
      rw [hspec.2.2.2 _ _ eb.block eb.block_get (by rw [eb.block_successors]; simp) hs]
      have hse : single t.function t.function.entry = false := by
        simp [single, eb.block_get, hpreds]
      rcases (holdsAtBlocks_finish t origin).2 _ eb.block eb.block_get hse with h | h
      · rw [h]; exact holdsIn_empty K
      · rw [h]; exact holdsIn_close hK

/-! ## Parameter location types -/

theorem subtype_refl (ty : typ) : subtype ty ty = true := by cases ty <;> rfl

theorem elf64_types : ∀ (tys : List typ) (ir fr ofs : Foundation.Numbers.Rocq.Coq.Z) (i : Nat) (l : loc),
    (X86.Conventions1.loc_arguments_elf64 tys ir fr ofs)[i]? = some (.One l) →
      ∃ ty, tys[i]? = some ty ∧ ((∃ m, l = .R m) ∨ ∃ o, l = .S .Outgoing o ty)
  | [], _, _, _, i, l, h => by simp [X86.Conventions1.loc_arguments_elf64] at h
  | ty :: tys, ir, fr, ofs, i, l, h => by
      simp only [X86.Conventions1.loc_arguments_elf64] at h
      cases i with
      | zero =>
          refine ⟨ty, rfl, ?_⟩
          cases ty <;> simp only at h <;> split at h <;>
            simp only [List.getElem?_cons_zero, Option.some.injEq, rpair.One.injEq] at h <;>
            subst h <;> simp
      | succ i =>
          cases ty <;> simp only at h <;> split at h <;>
            simp only [List.getElem?_cons_succ] at h <;>
            exact elf64_types tys _ _ _ i l h

/-- Under System V, parameter `i`'s location can hold its signature type. -/
theorem param_loc_type (cfg : Config.CompilerConfig) (sg : signature)
    (hwin : X86_64.Archi.win64 cfg = false) (i : Nat) (l : loc)
    (h : (Conventions.loc_parameters cfg sg)[i]? = some (.One l)) :
    ∃ ty, (proj_sig_args sg)[i]? = some ty ∧ subtype ty (Loc.type l) = true := by
  simp only [Conventions.loc_parameters, List.getElem?_map] at h
  cases ha : (X86.Conventions1.loc_arguments cfg sg)[i]? with
  | none => erw [ha] at h; cases h
  | some p =>
      erw [ha] at h
      simp only [Option.map_some, Option.some.injEq] at h
      cases p with
      | Twolong _ _ => cases h
      | One a =>
          simp only [map_rpair, rpair.One.injEq] at h
          have ha' : (X86.Conventions1.loc_arguments_elf64 (proj_sig_args sg) .Z0 .Z0 .Z0)[i]? =
              some (.One a) := by
            simpa [X86.Conventions1.loc_arguments, hwin, X86_64.Archi.ptr64] using ha
          obtain ⟨ty, hty, hl⟩ := elf64_types _ _ _ _ i a ha'
          refine ⟨ty, hty, ?_⟩
          rcases hl with ⟨m, rfl⟩ | ⟨o, rfl⟩
          · subst h
            cases m <;> cases ty <;> rfl
          · subst h
            exact subtype_refl ty

/-! ## Tracking through the entry moves -/

open EntryMoves

theorem locEqual_iff {a b : loc} : locEqual a b = true ↔ a = b := by
  unfold locEqual
  cases h : Loc.eq a b with
  | left e => simp [e]
  | right e => simp [e]

theorem parPre_of_diff {srcs dsts : List loc} {l : loc} (h : ∀ d ∈ dsts, Loc.diff l d) :
    parPre srcs dsts l = l := by
  unfold parPre
  have : dsts.findIdx? (fun d => locEqual d l) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro d hd
    rw [Bool.eq_false_iff]
    intro he
    exact Loc.diff_not_eq _ _ (h d hd) (locEqual_iff.1 he).symm
  rw [this]

theorem parPre_mem_dst {srcs dsts : List loc} (hlen : srcs.length = dsts.length) {l : loc}
    (hl : l ∈ dsts) : parPre srcs dsts l ∈ srcs := by
  unfold parPre
  split
  · next i hi =>
    have hlt : i < dsts.length := (List.findIdx?_eq_some_iff_getElem.1 hi).1
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  · next hn =>
    rw [List.findIdx?_eq_none_iff] at hn
    exact absurd (hn l hl) (by simp [locEqual_iff.2 rfl])

theorem parPre_dst {srcs dsts : List loc} (hlen : srcs.length = dsts.length)
    (hd : dsts.Pairwise Loc.diff) (i : Nat) (hi : i < dsts.length) :
    parPre srcs dsts dsts[i] = srcs[i]'(by omega) := by
  unfold parPre
  have : dsts.findIdx? (fun d => locEqual d dsts[i]) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, locEqual_iff.2 rfl, fun j hj he => ?_⟩
    have := List.pairwise_iff_getElem.1 hd j i (by omega) hi hj
    exact Loc.diff_not_eq _ _ this (locEqual_iff.1 he)
  rw [this]
  simp [List.getElem?_eq_getElem (show i < srcs.length by omega)]

/-- Tracking through moves that `TracksAs` describes leaves equations renamed by `parPre`, and
none in a register destroyed at function entry when the sources avoid them. -/
theorem track_entry {env : RTLtyping.regenv} {srcs dsts : List loc} {it ft : mreg} {slot : Nat}
    {code : List LTL.instruction} (hT : TracksAs env srcs dsts it ft slot code)
    (hlen : srcs.length = dsts.length)
    (hsrcs : ∀ s ∈ srcs, ∀ m ∈ destroyed_at_function_entry, Loc.diff (.R m) s)
    {E : eqs} (hE : ParSafe env srcs dsts it ft slot E) :
    ∃ mv M, (∀ (accu : List move) (rest : List LTL.instruction),
      extract_moves_ext accu (code ++ rest) = extract_moves_ext (mv.reverse ++ accu) rest) ∧
      track_moves env mv E = some M ∧
      (∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
        q'.ekind = q.ekind ∧ q'.eloc = parPre srcs dsts q.eloc) ∧
      can_undef destroyed_at_function_entry M = true := by
  obtain ⟨mv, hex, htr⟩ := hT
  obtain ⟨M, hM, hren⟩ := htr E hE
  refine ⟨mv, M, hex, hM, hren, can_undef_of fun m hm q' hq' => ?_⟩
  obtain ⟨q, hq, _, _, hloc⟩ := hren q' hq'
  rw [hloc]
  rcases hE q hq with ⟨i, hi, hs, heq, _, _⟩ | ⟨hdiff, hav⟩
  · exact hsrcs _ (parPre_mem_dst hlen (heq ▸ List.getElem_mem hi)) m hm
  · rw [parPre_of_diff hdiff]
    simp only [destroyed_at_function_entry, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Loc.diff_sym _ _ hav.2.2.1
    · exact Loc.diff_sym _ _ hav.2.2.2.1

open EntryPremises BudgetObligations ColoringSound in
/-- Each equation at the RTL entry sits at the color of a variable live at the successor's start,
for a key the variable is a live range of, or one the successor's holds give it. -/
theorem entry_eq_class {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : RTL.function} (A : Annotated cfg context f) (eb : EntryBlock cfg f A.trace)
    {K : Nat → Nat → Prop}
    (hK : HoldsIn ((holdsAtBlocks A.trace A.origin).1[eb.successor]?.getD {}) K) :
    ∀ q, EqSet.In q (A.before f.fn_entrypoint).eqs1 →
      ∃ x ∈ A.trace.liveness.before[eb.successor]?.getD {}, ∃ key,
        x < A.trace.coloring.locations.size ∧
        q = AnnotationEdges.eqOf key (locOf A.trace.coloring x) ∧
        (RangeOf A.trace x key ∨ K x key) := by
  intro q hq
  obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := entry_start_eqs A eb q hq
  have hlt : x < A.trace.coloring.locations.size := (Array.getElem?_eq_some_iff.1 hl).1
  have hloc : locOf A.trace.coloring x = l := by simp [locOf, hl]
  refine ⟨x, hx, key, hlt, by rw [hloc], ?_⟩
  rcases holdsOf_mem hkey with ⟨o, ho, hko⟩ | h
  · rcases origin_sound A.origin_ok x o ho with rfl | ⟨k, rfl, hk⟩
    · cases hko
    · simp only [List.mem_singleton] at hko; subst hko; exact .inl hk
  · exact .inr (hK x key h)

/-- The entry obligation from moves tracked with a renaming `ρ` that sends every parameter
equation to the parameter's location and nothing into a register destroyed at entry. -/
theorem entry_finish {cfg : Config.CompilerConfig} {f : RTL.function} {tf : LTL.function}
    {env : RTLtyping.regenv} {code : List LTL.instruction} {mv' : List move} {E M : eqs}
    {ρ : loc → loc}
    (htarget : Lib.Maps.PTree.get tf.fn_entrypoint tf.fn_code = some (code ++ [.Lbranch f.fn_entrypoint]))
    (hex : ∀ (accu : List move) (rest : List LTL.instruction),
      extract_moves_ext accu (code ++ rest) = extract_moves_ext (mv'.reverse ++ accu) rest)
    (hM : track_moves env mv' E = some M)
    (hren : ∀ q', EqSet.In q' M.eqs1 → ∃ q, EqSet.In q E.eqs1 ∧ q'.ereg = q.ereg ∧
      q'.ekind = q.ekind ∧ q'.eloc = ρ q.eloc)
    (hcan : ∀ q, EqSet.In q E.eqs1 → ∀ m ∈ destroyed_at_function_entry, Loc.diff (.R m) (ρ q.eloc))
    (hlenp : f.fn_params.length = (Conventions.loc_parameters cfg f.fn_sig).length)
    (hc : ∀ q, EqSet.In q E.eqs1 → q.ekind = .Full ∧ ∀ k (hk : k < f.fn_params.length),
      q.ereg = f.fn_params[k] → ∃ l, (Conventions.loc_parameters cfg f.fn_sig)[k]? = some (.One l) ∧
        ρ q.eloc = l)
    (hone : ∀ k (hk : k < (Conventions.loc_parameters cfg f.fn_sig).length), ∃ l,
      (Conventions.loc_parameters cfg f.fn_sig)[k] = .One l) :
    ∀ mv, pair_entrypoints f tf = some mv → ∃ M, track_moves env mv E = some M ∧
      (compat_entry f.fn_params (Conventions.loc_parameters cfg f.fn_sig) M &&
        can_undef destroyed_at_function_entry M) = true := by
  intro mv hmv
  have hmv' : mv = mv' := by
    unfold pair_entrypoints at hmv
    rw [htarget] at hmv
    simp only at hmv
    have h1 := hex [] [.Lbranch f.fn_entrypoint]
    simp only [extract_moves_ext] at h1
    erw [h1] at hmv
    simp only [check_succ] at hmv
    cases h : Lib.Coqlib.peq f.fn_entrypoint f.fn_entrypoint with
    | right hn => exact absurd rfl hn
    | left _ =>
        simp only [h] at hmv
        simp at hmv
        exact (Option.some.inj hmv.2).symm
  subst hmv'
  refine ⟨M, hM, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨compat_entry_of _ _ hlenp fun k hr hl => ?_, can_undef_of fun m hm q' hq' => ?_⟩
  · obtain ⟨l, hl'⟩ := hone k hl
    refine ⟨l, hl', fun q' hq' hreg => ?_⟩
    obtain ⟨q, hq, hrq, hk, hloc⟩ := hren q' hq'
    obtain ⟨hfull, hpar⟩ := hc q hq
    obtain ⟨l2, hl2, hpl⟩ := hpar k hr (hrq ▸ hreg)
    rw [List.getElem?_eq_getElem hl, hl'] at hl2
    cases hl2
    exact ⟨hk.trans hfull, hloc.trans hpl⟩
  · obtain ⟨q, hq, _, _, hloc⟩ := hren q' hq'
    rw [hloc]; exact hcan q hq m hm

end CompCert4Lean.Allocator.Complete.EntryObligation
