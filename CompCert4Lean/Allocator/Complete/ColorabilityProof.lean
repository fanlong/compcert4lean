import CompCert4Lean.Allocator.Complete.Coloring

/-!
# Colorability of unspillable temporaries (plan §2)

This file proves the parts of plan §2 that hold for the allocator as written.

* **Select phase (§2.1, last step).** `selectBound` is an executable condition on the coloring
  state handed to `assignColors`. For every unspillable node on the select stack it bounds the
  distinct range representatives that can occupy one of its candidate registers. Those are the
  precolored neighbours fixed to a candidate register, and the same-class neighbours coloured
  earlier. `assignColors_no_unspillable_error` shows that under `selectBound`, `assignColors`
  never fails with "unspillable temporary has no available machine register". The argument is
  pigeonhole: each blocked register is the colour of a distinct candidate.
* **Reservations (§2.2).** `reservedAdmissible` is `reservedWellFormed`. Every admitted context
  leaves all nine preferred integer registers and all sixteen float registers allocatable
  (`registerPool_length_of_reservedWellFormed`).

What remains for §2.1 (design at the end of the file) is to show that the IRC worklist phase
(`colorWorklists`) produces states satisfying `selectBound` under `builtinFits`. `selectBound` is
checked on every allocation round by `--unspillable-demand`, so that obligation is tested on the
corpus.
-/

namespace CompCert4Lean.Allocator.Complete.Colorability

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open Common.AST Backend.Locations X86.Machregs

/-! ## Registers -/

instance instDecEqMreg : DecidableEq mreg := fun a b =>
  match mreg_eq a b with
  | .left h => isTrue h
  | .right h => isFalse h

theorem regEqual_iff (a b : mreg) : regEqual a b = true ↔ a = b := by
  unfold regEqual
  cases mreg_eq a b with
  | left h => simp [h]
  | right h => simp [h]

theorem locDisjoint_R_eq {r : mreg} {l : loc} (h : locDisjoint (.R r) l = false) : l = .R r := by
  unfold locDisjoint at h
  split at h
  · cases h
  · next hnd _ =>
      cases l with
      | R r' =>
          have : r = r' := Classical.byContradiction fun hne => hnd hne
          rw [this]
      | S s d t => exact absurd trivial hnd

/-- Registers `assignColors` may give a node of class `classId` (stack class `2` gets none). -/
def selectPool (context : AllocationContext) (classId : Nat) : List mreg :=
  if classId == 2 then [] else registerPool context classId

theorem nodeClass_lt (function : XFunction) (graph : Interference) (index : Nat) :
    nodeClass function graph index < 3 := by
  unfold nodeClass
  have hm : ∀ r, machineClass r < 3 := by intro r; cases r <;> decide
  have hr : ∀ t, registerClass t < 3 := by intro t; cases t <;> decide
  split
  · exact hm _
  · split
    · decide
    · exact hr _

private theorem mem_available {context : AllocationContext} {registers : List mreg} {r : mreg}
    (h : r ∈ available context registers) : r ∈ registers := by
  unfold available at h
  exact (List.mem_filter.mp h).1

theorem mem_selectPool_zero {context : AllocationContext} {r : mreg}
    (h : r ∈ selectPool context 0) : r ∈ integerPreferred ++ integerRemaining := by
  simp only [selectPool, registerPool, preferredRegisters, remainingRegisters] at h
  simp only [List.mem_append] at h ⊢
  simp at h
  rcases h with h | h
  · exact .inl (mem_available h)
  · exact .inr (mem_available h)

theorem mem_selectPool_one {context : AllocationContext} {r : mreg}
    (h : r ∈ selectPool context 1) : r ∈ floatRegisters := by
  simp only [selectPool, registerPool, preferredRegisters, remainingRegisters] at h
  simp at h
  rcases h with h | h
  · exact mem_available h
  · simp [available] at h

/-- Pools of distinct classes are disjoint. -/
theorem selectPool_class_eq {context : AllocationContext} {a b : Nat} {r : mreg}
    (ha : a < 3) (hb : b < 3) (hra : r ∈ selectPool context a) (hrb : r ∈ selectPool context b) :
    a = b := by
  have disj : ∀ r, r ∈ integerPreferred ++ integerRemaining → r ∈ floatRegisters → False := by
    intro r h1 h2; cases r <;> simp [integerPreferred, integerRemaining, floatRegisters] at h1 h2
  match a, b, ha, hb with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 0, 1, _, _ => exact (disj r (mem_selectPool_zero hra) (mem_selectPool_one hrb)).elim
  | 1, 0, _, _ => exact (disj r (mem_selectPool_zero hrb) (mem_selectPool_one hra)).elim
  | 2, _, _, _ => simp [selectPool] at hra
  | 0, 2, _, _ => simp [selectPool] at hrb
  | 1, 2, _, _ => simp [selectPool] at hrb

theorem selectPool_nodup (context : AllocationContext) (classId : Nat) :
    (selectPool context classId).Nodup := by
  unfold selectPool registerPool preferredRegisters remainingRegisters available
  split
  · exact List.nodup_nil
  · split
    · rw [← List.filter_append]
      exact (show (integerPreferred ++ integerRemaining).Nodup by decide).filter _
    · rw [← List.filter_append]
      exact (show (floatRegisters ++ []).Nodup by decide).filter _

/-! ## The select-phase bound -/

/-- `v` can hold a register that is a candidate for a node of class `classId`, given that the
nodes in `pre` are already coloured. -/
def blocks (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (pre : List Nat) (classId : Nat) (v : Nat) : Bool :=
  (pre.contains v && nodeClass function state.graph v == classId) ||
    (match (variableInfo function v).fixed with
     | some (.R r) => (selectPool context classId).any (regEqual r)
     | _ => false)

/-- Distinct range representatives adjacent to `index` that may block one of its registers. -/
def candidates (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (pre : List Nat) (index : Nat) : List Nat :=
  ((((state.graph.adjacency[index]?.getD {}).toList).map (rangeRoot state.parents)).eraseDups).filter
    (blocks context function state pre (nodeClass function state.graph index))

/-- The bound for the remaining stack `rest`, after the nodes `pre` (in any order). -/
def selectBoundAux (context : AllocationContext) (function : XFunction) (state : ColoringState) :
    List Nat → List Nat → Bool
  | _, [] => true
  | pre, index :: rest =>
      (!(state.graph.costs[index]?.getD {}).unspillable ||
        (nodeClass function state.graph index != 2 &&
          decide ((candidates context function state pre index).length <
            (selectPool context (nodeClass function state.graph index)).length))) &&
        selectBoundAux context function state (index :: pre) rest

/-- Every unspillable node on the select stack has fewer blocking candidates than registers. -/
def selectBound (context : AllocationContext) (function : XFunction) (state : ColoringState) : Bool :=
  selectBoundAux context function state [] state.stack

/-! ## `lowestSlot` never produces a register -/

/-- A stack location of the given type, or nothing yet. -/
def StackOrNone (type : typ) (o : Option loc) : Prop :=
  o = none ∨ ∃ d, o = some (loc.S .Local d type)

private theorem forIn_id_fst {α β : Type} (P : Option loc → Prop) (l : List α)
    (init : Option loc × β) (f : α → Option loc × β → Id (ForInStep (Option loc × β)))
    (h0 : P init.1) (hf : ∀ x s, P s.1 → P (f x s).run.value.1) :
    P (forIn (m := Id) l init f).run.1 := by
  induction l generalizing init with
  | nil => simpa using h0
  | cons x rest ih =>
      have hx := hf x init h0
      simp only [List.forIn_cons, Id.run_bind]
      cases hstep : (f x init).run with
      | done s' => simp [hstep, ForInStep.value] at hx ⊢; exact hx
      | yield s' => simp [hstep, ForInStep.value] at hx ⊢; exact ih s' hx

theorem lowestSlot_isStack (conflicts : List loc) (type : typ) :
    ∃ d, lowestSlot conflicts type = .S .Local d type := by
  unfold lowestSlot
  simp only [Id.run_bind]
  split
  next r heq =>
    have key := heq ▸ forIn_id_fst (StackOrNone type) _ ((none : Option loc), (0 : Nat)) _
      (Or.inl rfl) (by
        intro x s _
        by_cases hc : s.snd + slotWords type ≤ x.fst
        · simp [hc, ForInStep.value, StackOrNone]
        · simp [hc, ForInStep.value, StackOrNone])
    rcases key with h | ⟨d, h⟩
    · cases h
    · cases h; exact ⟨d, rfl⟩
  next heq => exact ⟨_, rfl⟩

/-! ## A loop invariant for `forIn` in `Except` -/

/-- `Q` holds of every element of `l`, given the elements before it (most recent first). -/
def AllWith {α : Type} (Q : List α → α → Prop) : List α → List α → Prop
  | _, [] => True
  | pre, x :: rest => Q pre x ∧ AllWith Q (x :: pre) rest

theorem forIn_except_avoid {α σ ε : Type} (bad : ε → Prop) (Q : List α → α → Prop)
    (P : List α → σ → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ pre x s, P pre s → Q pre x →
      (∀ e, g x s = .error e → ¬ bad e) ∧ (∀ s', g x s = .ok (.yield s') → P (x :: pre) s')) :
    ∀ (l : List α) (pre : List α) (s : σ), P pre s → AllWith Q pre l →
      ∀ e, forIn l s g = .error e → ¬ bad e
  | [], _, s, _, _, e, h => by simp [List.forIn_nil] at h; cases h
  | x :: rest, pre, s, hP, ⟨hQ, hrest⟩, e, h => by
      rw [List.forIn_cons] at h
      obtain ⟨herr, hyield⟩ := hstep pre x s hP hQ
      cases hg : g x s with
      | error e' =>
          rw [hg] at h
          have : e' = e := by cases h; rfl
          subst this
          exact herr _ hg
      | ok step =>
          rw [hg] at h
          cases step with
          | done s' => cases h
          | yield s' =>
              exact forIn_except_avoid bad Q P g hstep rest (x :: pre) s' (hyield s' hg) hrest e h

/-- Errors of a `forIn` whose body only fails with errors satisfying `allowed`. -/
theorem forIn_except_only {α σ ε : Type} (allowed : ε → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ x s e, g x s = .error e → allowed e) :
    ∀ (l : List α) (s : σ) e, forIn l s g = .error e → allowed e
  | [], s, e, h => by simp [List.forIn_nil] at h; cases h
  | x :: rest, s, e, h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e' =>
          rw [hg] at h
          have : e' = e := by cases h; rfl
          subst this
          exact hstep x s _ hg
      | ok step =>
          rw [hg] at h
          cases step with
          | done s' => cases h
          | yield s' => exact forIn_except_only allowed g hstep rest s' e h

/-! ## The select phase -/

/-- The message `assignColors` uses when an unspillable node gets no register. -/
def unspillableError : String := "unspillable temporary has no available machine register"

/-- Registers held so far: only by nodes already processed (in their class pool) or by
precolored nodes (their fixed register). -/
def ColorsInv (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (pre : List Nat) (colors : Array (Option loc)) : Prop :=
  ∀ v r, colors[v]? = some (some (.R r)) →
    (v ∈ pre ∧ r ∈ selectPool context (nodeClass function state.graph v)) ∨
      (variableInfo function v).fixed = some (.R r)

def headBound (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (pre : List Nat) (index : Nat) : Bool :=
  !(state.graph.costs[index]?.getD {}).unspillable ||
    (nodeClass function state.graph index != 2 &&
      decide ((candidates context function state pre index).length <
        (selectPool context (nodeClass function state.graph index)).length))

theorem selectBoundAux_allWith (context : AllocationContext) (function : XFunction)
    (state : ColoringState) :
    ∀ (pre l : List Nat), selectBoundAux context function state pre l = true →
      AllWith (fun pre x => headBound context function state pre x = true) pre l
  | _, [] => fun _ => trivial
  | pre, x :: rest => by
      intro h
      simp only [selectBoundAux, Bool.and_eq_true] at h
      exact ⟨h.1, selectBoundAux_allWith context function state (x :: pre) rest h.2⟩

theorem colorsInv_set_R {context : AllocationContext} {function : XFunction}
    {state : ColoringState} {pre : List Nat} {colors : Array (Option loc)} {x : Nat} {r : mreg}
    (hinv : ColorsInv context function state pre colors)
    (hr : r ∈ selectPool context (nodeClass function state.graph x)) :
    ColorsInv context function state (x :: pre) (colors.set! x (some (.R r))) := by
  intro v r' hv
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hv
  by_cases hxv : x = v
  · subst hxv
    simp only [ite_true] at hv
    split at hv
    · cases hv; exact .inl ⟨List.mem_cons_self, hr⟩
    · cases hv
  · simp only [hxv, ite_false] at hv
    rcases hinv v r' hv with ⟨hpre, hpool⟩ | hfix
    · exact .inl ⟨List.mem_cons_of_mem _ hpre, hpool⟩
    · exact .inr hfix

theorem colorsInv_set_other {context : AllocationContext} {function : XFunction}
    {state : ColoringState} {pre : List Nat} {colors : Array (Option loc)} {x : Nat} {l : loc}
    (hinv : ColorsInv context function state pre colors) (hl : ∀ r, l ≠ .R r) :
    ColorsInv context function state (x :: pre) (colors.set! x (some l)) := by
  intro v r' hv
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hv
  by_cases hxv : x = v
  · subst hxv
    simp only [ite_true] at hv
    split at hv
    · cases hv; exact (hl r' rfl).elim
    · cases hv
  · simp only [hxv, ite_false] at hv
    rcases hinv v r' hv with ⟨hpre, hpool⟩ | hfix
    · exact .inl ⟨List.mem_cons_of_mem _ hpre, hpool⟩
    · exact .inr hfix

theorem colorsInv_init (context : AllocationContext) (function : XFunction) (state : ColoringState) :
    ColorsInv context function state [] (function.variables.map Variable.fixed) := by
  intro v r hv
  right
  rw [Array.getElem?_map] at hv
  unfold variableInfo
  cases hvar : function.variables[v]? with
  | none => rw [hvar] at hv; cases hv
  | some var => rw [hvar] at hv; simp at hv; simp [hv]

/-- The register (if any) held by `v`. -/
def colorReg (colors : Array (Option loc)) (v : Nat) : Option mreg :=
  match colors[v]? with
  | some (some (.R r)) => some r
  | _ => none

/-- Locations of the neighbours of `index`, as `assignColors` computes them. -/
def conflictsOf (state : ColoringState) (colors : Array (Option loc)) (index : Nat) : List loc :=
  List.filterMap (fun neighbor => colors[rangeRoot state.parents neighbor]?.join)
    ((state.graph.adjacency[index]?.getD {}).toList)

/-- The pigeonhole step: under the bound, some register of the pool is free. -/
theorem free_register_exists {context : AllocationContext} {function : XFunction}
    {state : ColoringState} {pre : List Nat} {colors : Array (Option loc)} {x : Nat}
    (hinv : ColorsInv context function state pre colors)
    (hlt : (candidates context function state pre x).length <
      (selectPool context (nodeClass function state.graph x)).length) :
    ∃ r ∈ selectPool context (nodeClass function state.graph x),
      (conflictsOf state colors x).all (locDisjoint (.R r)) = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ r ∈ selectPool context (nodeClass function state.graph x),
      r ∈ (candidates context function state pre x).filterMap (colorReg colors) := by
    intro r hr
    have hnot : (conflictsOf state colors x).all (locDisjoint (.R r)) = false := by
      cases hc : (conflictsOf state colors x).all (locDisjoint (.R r))
      · rfl
      · exact (hno ⟨r, hr, hc⟩).elim
    rw [List.all_eq_false] at hnot
    obtain ⟨l, hl, hdis⟩ := hnot
    have hlR : l = .R r := locDisjoint_R_eq (by simpa using hdis)
    subst hlR
    unfold conflictsOf at hl
    rw [List.mem_filterMap] at hl
    obtain ⟨n, hn, hcol⟩ := hl
    rw [Option.join_eq_some_iff] at hcol
    let root := rangeRoot state.parents n
    have hcand : root ∈ candidates context function state pre x := by
      unfold candidates
      rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [List.mem_eraseDups, List.mem_map]
        exact ⟨n, hn, rfl⟩
      · unfold blocks
        rcases hinv root r hcol with ⟨hpre, hpool⟩ | hfix
        · have hclass := selectPool_class_eq (nodeClass_lt _ _ _) (nodeClass_lt _ _ _) hpool hr
          simp [hpre, hclass]
        · rw [hfix]
          simp only [Bool.or_eq_true]
          right
          exact List.any_eq_true.mpr ⟨r, hr, (regEqual_iff r r).mpr rfl⟩
    rw [List.mem_filterMap]
    exact ⟨root, hcand, by show colorReg colors (rangeRoot state.parents n) = some r; simp [colorReg, hcol]⟩
  have hle := (selectPool_nodup context (nodeClass function state.graph x)).length_le_of_subset hall
  have := List.length_filterMap_le (colorReg colors) (candidates context function state pre x)
  omega

theorem pool_sub {context : AllocationContext} {c s : Nat} {r : mreg}
    (h : r ∈ List.drop s (if (c == 2) = true then [] else preferredRegisters context c) ++
      List.take s (if (c == 2) = true then [] else preferredRegisters context c) ++
      (if (c == 2) = true then [] else remainingRegisters context c)) :
    r ∈ selectPool context c := by
  by_cases hb : (c == 2) = true
  · rw [if_pos hb, if_pos hb] at h; simp at h
  · rw [if_neg hb, if_neg hb] at h
    unfold selectPool registerPool
    rw [if_neg hb, List.mem_append]
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (List.mem_of_mem_drop h)
      · exact .inl (List.mem_of_mem_take h)
    · exact .inr h

theorem pool_super {context : AllocationContext} {c s : Nat} {r : mreg} (hne : c ≠ 2)
    (h : r ∈ selectPool context c) :
    r ∈ List.drop s (if (c == 2) = true then [] else preferredRegisters context c) ++
      List.take s (if (c == 2) = true then [] else preferredRegisters context c) ++
      (if (c == 2) = true then [] else remainingRegisters context c) := by
  have hb : ¬ ((c == 2) = true) := by simpa using hne
  unfold selectPool registerPool at h
  rw [if_neg hb, List.mem_append] at h
  rw [if_neg hb, if_neg hb, List.mem_append, List.mem_append]
  rcases h with h | h
  · rw [← List.take_append_drop s (preferredRegisters context c), List.mem_append] at h
    rcases h with h | h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
  · exact .inr h

theorem getD_findSome_not_R {α : Type} (l : List α) (g : α → Option loc) (d : loc)
    (hg : ∀ a y, g a = some y → ∀ r, y ≠ .R r) (hd : ∀ r, d ≠ .R r) :
    ∀ r, (l.findSome? g).getD d ≠ .R r := by
  intro r
  cases hf : l.findSome? g with
  | none => exact hd r
  | some y =>
      obtain ⟨a, _, ha⟩ := List.exists_of_findSome?_eq_some hf
      exact hg a y ha r

theorem except_bind_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' => left; simp [bind, Except.bind] at h; rw [h]
  | ok a => right; exact ⟨a, rfl, by simpa [bind, Except.bind] using h⟩

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β}
    (h : (x >>= f) = .ok c) : ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x with
  | error e' => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [bind, Except.bind] using h⟩

theorem assignColors_no_unspillable_error (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (hbound : selectBound context function state = true) :
    ∀ e, assignColors context function state = .error e → e ≠ unspillableError := by
  intro e h
  unfold assignColors at h
  rcases except_bind_error h with h1 | ⟨s1, _, h2⟩
  · refine forIn_except_avoid (fun e => e = unspillableError)
      (fun pre x => headBound context function state pre x = true)
      (fun pre s => ColorsInv context function state pre s.1) _ ?_ state.stack [] _ ?_
      (selectBoundAux_allWith context function state [] state.stack hbound) e h1
    · intro pre x s hinv hhead
      obtain ⟨colors, starts⟩ := s
      dsimp only
      split
      · next register hfind =>
        have hpool := pool_sub (List.mem_of_find?_eq_some hfind)
        constructor
        · intro e he
          revert he
          repeat' split
          all_goals simp [pure, Except.pure, bind, Except.bind]
        · intro s' hs'
          revert hs'
          repeat' split
          all_goals
            intro hs'
            simp [pure, Except.pure, bind, Except.bind] at hs'
            rw [← hs']
            exact colorsInv_set_R hinv hpool
      · next hfind =>
        split
        · next hun =>
          exfalso
          simp only [headBound, hun, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
            ne_eq, decide_eq_true_eq] at hhead
          obtain ⟨hne, hlt⟩ := hhead
          obtain ⟨r, hr, hfree⟩ := free_register_exists hinv hlt
          rw [List.find?_eq_none] at hfind
          exact hfind r (pool_super hne hr) (by simpa [conflictsOf] using hfree)
        · constructor
          · intro e he
            simp [pure, Except.pure, bind, Except.bind] at he
          · intro s' hs'
            simp [pure, Except.pure, bind, Except.bind] at hs'
            subst hs'
            refine colorsInv_set_other hinv (getD_findSome_not_R _ _ _ ?_ ?_)
            · intro a y hy r
              split at hy
              · split at hy
                · cases hy; intro h; cases h
                · cases hy
              · cases hy
            · obtain ⟨d, hd⟩ := lowestSlot_isStack
                (conflictsOf state colors x) (classSlotType (classTypes function state.parents) function x)
              intro r h
              unfold conflictsOf at hd
              rw [hd] at h
              cases h
    · exact colorsInv_init context function state
  · dsimp only at h2
    rcases except_bind_error h2 with h3 | ⟨s2, _, h4⟩
    · rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
      refine forIn_except_only (fun e => e ≠ unspillableError) _ ?_ _ _ e h3
      intro x s e he
      revert he
      repeat' split
      all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        unspillableError]
      all_goals (intro h; subst h; decide)
    · simp [pure, Except.pure] at h4

/-! ## Unspillable ranges end in registers (§2.3) -/

/-- Stack locations are only ever given to spillable nodes; anything else is a register or a
node's fixed location. -/
def StackInv (function : XFunction) (state : ColoringState) (colors : Array (Option loc)) : Prop :=
  ∀ x l, colors[x]? = some (some l) →
    (∃ r, l = .R r) ∨ (state.graph.costs[x]?.getD {}).unspillable = false ∨
      (variableInfo function x).fixed = some l

theorem forIn_except_ok_inv {α σ ε : Type} (P : σ → Prop) (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ x s s', P s → g x s = .ok (.yield s') → P s')
    (hdone : ∀ x s s', g x s ≠ .ok (.done s')) :
    ∀ (l : List α) (s s' : σ), P s → forIn l s g = .ok s' → P s'
  | [], s, s', hP, h => by simp at h; cases h; exact hP
  | x :: rest, s, s', hP, h => by
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e => rw [hg] at h; cases h
      | ok step =>
          rw [hg] at h
          cases step with
          | done s'' => exact (hdone x s s'' hg).elim
          | yield s'' => exact forIn_except_ok_inv P g hstep hdone rest s'' s' (hstep x s s'' hP hg) h

theorem stackInv_init (function : XFunction) (state : ColoringState) :
    StackInv function state (function.variables.map Variable.fixed) := by
  intro x l hx
  right; right
  rw [Array.getElem?_map] at hx
  unfold variableInfo
  cases hvar : function.variables[x]? with
  | none => rw [hvar] at hx; cases hx
  | some var => rw [hvar] at hx; simp at hx; simp [hx]

theorem stackInv_set {function : XFunction} {state : ColoringState} {colors : Array (Option loc)}
    {x : Nat} {l : loc} (hinv : StackInv function state colors)
    (hl : (∃ r, l = .R r) ∨ (state.graph.costs[x]?.getD {}).unspillable = false) :
    StackInv function state (colors.set! x (some l)) := by
  intro v l' hv
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hv
  by_cases hxv : x = v
  · subst hxv
    simp only [ite_true] at hv
    split at hv
    · cases hv
      rcases hl with hl | hl
      · exact .inl hl
      · exact .inr (.inl hl)
    · cases hv
  · simp only [hxv, ite_false] at hv
    exact hinv v l' hv

/-- The location a variable receives from the final loop of `assignColors`. -/
def FinalLoc (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (colors : Array (Option loc)) (v : Nat) (l : loc) : Prop :=
  colors[rangeRoot state.parents v]?.join = some l ∨
    (colors[rangeRoot state.parents v]?.join = none ∧ ∃ r, l = .R r)

private theorem final_loop {context : AllocationContext} {function : XFunction}
    {state : ColoringState} {colors : Array (Option loc)}
    (g : Nat → Array loc → Except String (ForInStep (Array loc)))
    (hg : ∀ i locs step, g i locs = .ok step →
      ∃ l, step = .yield (locs.push l) ∧ FinalLoc context function state colors i l) :
    ∀ (n a : Nat) (locs result : Array loc), locs.size = a →
      (∀ j l, locs[j]? = some l → FinalLoc context function state colors j l) →
      forIn (List.range' a n) locs g = .ok result →
      ∀ j l, result[j]? = some l → FinalLoc context function state colors j l
  | 0, a, locs, result, _, hlocs, h => by
      simp [List.range'] at h; cases h; exact hlocs
  | n + 1, a, locs, result, hsize, hlocs, h => by
      rw [List.range'_succ, List.forIn_cons] at h
      cases hgi : g a locs with
      | error e => rw [hgi] at h; cases h
      | ok step =>
          rw [hgi] at h
          obtain ⟨l, hstep, hfin⟩ := hg a locs step hgi
          subst hstep
          refine final_loop g hg n (a + 1) (locs.push l) result (by simp [hsize]) ?_ h
          intro j l' hj
          rw [Array.getElem?_push] at hj
          split at hj
          · next hja => cases hj; rw [hja, hsize]; exact hfin
          · exact hlocs j l' hj

/-- After a successful `assignColors`, every variable whose range representative is unspillable
(and not fixed to a stack slot) is in a machine register. -/
theorem assignColors_unspillable_register (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (coloring : Coloring)
    (h : assignColors context function state = .ok coloring) (v : Nat) (l : loc)
    (hv : coloring.locations[v]? = some l)
    (hun : (state.graph.costs[rangeRoot state.parents v]?.getD {}).unspillable = true)
    (hfix : ∀ sl d t, (variableInfo function (rangeRoot state.parents v)).fixed ≠ some (.S sl d t)) :
    ∃ r, l = .R r := by
  unfold assignColors at h
  obtain ⟨s1, h1, h2⟩ := except_bind_ok h
  have hinv : StackInv function state s1.1 := by
    refine forIn_except_ok_inv (fun s => StackInv function state s.1) _ ?_ ?_ state.stack _ s1
      (stackInv_init function state) h1
    · intro x s s' hs hstep
      obtain ⟨colors, starts⟩ := s
      revert hstep
      dsimp only
      repeat' split
      all_goals
        simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      all_goals
        intro hs'
        subst hs'
        first
        | exact stackInv_set hs (.inl ⟨_, rfl⟩)
        | exact stackInv_set hs (.inr (Bool.eq_false_iff.mpr (by assumption)))
    · intro x s s' hstep
      revert hstep
      dsimp only
      repeat' split
      all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  dsimp only at h2
  obtain ⟨locs, h3, h4⟩ := except_bind_ok h2
  simp [pure, Except.pure] at h4
  subst h4
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h3
  have hfin := final_loop (context := context) (function := function) (state := state)
    (colors := s1.1) _ ?_ _ 0 #[] locs rfl (by intro j l hj; simp at hj) h3 v l hv
  · rcases hfin with hsome | ⟨_, hr⟩
    · rw [Option.join_eq_some_iff] at hsome
      rcases hinv _ _ hsome with hr | hsp | hfx
      · exact hr
      · rw [hun] at hsp; cases hsp
      · cases l with
        | R r => exact ⟨r, rfl⟩
        | S sl d t => exact (hfix sl d t hfx).elim
    · exact hr
  · intro i locs' step hstep
    revert hstep
    repeat' split
    all_goals simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    all_goals
      intro hs
      subst hs
      first
      | exact ⟨_, rfl, .inl (by assumption)⟩
      | exact ⟨_, rfl, .inr ⟨by assumption, _, rfl⟩⟩

/-! ## Admissible reservations (§2.2) -/

/-- Reservation contexts for which the colorability argument applies. These are exactly the
contexts `allocate` admits. -/
def reservedAdmissible (context : AllocationContext) : Prop :=
  reservedWellFormed context = true

private theorem available_eq_self {context : AllocationContext} {registers : List mreg}
    (h : ∀ r ∈ registers, ∀ x ∈ context.reserved, x ≠ r) :
    available context registers = registers := by
  unfold available
  apply List.filter_eq_self.mpr
  intro r hr
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro x hx hreg
  exact h r hr x hx ((regEqual_iff r x).mp hreg).symm

/-- Admitted reservations leave every preferred integer register and every float register
allocatable, so each register class keeps at least nine registers. -/
theorem registerPool_length_of_reservedWellFormed (context : AllocationContext)
    (h : reservedAdmissible context) :
    9 ≤ (selectPool context 0).length ∧ (selectPool context 1).length = 16 := by
  unfold reservedAdmissible reservedWellFormed at h
  rw [List.all_eq_true] at h
  have hrem : ∀ x ∈ context.reserved, x ∈ integerRemaining := by
    intro x hx
    have := (Bool.and_eq_true _ _ ▸ h x hx).1
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp this
    rw [(regEqual_iff x y).mp hxy]
    exact hy
  have hpref : available context integerPreferred = integerPreferred := by
    apply available_eq_self
    intro r hr x hx hxr
    subst hxr
    have := hrem x hx
    cases x <;> simp [integerPreferred, integerRemaining] at hr this
  have hfloat : available context floatRegisters = floatRegisters := by
    apply available_eq_self
    intro r hr x hx hxr
    subst hxr
    have := hrem x hx
    cases x <;> simp [floatRegisters, integerRemaining] at hr this
  constructor
  · simp only [selectPool, registerPool, preferredRegisters, remainingRegisters]
    simp only [show ((0 : Nat) == 2) = false from rfl, show ((0 : Nat) == 0) = true from rfl]
    simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append]
    rw [hpref]
    simp [integerPreferred]
  · simp only [selectPool, registerPool, preferredRegisters, remainingRegisters]
    simp only [show ((1 : Nat) == 2) = false from rfl, show ((1 : Nat) == 0) = false from rfl]
    simp only [Bool.false_eq_true, ite_false, List.length_append]
    rw [hfloat]
    simp [floatRegisters, available]

/-- The capacity the worklist phase uses for a node is the size of the pool `assignColors` draws
its register from. -/
theorem nodeCapacity_eq (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (index : Nat) :
    nodeCapacity context function state index =
      (selectPool context (nodeClass function state.graph index)).length := by
  have hlt := nodeClass_lt function state.graph index
  unfold nodeCapacity selectPool registerPool preferredRegisters remainingRegisters available
  generalize nodeClass function state.graph index = c at hlt ⊢
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  all_goals
    by_cases hr : context.reserved.isEmpty = true
    · have : context.reserved = [] := List.isEmpty_iff.mp hr
      simp [this, List.filter_eq_self.mpr]
    · simp [hr, List.countP_eq_length_filter]

/-! ## Worklist phase ⇒ `selectBound`: invariant design

The remaining §2.1 obligation is `selectBound` for the state `colorWorklists` returns. The plan
below breaks it into invariants of the worklist steps. General invariants go in
`ColoringInvariants.lean`, which already has the forest, `Frame` and
`colorWorklists_preserves`; selectBound-specific reasoning stays here.

1. **Capacity** (`nodeCapacity_eq`, proved): the capacity `classify` compares against is the
   size of the pool `assignColors` draws from.
2. **Classes are stable.** Each initial move joins same-class nodes, and members of a coalesced
   tree share their initial class. So `nodeClass` of a root, and of every member, never changes,
   even though `combineGraph` ORs `stackOnly`.
3. **Degree cache.** For every active node, `degrees[x]` equals `uncachedDegree`. `removeNode`
   decrements exactly the counted neighbours. `combineNodes` subtracts the right node and, for
   common neighbours, the left one, then adds the left one back; this relies on 2. Merges never
   raise the degree of a third node.
4. **Worklist membership.** An active node is in exactly the worklist `classify` would choose
   now. Degrees of other nodes only fall; `refreshNodes` covers every node whose degree or
   pending-move status changes. Moves never become pending again.
5. **Stack discipline.** The stack only grows. Its nodes are inactive roots that never become
   active and are never merged: a removed node has no pending moves, and a pending move with
   endpoint root `r` is in `nodeMoves[r]`.
6. **Adjacency of stacked nodes.** After `v` is pushed, every neighbour `w` of `v` has the same
   root as some neighbour `w₀` that `v` had when pushed. `combineGraph` only replaces a merged
   neighbour by its new root.
7. **Simplified nodes.** When `v` is removed from `simplify`, at most `degree v < capacity`
   same-class neighbours are active or precolored. By 5 and 6 the blockers `selectBound`
   counts inject into those neighbours, giving `candidates < pool`.
8. **Spilled unspillable nodes.** `cheaperSpill` never picks an unspillable node while a
   spillable one is on the spill list, so all active nodes are then unspillable and of degree
   at least `capacity`. The sketch below rules this out. This is the research-scale step.

`--unspillable-demand` checks the conclusion on every round of the corpus. -/


/-! ## Step 8 (reported as step 7): proof sketch, not yet formalized

Revised after an independent review, which found two allocator gaps. Both are now fixed:
* Inline assembly now reloads its operands afresh (`Spilling.lean`). A reload placed before a
  branch used to reach the asm in both single-predecessor arms. The two clobber sets together
  could then cover the class (`testAsmBranches`).
* Two non-precolored nodes now merge only if both are spillable (`canCoalesce`). Before, Briggs
  could merge two unspillable temporaries joined by an `EF_annot_val` preference.

Fix a class `c ∈ {0,1}` with `K := (selectPool ctx c).length`. Write `deg` for `uncachedDegree`:
active class-`c` neighbours plus `R`-fixed class-`c` neighbours on unreserved registers.

**Goal.** `colorWorklists` never takes the spill branch with an unspillable choice. Suppose it
does at state `s`. Then simplify, freeze and the work moves are empty, and the spill list is
the active set (step 4). `cheaperSpill` returns spillable nodes first, so every active node is
unspillable. Provenance (`findColoring_registerTemp`) gives class ≠ 2. With an exact cache
(step 3), the class-`c` active set `S` is nonempty and `deg u ≥ K` for every `u ∈ S`.

**Unspillable nodes are never merge survivors.** `coalesceMove` makes the precolored endpoint
`left` when there is one. Otherwise `canCoalesce` needs both endpoints spillable. So an
unspillable active node is a single original node `u`. Its adjacency changes only when a
neighbour `right` is replaced by its new root `left`, and `deg u` never rises.

**Ranges.** Program points are instruction positions in the forest `T`. Its edges are in-block
order plus the edges by which `spillTraversal` first visits a block and hands it the equations
of its predecessor. For a temporary `w` with first definition `d w`, the range `R w` is the
union of the `T`-paths from `d w` to the uses of `w`.
* Freshness of `spillTemporary` and the way equations propagate show that every use of `w`
  descends from `d w` in `T` (F2). Hence `R w` is a subtree with top `d w`.
* Parmove temporaries have `R w = {that parmove}`.

**Demand premise.** Let `L u := #{w unspillable of class c | d u ∈ R w}` (this counts `u`) and
`P u := #{r of class c | Adj G₀ u r}`, where `G₀` is the uncoalesced graph. The premise is
`D u := L u + P u ≤ K` for every unspillable `u`. It is not pointwise: `P u` ranges over all
of `R u`. Reserved registers are not counted, as in `countsNeighbor`. `reservedAdmissible`
(§2.2) must bound `max D`. Discharging it is a spiller-shape lemma:
* at most 3 equations of age ≤ `maxAge`;
* instruction arity;
* `builtinFits`, which now suffices because asm operands are reloaded afresh;
* equations cleared at call and ret, and around asm.

**Contradiction.** Pick `u* ∈ S` with `d u*` deepest in `T`.
1. Let `w ∈ S` be adjacent to `u*`. Both are single original nodes, so `Adj G₀ u* w`, and by
   F1 some instruction lies in both footprints, hence in `R w ∩ R u*`. The top `d w` is no
   deeper, and subtrees meet only below the deeper top, so `d u* ∈ R w`. Hence
   `#(active neighbours) ≤ L u* − 1`.
2. Precolored neighbours never grow while `deg ≥ K`. A merge of two non-precolored nodes gives
   `u*` a non-precolored root. A merge of `x` into a register `r` passes `george`, so `u*`
   (counted, not precolored) already touched `r`, or had `degree < K` then. In the second case
   it stays below `K`, because its degree never rises. So the precolored neighbours of `u*` at
   `s` are at most `P u*`.
3. So `deg u* ≤ D u* − 1 < K`, contradicting `deg u* ≥ K`.

**Facts needed.**
* F1, a footprint lemma for `instructionInterference`: every edge added at an instruction
  joins two of its uses, definitions, live-out values, scratch temporaries or destroyed
  registers. It is not "both live" (the review's point). Parmove scratch meets dying sources,
  and a two-address result meets dying operands. `InterferenceSound.Good` gives symmetry and
  presence, which step 3 needs.
* F2: uses descend from the first definition, by freshness and equation propagation. Also,
  every iterate of the liveness solver stays inside the def-to-use paths, so live-out
  footprints lie in `R`.
* F3 (now enforced): no merge involves a non-precolored unspillable survivor, as above.
  `validate` checks that every unspillable range is a single node.
* F4: `nodeClass` stability (step 1, `nodeClass_findColoring_state`).
* F5: an exact degree cache, for active nodes, needs symmetric adjacency between active nodes and
  active nodes within array bounds.
-/

end CompCert4Lean.Allocator.Complete.Colorability
