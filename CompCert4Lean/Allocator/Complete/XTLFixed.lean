import CompCert4Lean.Allocator.Complete.LivenessRounds
import CompCert4Lean.Allocator.Complete.SpillStep

/-!
# Fixed variables in allocated XTL (completeness plan §5.4)

`findColoring_proper` takes two premises about fixed variables. Both hold for every function that
`allocateTrace` colours:

* live-range splitting starts from one variable per machine register, fixed to that register, and
  only adds unfixed variables (`splitRanges_ext`);
* `buildXTL` keeps a table listing exactly the fixed variables, which have distinct locations, and
  `fixed l` reuses the table entry for `l` before adding one (`buildXTL_binv`);
* spill rounds and dead-code elimination only add unfixed variables (`insertSpills_ext`,
  `roundsTrace_fixedV`).

So in the final function no two variables share a fixed location and machine register `m` is
variable `machineIndex m`, fixed to `m` (`trace_fixedSeparated`, `trace_machineFixed`).
`SlotEdgesSeparated` (two interfering stack-fixed variables have disjoint slots) is proved in
`SlotSeparation`, `SlotShape` and `SlotBuild`.
-/

namespace CompCert4Lean.Allocator.Complete.XTLFixed
open CompCert4Lean.Allocator.Complete ColoringProper
open Common.AST Backend.Locations X86.Machregs

/-! ## Variable arrays that only grow by unfixed variables -/

/-- `v'` extends `v` with unfixed variables. -/
def Ext (v v' : Array Variable) : Prop :=
  v.size ≤ v'.size ∧ (∀ i < v.size, v'[i]? = v[i]?) ∧
    ∀ i x, v.size ≤ i → v'[i]? = some x → x.fixed = none

theorem Ext.refl (v : Array Variable) : Ext v v :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun i x hi hx => by
    rw [Array.getElem?_eq_none hi] at hx; cases hx⟩

theorem Ext.trans {a b c : Array Variable} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2.1 i (by have := h1.1; omega)).trans (h1.2.1 i hi),
    fun i x hi hx => ?_⟩
  by_cases hib : i < b.size
  · rw [h2.2.1 i hib] at hx; exact h1.2.2 i x hi hx
  · exact h2.2.2 i x (by omega) hx

theorem Ext.push (v : Array Variable) (x : Variable) (hx : x.fixed = none) : Ext v (v.push x) := by
  refine ⟨by simp, fun i hi => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hi], fun i y hi hy => ?_⟩
  rw [Array.getElem?_push] at hy
  split at hy
  · cases hy; exact hx
  · rw [Array.getElem?_eq_none (by omega)] at hy; cases hy

theorem Ext.of_eq {v v' : Array Variable} (h : v' = v) : Ext v v' := h ▸ Ext.refl v

/-! ## Live-range splitting -/

theorem unifyRanges_vars (l r : Nat) (s : RangeState) : (unifyRanges l r s).variables = s.variables := by
  unfold unifyRanges; dsimp only; split <;> rfl

theorem mergeRanges_vars (a b : IndexMap) (s : RangeState) : (mergeRanges a b s).2.variables = s.variables := by
  unfold mergeRanges
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  generalize b.toList = l
  induction l generalizing a s with
  | nil => rfl
  | cons p l ih =>
      rw [List.foldl_cons]
      dsimp only
      split
      · exact ih _ _
      · exact (ih _ _).trans (unifyRanges_vars _ _ _)

theorem addRanges_ext (types : Backend.RTLtyping.regenv) (regs : List Backend.Registers.reg) (s : RangeState) :
    Ext s.variables (addRanges types regs s).2.variables := by
  unfold addRanges
  suffices ∀ (l : List Backend.Registers.reg) (r : IndexMap) (st : RangeState), Ext s.variables st.variables →
      Ext s.variables (l.foldl (fun (result, state) register =>
        if result.contains (regKey register) then (result, state)
        else
          let (index, state) := newRange (types register) state
          (result.insert (regKey register) index, state)) (r, st)).2.variables from
    this regs {} s (Ext.refl _)
  intro l
  induction l with
  | nil => intro r st h; exact h
  | cons x l ih =>
      intro r st h
      rw [List.foldl_cons]
      dsimp only
      split
      · exact ih _ _ h
      · exact ih _ _ (h.trans (Ext.push _ _ rfl))

theorem foldl_vars {α : Type} (g : RangeState → α → RangeState)
    (hg : ∀ st a, (g st a).variables = st.variables) (l : List α) (st : RangeState) :
    (l.foldl g st).variables = st.variables := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hg]

theorem splitStep_vars (i : Nat) (s : RangeState) : (splitStep i s).1.variables = s.variables := by
  unfold splitStep
  split
  · rfl
  · next entry _ =>
    dsimp only
    rw [mergeRanges_vars, mergeRanges_vars]
    have ha : ∀ (l : List Nat) (acc : IndexMap × RangeState),
        (l.foldl splitAfterStep acc).2.variables = acc.2.variables := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons p l ih => intro acc; rw [List.foldl_cons, ih]; exact mergeRanges_vars _ _ _
    unfold unifyDefinitions
    rw [foldl_vars _ (fun st kd => by
      obtain ⟨k, d⟩ := kd
      dsimp only
      split
      · exact unifyRanges_vars _ _ _
      · rfl)]
    exact ha _ _

theorem splitFixpoint_vars : ∀ (pending : List Nat) (queued : IndexSet) (s : RangeState)
    (h : SplitInv s), (splitFixpoint pending queued s h).variables = s.variables := by
  intro pending queued s h
  fun_induction splitFixpoint pending queued s h with
  | case1 => rfl
  | case2 => rename_i ih; rw [ih]; exact splitStep_vars _ _
  | case3 => rename_i ih; rw [ih]; exact splitStep_vars _ _

def initialVars : Array Variable := X86.Machregs.all_mregs.toArray.map fun register =>
  { type := X86.Machregs.mreg_type register, fixed := some (.R register) : Variable }

theorem forIn_id_ext {α σ : Type} (V : σ → Array Variable) (v0 : Array Variable) (l : List α)
    (body : α → σ → Id (ForInStep σ))
    (h : ∀ x s, Ext v0 (V s) → Ext v0 (V (body x s).run.value)) :
    ∀ s, Ext v0 (V s) → Ext v0 (V (forIn l s body).run) := by
  induction l with
  | nil => intro s hs; exact hs
  | cons x l ih =>
      intro s hs
      rw [List.forIn_cons]
      have := h x s hs
      cases hb : (body x s).run with
      | done b => simp only [Id.run] at hb ⊢; rw [hb]; simp only [Id.run] at this; rw [hb] at this; exact this
      | yield b => simp only [Id.run] at hb ⊢; rw [hb]; simp only [Id.run] at this; rw [hb] at this; exact ih b this

theorem splitRanges_ext (source : Backend.RTL.function) (types : Backend.RTLtyping.regenv)
    (instructions : Array (Backend.RTL.node × Backend.RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : Ext initialVars (splitRanges source types instructions indices entry).1.variables := by
  unfold splitRanges
  simp only [Id.run_bind, Id.run_pure]
  rw [mergeRanges_vars]
  refine Ext.trans ?_ (addRanges_ext _ _ _)
  rw [splitFixpoint_vars]
  simp only [splitInitial]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_ext (fun s : RangeState => s.variables) _ _ _ ?_ _ ?_
  · intro x s hs
    simp only [Id.run_bind, Id.run_pure, ForInStep.value]
    exact forIn_id_ext (fun s : RangeState => s.variables) _ _ _ (fun _ _ h => by exact h) s hs
  · rw [← Array.forIn_toList]
    refine forIn_id_ext (fun s : RangeState => s.variables) _ _ _ ?_ _ (Ext.refl _)
    intro x s hs
    exact (hs.trans (addRanges_ext _ _ _)).trans (addRanges_ext _ _ _)


/-! ## The XTL build monad -/

def Pres {σ α : Type} (I : σ → Prop) (m : StateT σ (Except String) α) : Prop :=
  ∀ s, I s → ∀ a s', m.run s = .ok (a, s') → I s'

theorem pres_pure {σ α : Type} (I : σ → Prop) (a : α) : Pres I (pure a : StateT σ (Except String) α) := by
  intro s hs b s' h; simp [StateT.run, pure, StateT.pure, Except.pure] at h; obtain ⟨_, rfl⟩ := h; exact hs

theorem pres_bind {σ α β : Type} {I : σ → Prop} {m : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} (hm : Pres I m) (hf : ∀ a, Pres I (f a)) : Pres I (m >>= f) := by
  intro s hs b s' h
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · next p hp => exact hf p.1 p.2 (hm s hs p.1 p.2 hp) b s' h

/-- `spillStep` keeps what `spillInstruction` keeps, if clearing the equations does. -/
theorem pres_spillStep {I : SpillState → Prop} (hclear : ∀ s, I s → I { s with equations := [] })
    {sp : IndexSet} {age : Nat} {b : Bool} {x : XInstruction} (h : Pres I (spillInstruction sp age x)) :
    Pres I (spillStep sp age b x) := fun _ hs _ _ hr =>
  SpillStep.spillStep_inv I hclear (fun s s' hs' hr' => h s hs' () s' hr') hs hr

theorem pres_throw {σ α : Type} (I : σ → Prop) (e : String) :
    Pres I (throw e : StateT σ (Except String) α) := by
  intro s _ b s' h; simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  cases h

/-- The fixed location of variable `i`, if any. -/
def fixedAt (v : Array Variable) (i : Nat) : Option loc := v[i]?.bind (·.fixed)

def FixedInjV (v : Array Variable) : Prop :=
  ∀ i j l, fixedAt v i = some l → fixedAt v j = some l → i = j

def MachineV (v : Array Variable) : Prop :=
  ∀ m, machineIndex m < v.size ∧ fixedAt v (machineIndex m) = some (.R m)

/-- The build invariant: the fixed-location table lists exactly the fixed variables, which have
distinct locations, and machine register `m`'s variable is fixed to `m`. -/
def BInv (s : BuildState) : Prop :=
  ∃ locs, s.fixedLocations = some locs ∧
    (∀ p ∈ locs.toList, fixedAt s.variables p.2 = some p.1) ∧
    (∀ i l, fixedAt s.variables i = some l → (l, i) ∈ locs.toList) ∧
    FixedInjV s.variables ∧ MachineV s.variables

theorem locEqual_refl (l : loc) : locEqual l l = true := by
  unfold locEqual; cases Loc.eq l l with
  | left => rfl
  | right h => exact absurd rfl h

theorem fixedAt_push_lt {v : Array Variable} {x : Variable} {i : Nat} (h : i < v.size) :
    fixedAt (v.push x) i = fixedAt v i := by
  unfold fixedAt; rw [Array.getElem?_push]; simp [Nat.ne_of_lt h]

theorem fixedAt_push_size (v : Array Variable) (x : Variable) : fixedAt (v.push x) v.size = x.fixed := by
  unfold fixedAt; simp

theorem fixedAt_lt {v : Array Variable} {i : Nat} {l : loc} (h : fixedAt v i = some l) : i < v.size := by
  unfold fixedAt at h
  rcases Nat.lt_or_ge i v.size with hi | hi
  · exact hi
  · rw [Array.getElem?_eq_none hi] at h; cases h

theorem fixed_loop (l : loc) (L : List (loc × Nat)) (s : BuildState) :
    ∃ r, forIn (m := StateT BuildState (Except String)) L ((none : Option Nat), ())
      (fun x _ => if locEqual x.1 l = true then StateT.pure (ForInStep.done (some x.2, ()))
        else StateT.pure (ForInStep.yield (none, ()))) s = .ok (r, s) ∧
      (r.1 = none → ∀ p ∈ L, locEqual p.1 l = false) := by
  induction L with
  | nil => exact ⟨(none, ()), rfl, fun _ _ h => by cases h⟩
  | cons x L ih =>
      rw [List.forIn_cons]
      by_cases hx : locEqual x.1 l = true
      · refine ⟨(some x.2, ()), ?_, fun h => by cases h⟩
        simp [hx, bind, StateT.bind, StateT.pure, pure, Except.bind, Except.pure]
      · obtain ⟨r, hr, hn⟩ := ih
        refine ⟨r, ?_, fun h p hp => ?_⟩
        · simp only [hx, Bool.false_eq_true, ite_false, bind, StateT.bind]
          exact hr
        · rcases List.mem_cons.1 hp with rfl | hp
          · simpa using hx
          · exact hn h p hp

theorem pres_fixed (l : loc) : Pres BInv (fixed l) := by
  intro s hs a s' h
  obtain ⟨locs, hfl, hcov1, hcov2, hinj, hmach⟩ := hs
  simp only [fixed, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, hfl, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  rw [← Array.forIn_toList] at h
  obtain ⟨r, hr, hn⟩ := fixed_loop l locs.toList s
  rw [hr] at h
  dsimp only at h
  cases hr1 : r.1 with
  | some k =>
      rw [hr1] at h
      simp [StateT.pure, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨locs, hfl, hcov1, hcov2, hinj, hmach⟩
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨_, rfl⟩ := h
      have hnone := hn hr1
      have hnew : ∀ j, fixedAt s.variables j ≠ some l := by
        intro j hj
        have := hnone _ (hcov2 j l hj)
        rw [locEqual_refl] at this; cases this
      refine ⟨locs.push (l, s.variables.size), rfl, ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · have := hcov1 p hp
          rw [fixedAt_push_lt (fixedAt_lt this)]; exact this
        · exact fixedAt_push_size _ _
      · intro i l' hi
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        by_cases hlt : i < s.variables.size
        · rw [fixedAt_push_lt hlt] at hi; exact .inl (hcov2 i l' hi)
        · have hle := fixedAt_lt hi
          simp at hle
          have : i = s.variables.size := by omega
          subst this
          rw [fixedAt_push_size] at hi
          cases hi; exact .inr rfl
      · intro i j l' hi hj
        have key : ∀ k, fixedAt (s.variables.push { type := Loc.type l, fixed := some l }) k = some l' →
            (k < s.variables.size ∧ fixedAt s.variables k = some l') ∨ (k = s.variables.size ∧ l' = l) := by
          intro k hk
          by_cases hlt : k < s.variables.size
          · rw [fixedAt_push_lt hlt] at hk; exact .inl ⟨hlt, hk⟩
          · have hle := fixedAt_lt hk
            simp at hle
            have : k = s.variables.size := by omega
            subst this
            rw [fixedAt_push_size] at hk
            cases hk; exact .inr ⟨rfl, rfl⟩
        rcases key i hi with ⟨_, hi'⟩ | ⟨rfl, rfl⟩ <;> rcases key j hj with ⟨_, hj'⟩ | ⟨rfl, hl⟩
        · exact hinj i j l' hi' hj'
        · exact absurd hi' (hl ▸ hnew i)
        · exact absurd hj' (hnew j)
        · rfl
      · intro m
        obtain ⟨h1, h2⟩ := hmach m
        exact ⟨by simp; omega, by rw [fixedAt_push_lt h1]; exact h2⟩

theorem pres_lift {σ α : Type} (I : σ → Prop) (e : Except String α) :
    Pres I (StateT.lift e : StateT σ (Except String) α) := by
  intro s hs b s' h
  cases e <;> simp [StateT.run, StateT.lift, Except.bind, bind, pure, Except.pure] at h
  obtain ⟨_, rfl⟩ := h; exact hs

theorem pres_monadLift {σ α : Type} (I : σ → Prop) (e : Except String α) :
    Pres I (monadLift e : StateT σ (Except String) α) := pres_lift I e

theorem pres_mapM {σ α β : Type} {I : σ → Prop} (f : α → StateT σ (Except String) β)
    (hf : ∀ a, Pres I (f a)) : ∀ L : List α, Pres I (L.mapM f)
  | [] => by simpa [List.mapM_nil] using pres_pure I ([] : List β)
  | a :: L => by
      rw [List.mapM_cons]
      exact pres_bind (hf a) fun b => pres_bind (pres_mapM f hf L) fun _ => pres_pure _ _

theorem binv_push_unfixed {s : BuildState} (hs : BInv s) (t : typ) :
    BInv { s with variables := s.variables.push { type := t } } := by
  obtain ⟨locs, hfl, hcov1, hcov2, hinj, hmach⟩ := hs
  have back : ∀ k l, fixedAt (s.variables.push { type := t }) k = some l → fixedAt s.variables k = some l := by
    intro k l hk
    by_cases hlt : k < s.variables.size
    · rwa [fixedAt_push_lt hlt] at hk
    · have hle := fixedAt_lt hk
      simp at hle
      have : k = s.variables.size := by omega
      subst this
      rw [fixedAt_push_size] at hk; cases hk
  refine ⟨locs, hfl, fun p hp => ?_, fun i l hi => hcov2 i l (back i l hi),
    fun i j l hi hj => hinj i j l (back i l hi) (back j l hj), fun m => ?_⟩
  · have := hcov1 p hp; rw [fixedAt_push_lt (fixedAt_lt this)]; exact this
  · obtain ⟨h1, h2⟩ := hmach m
    exact ⟨by simp; omega, by rw [fixedAt_push_lt h1]; exact h2⟩

theorem pres_fresh (t : typ) : Pres BInv (fresh t) := by
  intro s hs a s' h
  simp only [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.bind, Except.pure, set, StateT.set, StateT.pure] at h
  cases h
  exact binv_push_unfixed hs t

theorem pres_fixedPairs (L : List (rpair loc)) : Pres BInv (fixedPairs L) := by
  unfold fixedPairs
  refine pres_mapM _ (fun p => ?_) L
  split
  · exact pres_fixed _
  · exact pres_throw _ _

theorem pres_resultLocation (sg : signature) : Pres BInv (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem pres_ite {σ α : Type} {I : σ → Prop} (c : Prop) [Decidable c] {m₁ m₂ : StateT σ (Except String) α}
    (h₁ : Pres I m₁) (h₂ : Pres I m₂) : Pres I (if c then m₁ else m₂) := by
  split <;> assumption

theorem pres_parallel (a b : List Nat) : Pres BInv (parallel a b) := by
  unfold parallel
  have tail : ∀ u : PUnit, Pres BInv (match a, b with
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
    · exact pres_bind (pres_fresh _) fun _ => pres_bind (pres_fresh _) fun _ => pres_pure _ _
  dsimp only
  split
  · exact tail PUnit.unit
  · exact pres_bind (pres_throw _ _) tail

attribute [irreducible] Pres

macro "pres_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply pres_fresh
  | with_reducible apply pres_fixed
  | with_reducible apply pres_fixedPairs
  | with_reducible apply pres_resultLocation
  | with_reducible apply pres_parallel
  | with_reducible apply pres_monadLift
  | with_reducible apply pres_lift
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_bind
  | with_reducible apply pres_ite
  | split))

theorem pres_forIn' {σ α β : Type} {I : σ → Prop} : ∀ (L : List α) (init : β)
    (f : (a : α) → a ∈ L → β → StateT σ (Except String) (ForInStep β)),
    (∀ a h b, Pres I (f a h b)) → Pres I (forIn' L init f)
  | [], init, f, _ => by simpa using pres_pure I init
  | a :: L, init, f, hf => by
      rw [List.forIn'_cons]
      refine pres_bind (hf _ _ _) fun step => ?_
      cases step with
      | done b => exact pres_pure _ _
      | yield b => exact pres_forIn' L b _ fun _ _ _ => hf _ _ _

theorem pres_makeBlock cfg sg types ranges info ins :
    Pres BInv (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  pres_tac

theorem all_mregs_machineIndex (m : mreg) : all_mregs[machineIndex m]? = some m := by
  cases m <;> rfl

theorem machineIndex_all_mregs : ∀ i : Fin 32, ∀ h : i.1 < all_mregs.length,
    machineIndex (all_mregs[i.1]'h) = i.1 := by decide

theorem all_mregs_length : all_mregs.length = 32 := by decide

theorem mem_fixedMachineLocations (l : loc) (i : Nat) :
    (l, i) ∈ fixedMachineLocations.toList ↔ ∃ m, all_mregs[i]? = some m ∧ l = .R m := by
  simp only [fixedMachineLocations, List.toList_toArray, List.mem_map]
  constructor
  · rintro ⟨⟨m, k⟩, hk, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨m, List.mem_zipIdx_iff_getElem?.1 hk, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(m, i), List.mem_zipIdx_iff_getElem?.2 hm, rfl⟩

theorem fixedAt_initialVars (i : Nat) :
    fixedAt initialVars i = (all_mregs[i]?).map loc.R := by
  unfold fixedAt initialVars
  simp only [List.getElem?_toArray, Array.getElem?_map, List.getElem?_toArray]
  cases all_mregs[i]? <;> rfl

theorem fixedAt_ext {V : Array Variable} (hV : Ext initialVars V) (i : Nat) :
    fixedAt V i = fixedAt initialVars i := by
  by_cases hi : i < initialVars.size
  · unfold fixedAt; rw [hV.2.1 i hi]
  · have hn : fixedAt initialVars i = none := by
      unfold fixedAt; rw [Array.getElem?_eq_none (by omega)]; rfl
    rw [hn]
    unfold fixedAt
    cases hx : V[i]? with
    | none => rfl
    | some x => simp [hV.2.2 i x (by omega) hx]

theorem binv_init {V : Array Variable} (hV : Ext initialVars V) :
    BInv { variables := V, fixedLocations := some fixedMachineLocations } := by
  have hsize : initialVars.size = 32 := by simp [initialVars, all_mregs_length]
  refine ⟨fixedMachineLocations, rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨l, i⟩ hp
    obtain ⟨m, hm, rfl⟩ := (mem_fixedMachineLocations l i).1 hp
    simp only
    rw [fixedAt_ext hV, fixedAt_initialVars, hm]; rfl
  · intro i l hi
    rw [fixedAt_ext hV, fixedAt_initialVars] at hi
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact (mem_fixedMachineLocations _ i).2 ⟨m, hm, rfl⟩
  · intro i j l hi hj
    rw [fixedAt_ext hV, fixedAt_initialVars] at hi hj
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨m', hm', he⟩ := Option.map_eq_some_iff.1 hj
    cases he
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hm
    obtain ⟨hj', hj''⟩ := List.getElem?_eq_some_iff.1 hm'
    have e1 := machineIndex_all_mregs ⟨i, all_mregs_length ▸ hi'⟩ hi'
    have e2 := machineIndex_all_mregs ⟨j, all_mregs_length ▸ hj'⟩ hj'
    simp only at e1 e2
    rw [hj''] at e2
    omega
  · intro m
    have h := all_mregs_machineIndex m
    refine ⟨?_, ?_⟩
    · have := (List.getElem?_eq_some_iff.1 h).1
      have := hV.1; simp [initialVars] at this ⊢; omega
    · rw [fixedAt_ext hV, fixedAt_initialVars, h]; rfl

theorem ex_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem splitLiveRanges_ext {src : Backend.RTL.function} {types : Backend.RTLtyping.regenv}
    {r : RangeState × IndexMap × Array (Backend.RTL.node × Backend.RTL.instruction)}
    (h : splitLiveRanges src types = .ok r) : Ext initialVars r.1.variables := by
  unfold splitLiveRanges at h
  dsimp only at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact splitRanges_ext ..
    · cases h
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem buildXTL_binv {cfg : Config.CompilerConfig} {src : Backend.RTL.function}
    {types : Backend.RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    FixedInjV f.variables ∧ MachineV f.variables := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  have key : ∀ m : BuildM (Array XBlock), Pres BInv m →
      m.run { variables := R.variables, fixedLocations := some fixedMachineLocations } = .ok a →
      BInv a.2 := fun m hm hx => by unfold Pres at hm; exact hm _ (binv_init hV) _ _ hx
  have hb : BInv a.2 := by
    refine key _ ?_ hx
    refine pres_bind ?_ fun _ => ?_
    · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
      refine pres_forIn' _ _ _ fun _ _ _ => ?_
      exact pres_bind (pres_makeBlock ..) fun _ => pres_pure _ _
    · pres_tac
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨_, _, _, _, hinj, hmach⟩ := hb
  exact ⟨hinj, hmach⟩

/-! ## Spill rounds -/

/-- The spill-state invariant: the variable array extends `v0` with unfixed variables. -/
def SInv (v0 : Array Variable) (s : SpillState) : Prop := Ext v0 s.variables

theorem pres_unfold {σ α : Type} {I : σ → Prop} {m : StateT σ (Except String) α} :
    Pres I m ↔ ∀ s, I s → ∀ a s', m.run s = .ok (a, s') → I s' := by unfold Pres; rfl

theorem pres_modify (v0 : Array Variable) (f : SpillState → SpillState)
    (hf : ∀ s, (f s).variables = s.variables) : Pres (SInv v0) (modify f : SpillM Unit) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    Except.pure, Except.ok.injEq] at h
  cases h; unfold SInv; rw [hf]; exact hs

theorem pres_get_s (v0 : Array Variable) : Pres (SInv v0) (get : SpillM SpillState) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, Except.pure,
    Except.ok.injEq] at h
  cases h; exact hs

theorem pres_map {σ α β : Type} {I : σ → Prop} {m : StateT σ (Except String) α} (g : α → β)
    (hm : Pres I m) : Pres I (g <$> m) := by
  rw [pres_unfold] at hm ⊢; intro s hs b s' h
  simp only [Functor.map, StateT.map, StateT.run, bind, Except.bind] at h
  split at h
  · cases h
  · next p hp =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact hm s hs p.1 p.2 hp

theorem pres_forM {σ α : Type} {I : σ → Prop} (f : α → StateT σ (Except String) PUnit)
    (hf : ∀ a, Pres I (f a)) : ∀ L : List α, Pres I (L.forM f)
  | [] => by simpa using pres_pure I PUnit.unit
  | a :: L => by
      show Pres I (f a >>= fun _ => L.forM f)
      exact pres_bind (hf a) fun _ => pres_forM f hf L

theorem pres_killValue (v0 : Array Variable) (x : Nat) : Pres (SInv v0) (killValue x) :=
  pres_modify v0 _ fun _ => rfl
theorem pres_rememberValue (v0 : Array Variable) (x y : Nat) : Pres (SInv v0) (rememberValue x y) :=
  pres_modify v0 _ fun _ => rfl
theorem pres_emitSpill (v0 : Array Variable) (i : XInstruction) : Pres (SInv v0) (emitSpill i) :=
  pres_modify v0 _ fun _ => rfl

theorem pres_spillTemporary (v0 : Array Variable) (x : Nat) : Pres (SInv v0) (spillTemporary x) := by
  rw [pres_unfold]; intro s hs a s' h
  simp only [spillTemporary, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.bind, Except.pure] at h
  cases hv : s.variables[x]? with
  | none =>
      rw [hv] at h
      simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind] at h
  | some info =>
      rw [hv] at h
      simp only [StateT.bind, StateT.pure, set, StateT.set] at h
      obtain ⟨_, rfl⟩ := h
      exact Ext.trans hs (Ext.push _ _ rfl)

macro "spres_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply pres_killValue
  | with_reducible apply pres_rememberValue
  | with_reducible apply pres_emitSpill
  | with_reducible apply pres_spillTemporary
  | with_reducible apply pres_get_s
  | with_reducible apply pres_modify; intro _; rfl
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_map
  | with_reducible apply pres_bind
  | split))

theorem pres_reloadValue (v0 : Array Variable) (sp : IndexSet) (x : Nat) :
    Pres (SInv v0) (reloadValue sp x) := by
  unfold reloadValue; spres_tac

theorem pres_saveValue (v0 : Array Variable) (sp : IndexSet) (x : Nat) :
    Pres (SInv v0) (saveValue sp x) := by
  unfold saveValue; spres_tac

theorem pres_reloadBuiltin (v0 : Array Variable) (sp : IndexSet) :
    ∀ a, Pres (SInv v0) (reloadBuiltin sp a)
  | .BA x => by unfold reloadBuiltin; exact pres_bind (pres_reloadValue ..) fun _ => pres_pure _ _
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact pres_bind (pres_reloadBuiltin v0 sp h) fun _ =>
        pres_bind (pres_reloadBuiltin v0 sp l) fun _ => pres_pure _ _
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact pres_bind (pres_reloadBuiltin v0 sp h) fun _ =>
        pres_bind (pres_reloadBuiltin v0 sp l) fun _ => pres_pure _ _
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by unfold reloadBuiltin; exact pres_pure _ _

theorem pres_saveBuiltin (v0 : Array Variable) (sp : IndexSet) :
    ∀ a, Pres (SInv v0) (saveBuiltin sp a)
  | .BR x => by
      unfold saveBuiltin; exact pres_bind (pres_saveValue ..) fun _ => pres_pure _ _
  | .BR_none => by unfold saveBuiltin; exact pres_pure _ _
  | .BR_splitlong h l => by
      unfold saveBuiltin
      exact pres_bind (pres_saveBuiltin v0 sp h) fun _ =>
        pres_bind (pres_saveBuiltin v0 sp l) fun _ => pres_pure _ _

theorem pres_spillInstruction (v0 : Array Variable) (sp : IndexSet) (age : Nat) (i : XInstruction) :
    Pres (SInv v0) (spillInstruction sp age i) := by
  unfold spillInstruction
  refine pres_bind (pres_modify _ _ fun _ => rfl) fun _ => ?_
  split
  all_goals repeat (first
    | (intro _)
    | (dsimp only)
    | with_reducible apply pres_killValue
    | with_reducible apply pres_rememberValue
    | with_reducible apply pres_emitSpill
    | with_reducible apply pres_spillTemporary
    | with_reducible apply pres_reloadValue
    | with_reducible apply pres_saveValue
    | with_reducible apply pres_reloadBuiltin
    | with_reducible apply pres_saveBuiltin
    | with_reducible apply pres_mapM
    | with_reducible apply pres_forM
    | (with_reducible apply pres_modify; intro _; rfl)
    | with_reducible apply pres_throw
    | with_reducible apply pres_pure
    | with_reducible apply pres_map
    | with_reducible apply pres_bind
    | split)

theorem spillTraversal_ext (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r : Array XBlock × SpillState × IndexSet) (v0 : Array Variable)
    (hs : Ext v0 state.variables)
    (h : spillTraversal original spilled maxAge pending visited blocks state = .ok r) :
    Ext v0 r.2.1.variables := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  · cases h; exact hs
  · rename_i ih; exact ih r hs h
  · cases h
  case case4 visited blocks st0 index eqs pend hv block hblock st ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      dsimp only at h
      have hst' : Ext v0 st'.variables := by
        have hp := pres_forM (I := SInv v0) _ (fun x => pres_spillStep (b := touchesOutside block) (fun _ h => h)
          (pres_spillInstruction v0 spilled maxAge x)) block.instructions
        rw [pres_unfold] at hp
        exact hp st hs _ _ hrun
      have ih' := ih st' r hst'
      rw [LivenessSound.filterMap_attach_eq block.successors (fun successor =>
          match original.blocks[successor]? with
          | some next => if (next.predecessors.length == 1) = true then some (successor, st'.equations) else none
          | none => none) _ (fun x => by
            rcases x with ⟨x, _⟩; simp only [dite_eq_ite]; cases original.blocks[x]? <;> rfl)] at ih'
      exact ih' h

theorem insertSpills_ext {original : XFunction} {spilled : IndexSet} {round : Nat}
    {g : XFunction} {n : Nat} (h : insertSpills original spilled round = .ok (g, n)) :
    Ext original.variables g.variables := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    cases h
    exact spillTraversal_ext _ _ _ _ _ _ _ _ _ (Ext.refl _) hr

/-- Fixed-location facts that survive extension by unfixed variables. -/
def FixedV (v : Array Variable) : Prop := FixedInjV v ∧ MachineV v

theorem fixedAt_ext_back {v v' : Array Variable} (hv : Ext v v') {i : Nat} {l : loc}
    (h : fixedAt v' i = some l) : fixedAt v i = some l := by
  by_cases hi : i < v.size
  · unfold fixedAt at h ⊢; rwa [hv.2.1 i hi] at h
  · unfold fixedAt at h
    cases hx : v'[i]? with
    | none => rw [hx] at h; cases h
    | some x => rw [hx] at h; simp [hv.2.2 i x (by omega) hx] at h

theorem FixedV.ext {v v' : Array Variable} (hv : Ext v v') (h : FixedV v) : FixedV v' := by
  refine ⟨fun i j l hi hj => h.1 i j l (fixedAt_ext_back hv hi) (fixedAt_ext_back hv hj), fun m => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 m
  refine ⟨by have := hv.1; omega, ?_⟩
  unfold fixedAt at h2 ⊢; rw [hv.2.1 _ h1]; exact h2

theorem roundsTrace_fixedV {cfg : Config.CompilerConfig} {context : AllocationContext}
    {original : XFunction} (horig : FixedV original.variables) :
    ∀ round spilled r, BudgetAnnotation.roundsTrace cfg context original round spilled = .ok r →
      FixedV r.1.variables
  | round, spilled, r, h => by
      unfold BudgetAnnotation.roundsTrace at h
      dsimp only at h
      split at h
      · obtain ⟨⟨g, n⟩, hg, h⟩ := ex_bind_eq_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, _⟩ := hg
        have hgv := horig
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        split at h
        · obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; exact hgv
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · split at h
            · exact roundsTrace_fixedV horig _ _ r h
            · cases h
      · obtain ⟨⟨g, n⟩, hg, h⟩ := ex_bind_eq_ok h
        have hgv : FixedV g.variables := horig.ext (insertSpills_ext hg)
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
        split at h
        · obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; exact hgv
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · split at h
            · exact roundsTrace_fixedV horig _ _ r h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

theorem eliminateDeadCode_vars (f : XFunction) (L : Liveness) :
    (eliminateDeadCode f L).1.variables = f.variables := rfl

theorem fixedAt_of_variableInfo {f : XFunction} {i : Nat} {l : loc}
    (h : (variableInfo f i).fixed = some l) : fixedAt f.variables i = some l := by
  unfold variableInfo at h; unfold fixedAt
  cases hv : f.variables[i]? with
  | none => rw [hv] at h; cases h
  | some x => rw [hv] at h; exact h

theorem variableInfo_of_fixedAt {f : XFunction} {i : Nat} {l : loc}
    (h : fixedAt f.variables i = some l) : (variableInfo f i).fixed = some l := by
  unfold variableInfo; unfold fixedAt at h
  cases hv : f.variables[i]? with
  | none => rw [hv] at h; cases h
  | some x => rw [hv] at h; exact h

theorem locDisjoint_R_of_ne {m : mreg} {l : loc} (h : l ≠ .R m) : locDisjoint (.R m) l = true := by
  rw [locDisjoint_iff]
  cases l with
  | R m' => exact fun e => h (e ▸ rfl)
  | S _ _ _ => trivial

theorem FixedV.separated {f : XFunction} (h : FixedV f.variables) : FixedSeparated f := by
  intro i j m l hij hi hj
  apply locDisjoint_R_of_ne
  rintro rfl
  exact hij (h.1 i j _ (fixedAt_of_variableInfo hi) (fixedAt_of_variableInfo hj))

theorem FixedV.machine {f : XFunction} (h : FixedV f.variables) : MachineFixed f :=
  fun m _ => variableInfo_of_fixedAt (h.2 m).2

/-- Every allocated XTL function keeps machine register `m` as variable `machineIndex m`, fixed to `m`,
and no two variables share a fixed location; hence `FixedSeparated` and `MachineFixed`. -/
theorem trace_fixedV {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : BudgetAnnotation.Trace}
    (h : BudgetAnnotation.allocateTrace cfg context source = .ok t) : FixedV t.function.variables := by
  unfold BudgetAnnotation.allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨types, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have h0 := buildXTL_binv hinit
    exact roundsTrace_fixedV (cfg := cfg) (context := context)
      (by rw [eliminateDeadCode_vars]; exact h0) _ _ _ hr
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

theorem trace_fixedSeparated {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : BudgetAnnotation.Trace}
    (h : BudgetAnnotation.allocateTrace cfg context source = .ok t) : FixedSeparated t.function :=
  (trace_fixedV h).separated

theorem trace_machineFixed {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : BudgetAnnotation.Trace}
    (h : BudgetAnnotation.allocateTrace cfg context source = .ok t) : MachineFixed t.function :=
  (trace_fixedV h).machine

end CompCert4Lean.Allocator.Complete.XTLFixed
