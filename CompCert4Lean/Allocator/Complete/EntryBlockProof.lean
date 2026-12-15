import CompCert4Lean.Allocator.Complete.EntryPremises
import CompCert4Lean.Allocator.Complete.LivenessRounds
import CompCert4Lean.Allocator.Complete.TraceConflicts
import CompCert4Lean.Allocator.Complete.LTLWF
import CompCert4Lean.Allocator.Complete.RangeOrigins
import CompCert4Lean.Allocator.Complete.SpillLiveness

/-!
# The entry block of a successful allocation (E1)

`entryBlockFacts`: the data-level entry-block facts `EntryPremises.EntryBlockFacts`.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.EntryBlockProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises LivenessSound

/-! ## Running the build monad -/

theorem run_bind {σ α β : Type} {m : StateT σ (Except String) α} {f : α → StateT σ (Except String) β}
    {s s'' : σ} {b : β} (h : (m >>= f).run s = .ok (b, s'')) :
    ∃ a s', m.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i p hp; exact ⟨p.1, p.2, hp, h⟩

theorem run_pure {σ α : Type} {a b : α} {s s' : σ}
    (h : (pure a : StateT σ (Except String) α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem run_throw {σ α : Type} {e : String} {b : α} {s s' : σ}
    (h : (throw e : StateT σ (Except String) α).run s = .ok (b, s')) : False := by
  simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  cases h

theorem run_lift {σ α : Type} {e : Except String α} {b : α} {s s' : σ}
    (h : (monadLift e : StateT σ (Except String) α).run s = .ok (b, s')) : e = .ok b ∧ s' = s := by
  cases e <;> simp [StateT.run, monadLift, MonadLift.monadLift, StateT.lift, Except.bind, bind,
    pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- `v'` keeps `v` as a prefix. -/
def Prefix (v v' : Array Variable) : Prop := v.size ≤ v'.size ∧ ∀ i < v.size, v'[i]? = v[i]?

theorem Prefix.refl (v : Array Variable) : Prefix v v := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Prefix.trans {a b c : Array Variable} (h1 : Prefix a b) (h2 : Prefix b c) : Prefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (by have := h1.1; omega)).trans (h1.2 i hi)⟩

theorem Prefix.push (v : Array Variable) (x : Variable) : Prefix v (v.push x) :=
  ⟨by simp, fun i hi => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hi]⟩

theorem Prefix.of_ext {v v' : Array Variable} (h : Ext v v') : Prefix v v' := ⟨h.1, h.2.1⟩

theorem Prefix.fixedAt {v v' : Array Variable} (h : Prefix v v') {i : Nat} {l : loc}
    (hi : XTLFixed.fixedAt v i = some l) : XTLFixed.fixedAt v' i = some l := by
  unfold XTLFixed.fixedAt at hi ⊢
  rw [h.2 i (fixedAt_lt hi)]; exact hi

theorem locEqual_eq {a b : loc} (h : locEqual a b = true) : a = b := by
  unfold locEqual at h; split at h
  · assumption
  · cases h

theorem fixed_loop_hit (l : loc) (L : List (loc × Nat)) (s : BuildState) (r : Option Nat × Unit)
    (h : forIn (m := StateT BuildState (Except String)) L ((none : Option Nat), ())
      (fun x _ => if locEqual x.1 l = true then StateT.pure (ForInStep.done (some x.2, ()))
        else StateT.pure (ForInStep.yield (none, ()))) s = .ok (r, s)) :
    ∀ k, r.1 = some k → ∃ p ∈ L, locEqual p.1 l = true ∧ p.2 = k := by
  induction L with
  | nil => intro k hk; simp [forIn, StateT.pure, pure, Except.pure] at h; subst h; cases hk
  | cons x L ih =>
      rw [List.forIn_cons] at h
      by_cases hx : locEqual x.1 l = true
      · simp [hx, bind, StateT.bind, StateT.pure, pure, Except.bind, Except.pure] at h
        intro k hk; subst h; cases hk
        exact ⟨x, by simp, hx, rfl⟩
      · simp only [hx, Bool.false_eq_true, ite_false, bind, StateT.bind] at h
        intro k hk
        obtain ⟨p, hp, h1, h2⟩ := ih h k hk
        exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩

theorem run_fixed (l : loc) {s s' : BuildState} {v : Nat} (hs : BInv s)
    (h : (fixed l).run s = .ok (v, s')) :
    XTLFixed.fixedAt s'.variables v = some l ∧ Prefix s.variables s'.variables ∧ BInv s' := by
  have hp := pres_fixed l
  unfold Pres at hp
  have hinv := hp s hs v s' h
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
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, Prefix.refl _, hinv⟩
      obtain ⟨p, hp, h1, h2⟩ := fixed_loop_hit l locs.toList s r hr k hr1
      rw [← h2, ← locEqual_eq h1]; exact hcov1 p hp
  | none =>
      rw [hr1] at h
      simp [StateT.bind, StateT.pure, set, StateT.set, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fixedAt_push_size _ _, Prefix.push _ _, hinv⟩

theorem run_fixedPairs : ∀ (L : List (rpair loc)) {s s' : BuildState} {vs : List Nat}, BInv s →
    (fixedPairs L).run s = .ok (vs, s') →
    vs.length = L.length ∧ Prefix s.variables s'.variables ∧ BInv s' ∧
      ∀ i < L.length, ∃ l v, L[i]? = some (.One l) ∧ vs[i]? = some v ∧
        XTLFixed.fixedAt s'.variables v = some l
  | [], s, s', vs, hs, h => by
      unfold fixedPairs at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨rfl, Prefix.refl _, hs, fun i hi => by simp at hi⟩
  | x :: L, s, s', vs, hs, h => by
      unfold fixedPairs at h
      rw [List.mapM_cons] at h
      obtain ⟨v, s1, h1, h⟩ := run_bind h
      obtain ⟨rest, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      cases x with
      | Twolong => exact (run_throw h1).elim
      | One l =>
          obtain ⟨hv, hp1, hs1⟩ := run_fixed l hs h1
          obtain ⟨hlen, hp2, hs2, hrest⟩ := run_fixedPairs L hs1 h2
          refine ⟨by simp [hlen], hp1.trans hp2, hs2, fun i hi => ?_⟩
          cases i with
          | zero => exact ⟨l, v, rfl, rfl, hp2.fixedAt hv⟩
          | succ i =>
              obtain ⟨l', v', h1', h2', h3'⟩ := hrest i (by simpa using hi)
              exact ⟨l', v', by simpa using h1', by simpa using h2', h3'⟩

theorem run_fresh (t : typ) {s s' : BuildState} {v : Nat} (h : (fresh t).run s = .ok (v, s')) :
    Prefix s.variables s'.variables := by
  simp [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Prefix.push _ _

theorem run_fresh_eq (t : typ) {s s' : BuildState} {v : Nat} (h : (fresh t).run s = .ok (v, s')) :
    v = s.variables.size ∧ s'.variables = s.variables.push { type := t } := by
  simp [fresh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    StateT.set, pure, StateT.pure, Except.bind, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- What `parallel` builds: nothing, one move unless the pair is trivial, or a parallel move. -/
theorem run_parallel (a b : List Nat) {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) :
    a.length = b.length ∧ Prefix s.variables s'.variables ∧
      ((a = [] ∧ code = []) ∨ (∃ x y, a = [x] ∧ b = [y] ∧ code = if x = y then [] else [.move x y]) ∨
        (2 ≤ a.length ∧ ∃ it ft, code = [.parmove a b it ft])) := by
  unfold parallel at h
  dsimp only at h
  split at h
  · rename_i hc
    have hlen : a.length = b.length := by simpa using hc
    refine ⟨hlen, ?_⟩
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨Prefix.refl _, .inl ⟨rfl, rfl⟩⟩
    · rename_i x y
      obtain ⟨hm, rfl⟩ := run_lift h
      refine ⟨Prefix.refl _, .inr (.inl ⟨x, y, rfl, rfl, ?_⟩)⟩
      unfold moveList at hm
      by_cases hxy : x = y <;> simp_all [Except.pure, pure, bind, Except.bind]
    · rename_i hnil hone
      obtain ⟨it, s2, h2, h⟩ := run_bind h
      obtain ⟨ft, s3, h3, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      refine ⟨(run_fresh _ h2).trans (run_fresh _ h3), .inr (.inr ⟨?_, it, ft, rfl⟩)⟩
      match a, b, hlen with
      | [], [], _ => exact (hnil rfl rfl).elim
      | [x], [y], _ => exact (hone x y rfl rfl).elim
      | _ :: _ :: _, _, _ => simp
  · obtain ⟨u, s1, h1, _⟩ := run_bind h
    exact (run_throw h1).elim

/-- The temporaries of the parallel move `parallel` builds are fresh. -/
theorem run_parallel_temps (a b : List Nat) {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) :
    ∀ it ft, code = [.parmove a b it ft] →
      s.variables.size ≤ it ∧ s.variables.size ≤ ft ∧ it < s'.variables.size ∧
        ft < s'.variables.size ∧ XTLFixed.fixedAt s'.variables it = none ∧
        XTLFixed.fixedAt s'.variables ft = none := by
  intro it' ft' hc
  have hsh := (run_parallel a b h).2.2
  unfold parallel at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨rfl, rfl⟩ := run_pure h; cases hc
    · exfalso
      subst hc
      rcases hsh with ⟨_, h⟩ | ⟨x, y, _, _, h⟩ | ⟨h, _⟩
      · cases h
      · split at h <;> cases h
      · simp_all
    · obtain ⟨it, s2, h2, h⟩ := run_bind h
      obtain ⟨ft, s3, h3, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      simp only [List.cons.injEq, XInstruction.parmove.injEq, and_true] at hc
      obtain ⟨-, -, rfl, rfl⟩ := hc
      obtain ⟨rfl, h2v⟩ := run_fresh_eq _ h2
      obtain ⟨rfl, h3v⟩ := run_fresh_eq _ h3
      rw [h3v, h2v]
      simp [XTLFixed.fixedAt, Array.getElem?_push, Array.getElem_push]; omega
  · obtain ⟨u, s1, h1, _⟩ := run_bind h
    exact (run_throw h1).elim

/-- A loop that pushes one element per list member. -/
theorem run_pushLoop {σ β γ : Type} :
    ∀ (L : List Nat) (g : (a : Nat) → a ∈ L → StateT σ (Except String) γ)
      (mk : (a : Nat) → a ∈ L → γ → β) (init r : Array β) (s s' : σ),
      (forIn' L init fun a h acc => do
          let c ← g a h
          pure (ForInStep.yield (acc.push (mk a h c)))).run s = .ok (r, s') →
      r.size = init.size + L.length ∧ (∀ k < init.size, r[k]? = init[k]?) ∧
        ∀ k (hk : k < L.length), ∃ c, r[init.size + k]? = some (mk L[k] (List.getElem_mem hk) c)
  | [], g, mk, init, r, s, s', h => by
      simp only [List.forIn'_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨rfl, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | a :: L, g, mk, init, r, s, s', h => by
      rw [List.forIn'_cons] at h
      obtain ⟨step, s1, h1, h⟩ := run_bind h
      obtain ⟨c, s0, h0, h1⟩ := run_bind h1
      obtain ⟨rfl, rfl⟩ := run_pure h1
      dsimp only at h
      obtain ⟨hsize, hkeep, hnew⟩ := run_pushLoop L (fun a h => g a (List.mem_cons_of_mem _ h))
        (fun a h => mk a (List.mem_cons_of_mem _ h)) _ r s1 s' h
      simp only [Array.size_push] at hsize hkeep hnew
      refine ⟨by simp [hsize]; omega, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hkeep k (by omega), Array.getElem?_push]; simp [Nat.ne_of_lt hk]
      · cases k with
        | zero =>
            refine ⟨c, ?_⟩
            rw [hkeep _ (by omega), Array.getElem?_push]; simp
        | succ k =>
            obtain ⟨c', hc'⟩ := hnew k (by simpa using hk)
            exact ⟨c', by rw [show init.size + (k + 1) = init.size + 1 + k by omega]; simpa using hc'⟩

theorem inv_pushLoop {σ β γ : Type} {Inv : σ → Prop} :
    ∀ (L : List Nat) (g : (a : Nat) → a ∈ L → StateT σ (Except String) γ)
      (mk : (a : Nat) → a ∈ L → γ → β) (init r : Array β) (s s' : σ),
      (∀ a h, Pres Inv (g a h)) →
      (forIn' L init fun a h acc => do
          let c ← g a h
          pure (ForInStep.yield (acc.push (mk a h c)))).run s = .ok (r, s') → Inv s → Inv s' := by
  intro L g mk init r s s' hg h hs
  have hp : Pres Inv (forIn' L init fun a h acc => do
      let c ← g a h
      pure (ForInStep.yield (acc.push (mk a h c)))) :=
    pres_forIn' _ _ _ fun a h _ => pres_bind (hg a h) fun _ => pres_pure _ _
  unfold Pres at hp
  exact hp s hs _ _ h

/-! ## The build only grows the variable table -/

/-- The build invariant, with a variable table of at least `k` entries. -/
def GrowInv (k : Array Variable) (s : BuildState) : Prop := BInv s ∧ Prefix k s.variables

theorem g_fresh (k : Array Variable) (t : typ) : Pres (GrowInv k) (fresh t) := by
  have hp := pres_fresh t
  unfold Pres at hp ⊢
  intro s hs a s' h
  exact ⟨hp s hs.1 a s' h, hs.2.trans (run_fresh t h)⟩

theorem g_fixed (k : Array Variable) (l : loc) : Pres (GrowInv k) (fixed l) := by
  unfold Pres
  intro s hs a s' h
  obtain ⟨-, hp, hb⟩ := run_fixed l hs.1 h
  exact ⟨hb, hs.2.trans hp⟩

theorem g_fixedPairs (k : Array Variable) (L : List (rpair loc)) : Pres (GrowInv k) (fixedPairs L) := by
  unfold fixedPairs
  refine pres_mapM _ (fun p => ?_) L
  split
  · exact g_fixed k _
  · exact pres_throw _ _

theorem g_resultLocation (k : Array Variable) (sg : signature) : Pres (GrowInv k) (resultLocation sg) := by
  unfold resultLocation; split
  · exact pres_pure _ _
  · exact pres_throw _ _

theorem g_parallel (k : Array Variable) (a b : List Nat) : Pres (GrowInv k) (parallel a b) := by
  unfold Pres
  intro s hs code s' h
  have hp := pres_parallel a b
  unfold Pres at hp
  exact ⟨hp s hs.1 code s' h, hs.2.trans (run_parallel a b h).2.1⟩

macro "grow_tac" : tactic => `(tactic| repeat (first
  | (intro _)
  | (dsimp only)
  | with_reducible apply g_fresh
  | with_reducible apply g_fixed
  | with_reducible apply g_fixedPairs
  | with_reducible apply g_resultLocation
  | with_reducible apply g_parallel
  | with_reducible apply pres_monadLift
  | with_reducible apply pres_lift
  | with_reducible apply pres_throw
  | with_reducible apply pres_pure
  | with_reducible apply pres_bind
  | with_reducible apply pres_ite
  | split))

theorem g_makeBlock (k : Array Variable) cfg sg types ranges info ins :
    Pres (GrowInv k) (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  grow_tac

/-! ## The entry block `buildXTL` builds -/

theorem buildXTL_entry {cfg : Config.CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∃ (ranges : RangeState) (parameters : IndexMap) (instructions : Array (RTL.node × RTL.instruction))
      (entry : Nat) (locations : List Nat) (code : List XInstruction),
      splitLiveRanges src types = .ok (ranges, parameters, instructions) ∧
      instructions.toList.findIdx? (fun pair => regKey pair.1 == regKey src.fn_entrypoint) = some entry ∧
      f.blocks.size = instructions.size + 1 ∧ f.entry = instructions.size ∧
      (∀ k (hk : k < instructions.size), ∃ b, f.blocks[k]? = some b ∧ b.source = instructions[k].1) ∧
      f.blocks[instructions.size]? = some
        { source := Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
            (1 + instructions.foldl (fun highest pair => max highest (regKey pair.1)) 0)
          instructions := code ++ [.branch src.fn_entrypoint], successors := [entry] } ∧
      ranges.variables.size ≤ f.variables.size ∧
      locations.length = (Conventions.loc_parameters cfg src.fn_sig).length ∧
      (∀ i < (Conventions.loc_parameters cfg src.fn_sig).length, ∃ l v,
        (Conventions.loc_parameters cfg src.fn_sig)[i]? = some (.One l) ∧ locations[i]? = some v ∧
          XTLFixed.fixedAt f.variables v = some l) ∧
      let destinations := src.fn_params.map fun r => rangeRoot ranges.parents ((parameters[regKey r]?).getD 0)
      locations.length = destinations.length ∧
      ((locations = [] ∧ code = []) ∨
        (∃ x y, locations = [x] ∧ destinations = [y] ∧ code = if x = y then [] else [.move x y]) ∨
        (2 ≤ locations.length ∧ ∃ it ft, code = [.parmove locations destinations it ft])) ∧
      (∀ it ft, code = [.parmove locations destinations it ft] →
        ranges.variables.size ≤ it ∧ ranges.variables.size ≤ ft ∧ it < f.variables.size ∧
          ft < f.variables.size ∧ XTLFixed.fixedAt f.variables it = none ∧
          XTLFixed.fixedAt f.variables ft = none) ∧
      Prefix ranges.variables f.variables := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hx
  obtain ⟨loopBlocks, s1, h1, hx⟩ := run_bind hx
  have hloop := run_pushLoop _ _ _ _ _ _ _ h1
  have hg1 : GrowInv R.variables s1 :=
    inv_pushLoop _ _ _ _ _ _ _ (fun _ _ => g_makeBlock ..) h1 ⟨binv_init hV, Prefix.refl _⟩
  have hb1 := hg1.1
  obtain ⟨hlsize, -, hlnew⟩ := hloop
  simp only [List.length_range', Std.Legacy.Range.size, Array.size_empty, Nat.zero_add, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.getElem_range', Nat.one_mul] at hlsize hlnew
  split at hx
  · rename_i entry hentry
    obtain ⟨locations, s2, h2, hx⟩ := run_bind hx
    obtain ⟨code, s3, h3, hx⟩ := run_bind hx
    obtain ⟨rfl, rfl⟩ := run_pure hx
    obtain ⟨hl1, hp2, hb2, hl2⟩ := run_fixedPairs _ hb1 h2
    obtain ⟨hl3, hp3, hl4⟩ := run_parallel _ _ h3
    have htemps := run_parallel_temps _ _ h3
    refine ⟨R, P, I, entry, locations, code, hr, hentry, ?_, ?_, ?_, ?_,
      Nat.le_trans hg1.2.1 (Nat.le_trans hp2.1 hp3.1), hl1, fun i hi => ?_, hl3, hl4,
      fun it ft hc => ?_, hg1.2.trans (hp2.trans hp3)⟩
    · simp [hlsize]
    · simp [hlsize]
    · intro k hk
      obtain ⟨c, hc⟩ := hlnew k hk
      have hks : k < loopBlocks.size := by omega
      simp only [Array.getElem?_push, Array.size_modify, Nat.ne_of_lt hks, ↓reduceIte,
        Array.getElem?_modify, hc]
      split <;> exact ⟨_, rfl, rfl⟩
    · rw [Array.getElem?_push]; simp [hlsize]
    · obtain ⟨l, v, h1, h2, h3⟩ := hl2 i hi
      exact ⟨l, v, h1, h2, hp3.fixedAt h3⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := htemps it ft hc
      have := Nat.le_trans hg1.2.1 hp2.1
      exact ⟨by omega, by omega, a3, a4, a5, a6⟩
  · exact (run_throw hx).elim

/-! ## The entry block through a spill round -/

/-- A visited block is never rewritten again. -/
theorem spillTraversal_keep (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r : Array XBlock × SpillState × IndexSet) (k : Nat)
    (hk : visited.contains k = true)
    (h : spillTraversal original spilled maxAge pending visited blocks state = .ok r) :
    r.1[k]? = blocks[k]? := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  · cases h; rfl
  · rename_i ih; exact ih r hk h
  · cases h
  case case4 visited blocks st0 index eqs pend hv block hblock st ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      dsimp only at h
      have ih' := ih st' r
      dsimp only at ih'
      rw [filterMap_attach_eq block.successors (fun successor =>
          match original.blocks[successor]? with
          | some next => if (next.predecessors.length == 1) = true then some (successor, st'.equations) else none
          | none => none) _ (fun x => by
            rcases x with ⟨x, _⟩; simp only [dite_eq_ite]; cases original.blocks[x]? <;> rfl)] at ih'
      rw [ih' (by rw [Std.TreeSet.contains_insert]; simp [hk]) h, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      have hne : index ≠ k := fun he => by subst he; simp [hk] at hv
      simp [hne]

/-- The first pending block is rewritten from the given equations and an empty code buffer. -/
theorem spillTraversal_head (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (index : Nat) (eqs : List Equation) (pending : List (Nat × List Equation)) (visited : IndexSet)
    (blocks : Array XBlock) (state : SpillState) (r : Array XBlock × SpillState × IndexSet)
    (block : XBlock) (hv : visited.contains index = false) (hblock : original.blocks[index]? = some block)
    (hsize : blocks.size = original.blocks.size)
    (h : spillTraversal original spilled maxAge ((index, eqs) :: pending) visited blocks state = .ok r) :
    ∃ st, (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run
        { state with equations := eqs, code := #[] } = .ok ((), st) ∧
      r.1[index]? = some { block with instructions := st.code.toList } := by
  rw [spillTraversal] at h
  simp only [hv, Bool.false_eq_true, ↓reduceDIte] at h
  split at h
  · rename_i heq; rw [hblock] at heq; cases heq
  · rename_i block' heq
    rw [hblock] at heq; cases heq
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      refine ⟨st', hrun, ?_⟩
      dsimp only at h
      rw [spillTraversal_keep _ _ _ _ _ _ _ _ index (by rw [Std.TreeSet.contains_insert]; simp) h,
        Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      have hlt : index < blocks.size := by
        rw [hsize]; exact (Array.getElem?_eq_some_iff.mp hblock).1
      simp [hlt]

/-- In a spill round the entry block is rewritten first, from no equations and an empty buffer. -/
theorem insertSpills_entry {original : XFunction} {spilled : IndexSet} {round : Nat}
    {g : XFunction} {n : Nat} {block : XBlock} (hblock : original.blocks[original.entry]? = some block)
    (h : insertSpills original spilled round = .ok (g, n)) :
    g.entry = original.entry ∧ ∃ maxAge st,
      (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run
        { variables := original.variables } = .ok ((), st) ∧
      g.blocks[original.entry]? = some { block with instructions := st.code.toList } := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.cons_append, List.map_cons] at hr
    obtain ⟨st, hst, hget⟩ := spillTraversal_head _ _ _ _ _ _ _ _ _ _ block (by simp) hblock rfl hr
    exact ⟨rfl, _, st, hst, hget⟩

theorem run_forM_append {σ α : Type} {f : α → StateT σ (Except String) PUnit} :
    ∀ (l1 l2 : List α) {s s'' : σ}, ((l1 ++ l2).forM f).run s = .ok ((), s'') →
      ∃ s', (l1.forM f).run s = .ok ((), s') ∧ (l2.forM f).run s' = .ok ((), s'')
  | [], l2, s, s'', h => ⟨s, rfl, h⟩
  | a :: l1, l2, s, s'', h => by
      rw [List.cons_append] at h
      simp only [List.forM] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨s', h2, h3⟩ := run_forM_append l1 l2 h
      refine ⟨s', ?_, h3⟩
      simp only [List.forM]
      simp only [StateT.run, bind, StateT.bind, Except.bind] at h1 h2 ⊢
      rw [h1]; exact h2

theorem spill_branch {spilled : IndexSet} {maxAge : Nat} {b : Bool} {P : List XInstruction}
    {node : RTL.node} {s0 st : SpillState}
    (h : ((P ++ [XInstruction.branch node]).forM (spillStep spilled maxAge b)).run s0 = .ok ((), st)) :
    ∃ stP, (P.forM (spillStep spilled maxAge b)).run s0 = .ok ((), stP) ∧
      st.code.toList = stP.code.toList ++ [.branch node] := by
  obtain ⟨stP, h1, h⟩ := run_forM_append _ _ h
  refine ⟨stP, h1, ?_⟩
  simp only [List.forM] at h
  obtain ⟨_, s1, hb, h0⟩ := run_bind h
  obtain ⟨-, rfl⟩ := run_pure h0
  obtain ⟨s2, hs2, rfl⟩ := SpillStep.spillStep_run hb
  simp only [SpillStep.clearIf_code]
  have hc : (SpillStep.clearIf b stP).code = stP.code := SpillStep.clearIf_code b stP
  generalize SpillStep.clearIf b stP = t at hs2 hc
  rw [← hc]
  simp [spillInstruction, emitSpill, StateT.run, bind, StateT.bind,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.bind,
    Except.pure] at hs2
  subst hs2
  simp

theorem run_forM_kill : ∀ (l : List Nat) (s : SpillState),
    ∃ s', (l.forM killValue).run s = .ok ((), s') ∧ s'.code = s.code
  | [], s => ⟨s, rfl, rfl⟩
  | x :: l, s => by
      obtain ⟨s', h, hc⟩ := run_forM_kill l { s with equations := killEquation x s.equations }
      refine ⟨s', ?_, hc⟩
      simp only [List.forM]
      exact h

/-- A spill round rewrites the entry moves only by turning a single move between spilled variables
into a reload into a fresh temporary and a spill. -/
theorem spill_entry_shape (spilled : IndexSet) (maxAge : Nat) (V : Array Variable)
    (pairs : List (Nat × Nat)) (it ft : Nat) (st : SpillState)
    (hlt : ∀ p ∈ pairs, p.1 < V.size ∧ p.2 < V.size)
    (b : Bool)
    (h : ((entryCode pairs it ft).forM (spillStep spilled maxAge b)).run { variables := V } =
      .ok ((), st)) :
    st.code.toList = entryCode pairs it ft ∨
      ∃ s d tmp, pairs = [(s, d)] ∧ st.code.toList = [.reload s tmp, .spill tmp d] ∧
        V.size ≤ tmp ∧ tmp ≠ s ∧ tmp ≠ d := by
  unfold entryCode at h ⊢
  split at h
  · obtain ⟨-, rfl⟩ := run_pure h; exact .inl rfl
  · rename_i src dst
    have hs := hlt (src, dst) (by simp)
    simp only [List.forM] at h
    obtain ⟨u, st0, h0, h⟩ := run_bind h
    obtain ⟨-, rfl⟩ := run_pure h
    obtain ⟨st1, h1, rfl⟩ := SpillStep.spillStep_run h0
    rw [show SpillStep.clearIf b ({ variables := V } : SpillState) = { variables := V } by
      cases b <;> rfl] at h1
    simp only [SpillStep.clearIf_code]
    clear h0
    by_cases hc : (spilled.contains src && spilled.contains dst) = true
    · simp only [Bool.and_eq_true] at hc
      right
      refine ⟨src, dst, V.size, rfl, ?_, Nat.le_refl _, by omega, by omega⟩
      simp [spillInstruction, hc, reloadValue, spillTemporary, emitSpill, killValue, rememberValue,
        trimEquations, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
        StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
        Except.bind, Except.pure, Array.getElem?_eq_getElem hs.1] at h1
      subst h1; rfl
    · left
      simp only [Bool.and_eq_true, not_and] at hc
      have hc' : (spilled.contains src && spilled.contains dst) = false := by
        cases h1 : spilled.contains src <;> cases h2 : spilled.contains dst <;> simp_all
      by_cases hf : (fixedOutside dst && !spilled.contains dst) = true
      · simp [hf, spillInstruction, emitSpill, killValue,
          trimEquations, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
          StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
          Except.bind, Except.pure] at h1
        subst h1; rfl
      · simp only [Bool.not_eq_true] at hf
        simp [hf, hc', spillInstruction, reloadValue, spillTemporary, emitSpill, killValue, rememberValue,
          trimEquations, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
          StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
          Except.bind, Except.pure] at h1
        subst h1; rfl
  · rename_i hnil hone
    simp only [List.forM] at h
    obtain ⟨u, st0, h0, h⟩ := run_bind h
    obtain ⟨-, rfl⟩ := run_pure h
    obtain ⟨st1, h1, rfl⟩ := SpillStep.spillStep_run h0
    rw [show SpillStep.clearIf b ({ variables := V } : SpillState) = { variables := V } by
      cases b <;> rfl] at h1
    simp only [SpillStep.clearIf_code]
    clear h0
    simp only [spillInstruction] at h1
    obtain ⟨u, st2, h2, h1⟩ := run_bind h1
    obtain ⟨u, st3, h3, h1⟩ := run_bind h1
    obtain ⟨st4, h4, hc⟩ := run_forM_kill (pairs.map Prod.snd) st3
    rw [h4] at h1; cases h1
    left
    simp [emitSpill, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      pure, Except.pure] at h2 h3
    subst h2; subst h3
    rw [hc]; rfl

/-! ## The entry block through dead-code elimination -/

theorem elim_foldr_code (f : XFunction) (A : IndexSet) (c : List XInstruction) :
    ∀ P : List XInstruction,
      P.foldr (fun instruction (after, code) =>
        (liveBefore f instruction after, eliminateInstruction f instruction after ++ code)) (A, c) =
      ((P.foldr (fun instruction (after, code) =>
        (liveBefore f instruction after, eliminateInstruction f instruction after ++ code)) (A, [])).1,
       (P.foldr (fun instruction (after, code) =>
        (liveBefore f instruction after, eliminateInstruction f instruction after ++ code)) (A, [])).2 ++ c)
  | [] => rfl
  | i :: P => by
      simp only [List.foldr_cons]
      rw [elim_foldr_code f A c P]
      simp

theorem eliminateBlock_branch (f : XFunction) (P : List XInstruction) (node : RTL.node) (A : IndexSet) :
    eliminateBlock f (P ++ [.branch node]) A = eliminateBlock f P A ++ [.branch node] := by
  unfold eliminateBlock
  rw [List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil]
  have : (liveBefore f (.branch node) A, eliminateInstruction f (.branch node) A ++ []) = (A, [.branch node]) := by
    simp [liveBefore, eliminateInstruction]
  rw [this, elim_foldr_code]

/-! ## Emission keeps the slot counter growing -/

theorem parallelMoves_slot {allowed : List String} (integerTemp floatTemp : X86.Machregs.mreg)
    (hleft : ∀ (register : X86.Machregs.mreg) destination,
      Outcome allowed (fun _ => True) (emitMove (.R register) destination))
    (hright : ∀ source (register : X86.Machregs.mreg),
      Outcome allowed (fun _ => True) (emitMove source (.R register)))
    (hcopy : ∀ source destination,
      Outcome allowed (fun _ => True) (emitParallelCopy source destination integerTemp floatTemp))
    (moves : List (loc × loc)) (nextSlot : Nat)
    (code : List LTL.instruction) (hsafe : MovesSafe integerTemp floatTemp moves) :
    Outcome allowed (fun r => nextSlot ≤ r.2)
      (parallelMoves integerTemp floatTemp moves nextSlot code hsafe) := by
  induction moves, nextSlot, code, hsafe using parallelMoves.induct integerTemp floatTemp
  case case1 moves nextSlot code hsafe h =>
    rw [parallelMoves, dite_eq_left h]; exact Nat.le_refl _
  case case2 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved message hm =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · (rename_i h; exact (hleft _ _).of_error h)
      · rename_i h; cases h.symm.trans hm
    · rename_i h; rw [hready] at h; cases h
  case case3 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved preceding hpre message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hpre
      · split
        · (rename_i h; exact (hcopy _ _).of_error h)
        · rename_i h; cases h.symm.trans hc
    · rename_i h; rw [hready] at h; cases h
  case case4 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave fresh type saved preceding hpre pending copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_left (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hpre
      · rename_i preceding' h
        cases h.symm.trans hpre
        split
        · rename_i h; cases h.symm.trans hc
        · rename_i copy' h
          cases h.symm.trans hc
          exact ih.mono (fun _ h => h) fun _ h => Nat.le_trans (by have := (freshSlot_ge erased nextSlot).1; omega) h
    · rename_i h; rw [hready] at h; cases h
  case case5 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_right (by exact hsave)]
      split
      · (rename_i h; exact (hcopy _ _).of_error h)
      · rename_i h; cases h.symm.trans hc
    · rename_i h; rw [hready] at h; cases h
  case case6 moves nextSlot code hsafe h0 index hready hindex source destination erased herased
      temporary stackToStack hsave copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i index' hready'
      obtain rfl : index' = index := by rw [hready] at hready'; exact (Option.some.inj hready').symm
      dsimp only
      rw [dite_eq_right (by exact hsave)]
      split
      · rename_i h; cases h.symm.trans hc
      · rename_i copy' h
        cases h.symm.trans hc
        exact ih
    · rename_i h; rw [hready] at h; cases h
  case case7 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      message hm =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · (rename_i h; exact (hleft _ _).of_error h)
        · rename_i h; cases h.symm.trans hm
  case case8 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      spill hs message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hs
        · split
          · (rename_i h; exact (hright _ _).of_error h)
          · rename_i h; cases h.symm.trans hc
  case case9 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused fresh type saved
      spill hs saving copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_left (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hs
        · rename_i spill' h
          cases h.symm.trans hs
          split
          · rename_i h; cases h.symm.trans hc
          · rename_i copy' h
            cases h.symm.trans hc
            exact ih.mono (fun _ h => h) fun _ h => Nat.le_trans (by have := (freshSlot_ge moves nextSlot).1; omega) h
  case case10 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused message hc =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_right (by exact hused)]
        split
        · (rename_i h; exact (hright _ _).of_error h)
        · rename_i h; cases h.symm.trans hc
  case case11 moves nextSlot code hsafe h0 hready source sd hpick hany temporary hused copy hc ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_pos hany]
        rw [dite_eq_right (by exact hused)]
        split
        · rename_i h; cases h.symm.trans hc
        · rename_i copy' h
          cases h.symm.trans hc
          exact ih
  case case12 moves nextSlot code hsafe h0 hready source sd hpick hany ih =>
    rw [parallelMoves, dite_eq_right h0]
    split
    · rename_i h; rw [hready] at h; cases h
    · split
      · rename_i h; rw [hpick] at h; cases h
      · rename_i s' d' hpick'
        rw [hpick] at hpick'; cases hpick'
        dsimp only
        rw [dif_neg hany]
        exact ih.mono (fun _ h => h) fun _ h => Nat.le_trans (by
          have := (freshSlot_ge moves nextSlot).1; unfold anyNext anySlot; omega) h

/-- A postcondition of every successful result. -/
def OkP {α : Type} (Q : α → Prop) (x : Except String α) : Prop := ∀ a, x = .ok a → Q a

theorem okP_bind {α β : Type} {Q : β → Prop} {x : Except String α} {f : α → Except String β}
    (hf : ∀ a, OkP Q (f a)) : OkP Q (x >>= f) := by
  intro b h
  cases x with
  | error e => cases h
  | ok a => exact hf a b h

theorem okP_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : OkP Q (pure a) := by
  intro b hb; cases hb; exact h

theorem okP_throw {α : Type} {Q : α → Prop} {e : String} : OkP Q (throw e : Except String α) := by
  intro b hb; cases hb

theorem okP_of_outcome {α : Type} {allowed : List String} {Q : α → Prop} {x : Except String α}
    (h : Outcome allowed Q x) : OkP Q x := fun _ hx => h.of_ok hx

theorem resolveParallelMoves_slot (sources destinations : List loc) (it ft : X86.Machregs.mreg)
    (nextSlot : Nat) : OkP (fun r => nextSlot ≤ r.2)
      (resolveParallelMoves sources destinations it ft nextSlot) := by
  have PM : ∀ moves hsafe, OkP (fun r => nextSlot ≤ r.2) (parallelMoves it ft moves nextSlot [] hsafe) :=
    fun moves hsafe => okP_of_outcome (parallelMoves_slot (allowed := [stackMoveMessage]) _ _
      (fun _ _ => emitMove_outcome _ _) (fun _ _ => emitMove_outcome _ _)
      (fun _ _ => emitParallelCopy_outcome _ _ _ _) moves nextSlot [] hsafe)
  unfold resolveParallelMoves
  dsimp only
  repeat (first | exact okP_throw | exact PM _ _ | (refine okP_bind fun _ => ?_) | split)

theorem emitInstruction_slot (c : Coloring) (src : XInstruction) (slot : Nat) :
    OkP (fun r => slot ≤ r.2) (emitInstruction c src slot) := by
  unfold emitInstruction
  cases src <;> dsimp only <;>
    repeat (first | exact okP_throw | exact resolveParallelMoves_slot _ _ _ _ _ |
      exact okP_pure (Nat.le_refl _) | (refine okP_bind fun _ => ?_) | split)

theorem emitsAll_slot {c : Coloring} {instrs : List XInstruction} {slot slot' : Nat}
    {code : List LTL.instruction} (h : EmitsAll c instrs slot code slot') : slot ≤ slot' := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons ins rest slot middle slot' first others he _ ih =>
      exact Nat.le_trans (emitInstruction_slot c ins slot _ he) ih

theorem emitsAll_append {c : Coloring} :
    ∀ {P Q : List XInstruction} {slot slot' : Nat} {code : List LTL.instruction},
      EmitsAll c (P ++ Q) slot code slot' →
      ∃ middle codeP codeQ, EmitsAll c P slot codeP middle ∧ EmitsAll c Q middle codeQ slot' ∧
        code = codeP ++ codeQ
  | [], Q, slot, slot', code, h => ⟨slot, [], code, .nil slot, h, rfl⟩
  | i :: P, Q, slot, slot', code, h => by
      cases h with
      | cons _ _ _ middle _ first others he hrest =>
          obtain ⟨m, cP, cQ, h1, h2, rfl⟩ := emitsAll_append hrest
          exact ⟨m, first ++ cP, cQ, .cons _ _ _ _ _ _ _ he h1, h2, by simp⟩

/-- The instruction loop of one block of `emitLTL`. -/
theorem inner_loop (c : Coloring)
    (body : XInstruction → Nat × Nat × List LTL.instruction →
      Except String (ForInStep (Nat × Nat × List LTL.instruction)))
    (hbody : ∀ src st step, body src st = .ok step → ∃ code slot' rem,
      emitInstruction c src st.1 = .ok (code, slot') ∧ step = .yield (slot', rem, st.2.2 ++ code)) :
    ∀ (instrs : List XInstruction) (st r : Nat × Nat × List LTL.instruction),
      forIn instrs st body = .ok r → ∃ codeAll, r.2.2 = st.2.2 ++ codeAll ∧ EmitsAll c instrs st.1 codeAll r.1
  | [], st, r, h => by
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨[], by simp, .nil _⟩
  | i :: rest, st, r, h => by
      rw [List.forIn_cons] at h
      obtain ⟨step, hs, h⟩ := ex_bind_eq_ok h
      obtain ⟨code, slot', rem, he, rfl⟩ := hbody i st step hs
      obtain ⟨codeAll, h1, h2⟩ := inner_loop c body hbody rest _ r h
      exact ⟨code ++ codeAll, by simp [h1], .cons _ _ _ _ _ _ _ he h2⟩

/-- The block loop of `emitLTL`: the slot counter grows, and the last block's code is emitted from
a counter at least the starting one. -/
theorem outer_loop (c : Coloring)
    (body : XBlock → Lib.Maps.PTree.t (List LTL.instruction) × Nat × Nat →
      Except String (ForInStep (Lib.Maps.PTree.t (List LTL.instruction) × Nat × Nat)))
    (hbody : ∀ block st step, body block st = .ok step → ∃ codeAll slot' rem,
      EmitsAll c block.instructions st.2.1 codeAll slot' ∧
        step = .yield (Lib.Maps.PTree.set block.source codeAll st.1, slot', rem)) :
    ∀ (blocks : List XBlock) (st r : Lib.Maps.PTree.t (List LTL.instruction) × Nat × Nat),
      forIn blocks st body = .ok r → st.2.1 ≤ r.2.1 ∧
        ∀ L B, blocks = L ++ [B] → ∃ slot codeB slot' code0, st.2.1 ≤ slot ∧
          EmitsAll c B.instructions slot codeB slot' ∧ r.1 = Lib.Maps.PTree.set B.source codeB code0
  | [], st, r, h => by
      simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, fun L B hL => by cases L <;> simp at hL⟩
  | b :: rest, st, r, h => by
      rw [List.forIn_cons] at h
      obtain ⟨step, hs, h⟩ := ex_bind_eq_ok h
      obtain ⟨codeAll, slot', rem, hemit, rfl⟩ := hbody b st step hs
      have hmono := emitsAll_slot hemit
      obtain ⟨hle, hlast⟩ := outer_loop c body hbody rest _ r h
      refine ⟨Nat.le_trans hmono hle, fun L B hL => ?_⟩
      cases L with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hL
          obtain ⟨rfl, rfl⟩ := hL
          simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨_, codeAll, _, st.1, Nat.le_refl _, hemit, rfl⟩
      | cons l L =>
          simp only [List.cons_append, List.cons.injEq] at hL
          obtain ⟨slot, codeB, slot', code0, h1, h2, h3⟩ := hlast L B hL.2
          exact ⟨slot, codeB, slot', code0, Nat.le_trans hmono h1, h2, h3⟩

/-- The LTL code of the last block, when it is the entry. -/
theorem emitLTL_last {g : XFunction} {c : Coloring} {tg : LTL.function} {a b : Nat}
    {L : List XBlock} {B : XBlock} (h : emitLTL g c = .ok (tg, a, b))
    (hlast : g.blocks.toList = L ++ [B]) (hentry : g.blocks[g.entry]? = some B) :
    tg.fn_entrypoint = B.source ∧ ∃ slot codeB slot', allocatedStackWords c ≤ slot ∧
      EmitsAll c B.instructions slot codeB slot' ∧
      Lib.Maps.PTree.get B.source tg.fn_code = some codeB := by
  unfold emitLTL at h
  simp only [← Array.forIn_toList] at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  rw [hentry] at h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  have key := outer_loop c _ ?hbody _ _ _ hr
  · obtain ⟨-, hl⟩ := key
    obtain ⟨slot, codeB, slot', code0, h1, h2, h3⟩ := hl L B hlast
    refine ⟨rfl, slot, codeB, slot', h1, h2, ?_⟩
    rw [h3]; exact Lib.Maps.PTree.gss _ _ _
  case hbody =>
    intro block st step hs
    obtain ⟨x, hx, hs⟩ := ex_bind_eq_ok hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    have key2 := inner_loop c _ ?hin _ _ _ hx
    · obtain ⟨codeAll, h1, h2⟩ := key2
      refine ⟨codeAll, x.1, x.2.1, h2, ?_⟩
      rw [← hs]; simp only at h1; rw [h1]; rfl
    case hin =>
      intro src st step hs
      obtain ⟨x, hx, hs⟩ := ex_bind_eq_ok hs
      refine ⟨x.1, x.2, ?_⟩
      split at hs <;> (try split at hs) <;>
        (simp only [pure, Except.pure, Except.ok.injEq] at hs; exact ⟨_, hx, hs.symm⟩)

/-! ## Block sources -/

theorem nodup_of_norepet {A : Type} {l : List A} (h : Lib.Coqlib.list_norepet l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons hd hmem _ ih => exact List.nodup_cons.2 ⟨hmem, ih⟩

theorem nodup_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (he : l[i] = l[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact (hp i j hi hj hlt he).elim
  · exact heq
  · exact (hp j i hj hi hgt he.symm).elim

theorem regKey_inj {a b : reg} (h : regKey a = regKey b) : a = b :=
  Foundation.Numbers.Rocq.Coq.posToNat_injective h

theorem splitLiveRanges_instructions {src : RTL.function} {types : RTLtyping.regenv}
    {R : RangeState} {P : IndexMap} {I : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges src types = .ok (R, P, I)) :
    I = (Lib.Maps.PTree.elements src.fn_code).toArray := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; rfl)
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | cases h

theorem foldl_max_ge (I : Array (RTL.node × RTL.instruction)) (k : Nat) (hk : k < I.size) :
    regKey I[k].1 ≤ I.foldl (fun highest pair => max highest (regKey pair.1)) 0 := by
  rw [← Array.foldl_toList]
  have gen : ∀ (l : List (RTL.node × RTL.instruction)) (m : Nat) (x : RTL.node × RTL.instruction),
      x ∈ l ∨ False → regKey x.1 ≤ l.foldl (fun highest pair => max highest (regKey pair.1)) m := by
    intro l
    induction l with
    | nil => intro m x h; simp at h
    | cons y l ih =>
        intro m x h
        simp only [List.foldl_cons]
        rcases h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · have : ∀ (l : List (RTL.node × RTL.instruction)) m, m ≤ l.foldl
                (fun highest pair => max highest (regKey pair.1)) m := by
              intro l; induction l with
              | nil => intro m; exact Nat.le_refl _
              | cons z l ih => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
            exact Nat.le_trans (Nat.le_max_right _ _) (this l _)
          · exact ih _ x (.inl h)
        · exact h.elim
  exact gen _ 0 _ (.inl (by simp))

/-- `buildXTL`'s blocks have distinct sources. -/
theorem buildXTL_sources_unique {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∀ (i i' : Nat) (b b' : XBlock), f.blocks[i]? = some b → f.blocks[i']? = some b' →
      b.source = b'.source → i = i' := by
  obtain ⟨R, P, I, entry, locations, code, hsplit, -, hsize, -, hsrc, hlast, -⟩ := buildXTL_entry h
  have hI := splitLiveRanges_instructions hsplit
  have hnodup : (I.toList.map Prod.fst).Nodup := by
    rw [hI]; exact nodup_of_norepet (Lib.Maps.PTree.elements_keys_norepet src.fn_code)
  -- the source of block `i`
  have key : ∀ i b, f.blocks[i]? = some b →
      (∃ hi : i < I.size, b.source = I[i].1) ∨ (i = I.size ∧ b.source =
        Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
          (1 + I.foldl (fun highest pair => max highest (regKey pair.1)) 0)) := by
    intro i b hb
    have hi : i < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    by_cases hlt : i < I.size
    · obtain ⟨b0, hb0, hs⟩ := hsrc i hlt
      rw [hb] at hb0; cases hb0
      exact .inl ⟨hlt, hs⟩
    · have : i = I.size := by omega
      subst this
      rw [hb] at hlast; cases hlast
      exact .inr ⟨rfl, rfl⟩
  have hentry_key : ∀ k (hk : k < I.size), regKey I[k].1 <
      regKey (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
        (1 + I.foldl (fun highest pair => max highest (regKey pair.1)) 0)) := by
    intro k hk
    unfold regKey
    show _ < Foundation.Numbers.Rocq.Coq.posToNat (Foundation.Numbers.Rocq.Coq.posOfNat _)
    rw [Foundation.Numbers.Rocq.Coq.posToNat_posOfNat (by omega)]
    have := foldl_max_ge I k hk
    unfold regKey at this
    omega
  intro i i' b b' hb hb' hs
  rcases key i b hb with ⟨hi, h1⟩ | ⟨rfl, h1⟩ <;> rcases key i' b' hb' with ⟨hi', h2⟩ | ⟨rfl, h2⟩
  · rw [h1, h2] at hs
    exact nodup_inj hnodup (by simpa using hi) (by simpa using hi') (by simpa using hs)
  · rw [h1, h2] at hs
    exact absurd (congrArg regKey hs) (Nat.ne_of_lt (hentry_key i hi))
  · rw [h1, h2] at hs
    exact absurd (congrArg regKey hs.symm) (Nat.ne_of_lt (hentry_key i' hi'))
  · rfl

/-! ## The surviving entry moves -/

theorem mem_zip_iff {a b : List Nat} {p : Nat × Nat} :
    p ∈ a.zip b ↔ ∃ i : Nat, a[i]? = some p.1 ∧ b[i]? = some p.2 := by
  rw [List.mem_iff_getElem?]
  exact exists_congr fun _ => List.getElem?_zip_eq_some

/-- Dead-code elimination keeps exactly the entry moves into a live destination or out of a stack
slot. -/
theorem nodup_map_on {α β : Type} {g : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → l.Nodup → (l.map g).Nodup
  | [], _, _ => by simp
  | a :: l, hi, hn => by
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hi x (.tail _ hx) y (.tail _ hy)) hn.2⟩
      obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      exact hn.1 (hi b (.tail _ hb) a (.head _) he ▸ hb)

theorem map_snd_zip_sublist {α β : Type} : ∀ (l : List α) (d : List β),
    ((l.zip d).map Prod.snd).Sublist d
  | [], d => by simp
  | _ :: _, [] => by simp
  | _ :: l, b :: d => by
      simp only [List.zip_cons_cons, List.map_cons]
      exact (map_snd_zip_sublist l d).cons_cons b

theorem dce_entry (f : XFunction) (A : IndexSet) (locations destinations : List Nat)
    (code : List XInstruction)
    (hcode : (locations = [] ∧ code = []) ∨
      (∃ x y, locations = [x] ∧ destinations = [y] ∧ code = if x = y then [] else [.move x y]) ∨
      (2 ≤ locations.length ∧ ∃ it ft, code = [.parmove locations destinations it ft])) :
    ∃ pairs it ft, eliminateBlock f code A = entryCode pairs it ft ∧
      (2 ≤ pairs.length → code = [.parmove locations destinations it ft]) ∧
      (∀ p ∈ pairs, ∃ i : Nat, locations[i]? = some p.1 ∧ destinations[i]? = some p.2) ∧
      (∀ (i : Nat) x y, locations[i]? = some x → destinations[i]? = some y → x ≠ y →
        (A.contains y || fixedStack f x) = true → (x, y) ∈ pairs) ∧
      (destinations.Nodup → (pairs.map Prod.snd).Nodup) := by
  suffices h : ∃ pairs it ft, eliminateBlock f code A = entryCode pairs it ft ∧
      (2 ≤ pairs.length → code = [.parmove locations destinations it ft]) ∧
      (∀ p ∈ pairs, ∃ i : Nat, locations[i]? = some p.1 ∧ destinations[i]? = some p.2) ∧
      (∀ (i : Nat) x y, locations[i]? = some x → destinations[i]? = some y → x ≠ y →
        (A.contains y || fixedStack f x) = true → (x, y) ∈ pairs) ∧
      (pairs.length ≤ 1 ∨ (pairs.map Prod.snd).Sublist destinations) by
    obtain ⟨pairs, it, ft, h1, h2, h3, h4, h5⟩ := h
    refine ⟨pairs, it, ft, h1, h2, h3, h4, fun hd => ?_⟩
    rcases h5 with h5 | h5
    · match pairs, h5 with
      | [], _ => simp
      | [_], _ => simp
    · exact hd.sublist h5
  rcases hcode with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · exact ⟨[], 0, 0, rfl, fun h => by simp at h, fun p hp => (by cases hp),
      fun i x y hx => by simp at hx, .inl (by simp)⟩
  · by_cases hxy : x = y
    · subst hxy
      refine ⟨[], 0, 0, by simp [eliminateBlock, entryCode], fun h => by simp at h,
        fun p hp => (by cases hp), ?_, .inl (by simp)⟩
      intro i a b ha hb hne
      cases i with
      | zero => simp at ha hb; subst ha; subst hb; exact (hne rfl).elim
      | succ i => simp at ha
    · by_cases hk : (A.contains y || fixedStack f x) = true
      · have hk2 : y ∈ A ∨ fixedStack f x = true := by simpa using hk
        refine ⟨[(x, y)], 0, 0, ?_, fun h => by simp at h, fun p hp => ⟨0, ?_⟩, ?_, .inl (by simp)⟩
        · simp [eliminateBlock, eliminateInstruction, entryCode, hxy, hk2]
        · simp at hp; subst hp; simp
        intro i a b ha hb _ _
        cases i with
        | zero => simp at ha hb; subst ha; subst hb; simp
        | succ i => simp at ha
      · refine ⟨[], 0, 0, ?_, fun h => by simp at h, fun p hp => (by cases hp), ?_, .inl (by simp)⟩
        · have hk2 : ¬(y ∈ A ∨ fixedStack f x = true) := by simpa using hk
          simp only [eliminateBlock, eliminateInstruction, entryCode, hxy, ite_false,
            List.foldr_cons, List.foldr_nil]
          simp [hk2]
        · intro i a b ha hb _ hk'
          cases i with
          | zero => simp at ha hb; subst ha; subst hb; exact absurd hk' (by simpa using hk)
          | succ i => simp at ha
  · refine ⟨(locations.zip destinations).filter fun p => A.contains p.2 || fixedStack f p.1, it, ft,
      ?_, fun _ => rfl, fun p hp => mem_zip_iff.1 (List.mem_filter.1 hp).1, ?_,
      .inr ((List.filter_sublist.map _).trans (map_snd_zip_sublist _ _))⟩
    · simp only [eliminateBlock, List.foldr_cons, List.foldr_nil, List.append_nil, eliminateInstruction,
        entryCode]
      rfl
    · intro i x y hx hy _ hk
      exact List.mem_filter.2 ⟨mem_zip_iff.2 ⟨i, hx, hy⟩, hk⟩


/-! ## Parameters and their live ranges -/

theorem addRanges_fold_contains (types : RTLtyping.regenv) :
    ∀ (regs : List reg) (m : IndexMap) (st : RangeState) (k : Nat),
      (m.contains k = true ∨ ∃ r ∈ regs, regKey r = k) →
      (regs.foldl (fun (acc : IndexMap × RangeState) register =>
        if acc.1.contains (regKey register) then acc
        else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
          (newRange (types register) acc.2).2)) (m, st)).1.contains k = true
  | [], m, st, k, h => by
      rcases h with h | ⟨r, hr, _⟩
      · exact h
      · cases hr
  | r :: regs, m, st, k, h => by
      simp only [List.foldl_cons]
      by_cases hc : m.contains (regKey r) = true
      · simp only [hc, ↓reduceIte]
        refine addRanges_fold_contains types regs _ _ k ?_
        rcases h with h | ⟨r', hr', rfl⟩
        · exact .inl h
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact .inl hc
          · exact .inr ⟨r', hr', rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine addRanges_fold_contains types regs _ _ k ?_
        rcases h with h | ⟨r', hr', rfl⟩
        · exact .inl (by simp [Std.TreeMap.contains_insert, h])
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact .inl (by simp [Std.TreeMap.contains_insert])
          · exact .inr ⟨r', hr', rfl⟩

theorem splitRanges_params (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : ∀ r ∈ source.fn_params,
      ∃ i, (splitRanges source types instructions indices entry).2[regKey r]? = some i := by
  intro r hr
  rw [RangeOrigins.splitRanges_eq]
  dsimp only
  unfold addRanges
  generalize splitFixpoint _ _ _ _ = s3
  have hc := addRanges_fold_contains types source.fn_params {} s3 (regKey r) (.inr ⟨r, hr, rfl⟩)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
  exact Option.isSome_iff_exists.mp hc

/-- Every parameter has a live range. -/
theorem splitLiveRanges_params {source : RTL.function} {types : RTLtyping.regenv}
    {st : RangeState} {params : IndexMap} {instrs : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges source types = .ok (st, params, instrs)) :
    ∀ r ∈ source.fn_params, ∃ i, params[regKey r]? = some i := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact splitRanges_params _ _ _ _ _

/-- A range root is an unfixed split variable. -/
theorem root_unfixed {owner : Nat → Option Nat} {st : RangeState} (ho : RangeOrigins.Owned owner st)
    {i k : Nat} (hk : owner i = some k) :
    rangeRoot st.parents i < st.variables.size ∧
      XTLFixed.fixedAt st.variables (rangeRoot st.parents i) = none := by
  have hr := RangeOrigins.owner_rangeRoot ho i
  rw [hk] at hr
  have hlt : rangeRoot st.parents i < st.variables.size := by
    rw [ho.sizes]
    rcases Nat.lt_or_ge (rangeRoot st.parents i) st.parents.size with h | h
    · exact h
    · rw [ho.fresh _ h] at hr; cases hr
  refine ⟨hlt, ?_⟩
  unfold XTLFixed.fixedAt
  rw [Array.getElem?_eq_getElem hlt]
  simp only [Option.bind_some]
  exact ho.unfixed _ _ _ hr (Array.getElem?_eq_getElem hlt)


/-! ## Assembly -/

theorem toList_last {α : Type} (a : Array α) (n : Nat) (B : α) (hs : a.size = n + 1)
    (hb : a[n]? = some B) : a.toList = a.toList.take n ++ [B] := by
  have h2 : a.toList[n]? = some B := by rw [Array.getElem?_toList]; exact hb
  have hd : a.toList.drop n = [B] := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop]
    cases i with
    | zero => simpa using h2
    | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil]
        rw [List.getElem?_eq_none]
        simp; omega
  calc a.toList = a.toList.take n ++ a.toList.drop n := (List.take_append_drop n _).symm
    _ = _ := by rw [hd]

theorem sameCFG_get {a b : Array XBlock} (h : LivenessSound.SameCFG a b) {i : Nat} {y : XBlock}
    (hy : b[i]? = some y) : ∃ x, a[i]? = some x ∧ x.source = y.source ∧ x.successors = y.successors := by
  have := h i
  rw [hy] at this
  cases hx : a[i]? with
  | none => rw [hx] at this; cases this
  | some x =>
      rw [hx] at this
      simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape, Prod.mk.injEq] at this
      exact ⟨x, rfl, this.1, this.2.1⟩

theorem sameCFG_get' {a b : Array XBlock} (h : LivenessSound.SameCFG a b) {i : Nat} {x : XBlock}
    (hx : a[i]? = some x) : ∃ y, b[i]? = some y ∧ x.source = y.source ∧ x.successors = y.successors := by
  have := h i
  rw [hx] at this
  cases hy : b[i]? with
  | none => rw [hy] at this; cases this
  | some y =>
      rw [hy] at this
      simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape, Prod.mk.injEq] at this
      exact ⟨y, rfl, this.1, this.2.1⟩

theorem sameCFG_size {a b : Array XBlock} (h : LivenessSound.SameCFG a b) : a.size = b.size := by
  rcases Nat.lt_trichotomy a.size b.size with hl | he | hl
  · obtain ⟨x, hx, -⟩ := sameCFG_get h (Array.getElem?_eq_getElem hl)
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at hx; cases hx
  · exact he
  · obtain ⟨y, hy, -⟩ := sameCFG_get' h (Array.getElem?_eq_getElem hl)
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at hy; cases hy

theorem fixedAt_lt {v : Array Variable} {i : Nat} {l : loc} (h : XTLFixed.fixedAt v i = some l) :
    i < v.size := by
  unfold XTLFixed.fixedAt at h
  rcases Nat.lt_or_ge i v.size with hi | hi
  · exact hi
  · rw [Array.getElem?_eq_none hi] at h; cases h

theorem entryCode_short (pairs : List (Nat × Nat)) (h : ¬ 2 ≤ pairs.length) (a b c d : Nat) :
    entryCode pairs a b = entryCode pairs c d := by
  match pairs, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => simp at h

open SpillLiveness LivenessSound TraceConflicts in
/-- **E1.** -/
theorem entryBlock_ext (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (t : Trace) (ht : allocateTrace cfg context f = .ok t) :
    ∃ eb : EntryBlock cfg f t, (eb.pairs.map Prod.snd).Nodup ∧
      ∀ s d tmp, eb.moves = [.reload s tmp, .spill tmp d] → t.initial.variables.size ≤ tmp := by
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨-, -, hvars1, hentry1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  obtain ⟨-, -, hcfg⟩ := trace_liveness cfg context f t ht hpred0
  have hfin := trace_final ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, hfind, hbsize, hentry0, hblocksI, hlast0, hRV,
    hloclen, hlocs, hdlen, hshape, htemps, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hparams := splitLiveRanges_params hsplitT
  -- variables of the final round
  have hvarsT : t.initial.variables.size ≤ t.function.variables.size ∧
      ∀ v < t.initial.variables.size, t.function.variables[v]? = t.initial.variables[v]? := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hvars1]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · have := insertSpills_ext hs
      rw [hvars1] at this
      exact ⟨this.1, this.2.1⟩
  have hfixT : ∀ v, v < t.initial.variables.size →
      XTLFixed.fixedAt t.function.variables v = XTLFixed.fixedAt t.initial.variables v := by
    intro v hv; unfold XTLFixed.fixedAt; rw [hvarsT.2 v hv]
  have hpsize : t.ranges.parents.size ≤ t.initial.variables.size := hown.sizes ▸ hRV
  -- destinations and locations
  have hdest : ∀ (i y : Nat), (f.fn_params.map fun r =>
      rangeRoot t.ranges.parents ((t.parameters[regKey r]?).getD 0))[i]? = some y →
      ∃ hi : i < f.fn_params.length, y = paramRoot t f.fn_params[i] ∧
        y < t.initial.variables.size ∧ XTLFixed.fixedAt t.initial.variables y = none := by
    intro i y hy
    rw [List.getElem?_map] at hy
    cases hr : f.fn_params[i]? with
    | none => rw [hr] at hy; cases hy
    | some r =>
        rw [hr] at hy
        simp only [Option.map_some, Option.some.injEq] at hy
        obtain ⟨hi, hri⟩ := List.getElem?_eq_some_iff.1 hr
        refine ⟨hi, by rw [← hy]; unfold paramRoot; rw [hri], ?_⟩
        obtain ⟨idx, hidx⟩ := hparams r (List.mem_of_getElem? hr)
        rw [hidx, Option.getD_some] at hy
        obtain ⟨hlt, hfx⟩ := root_unfixed hown (hgood _ _ hidx)
        rw [← hy]
        refine ⟨Nat.lt_of_lt_of_le hlt hRV, ?_⟩
        unfold XTLFixed.fixedAt at hfx ⊢
        rw [hpre.2 _ hlt]; exact hfx
  have hloc : ∀ (i x : Nat), locations[i]? = some x → ∃ l,
      (Conventions.loc_parameters cfg f.fn_sig)[i]? = some (.One l) ∧
        XTLFixed.fixedAt t.initial.variables x = some l := by
    intro i x hx
    have hi : i < locations.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨l, v, h1, h2, h3⟩ := hlocs i (hloclen ▸ hi)
    rw [hx] at h2; cases h2
    exact ⟨l, h1, h3⟩
  -- dead-code elimination keeps the live parameter moves
  obtain ⟨pairs, it0, ft0, helim, hpar2, hpidx, hkeep, hnodup⟩ :=
    dce_entry t.initial (t.initialLiveness.after[I.size]?.getD {}) locations _ code0 hshape
  have htmp : ∃ it ft, entryCode pairs it0 ft0 = entryCode pairs it ft ∧
      t.ranges.parents.size ≤ it ∧ t.ranges.parents.size ≤ ft ∧
      XTLFixed.fixedAt t.function.variables it = none ∧
      XTLFixed.fixedAt t.function.variables ft = none := by
    by_cases h2 : 2 ≤ pairs.length
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := htemps it0 ft0 (hpar2 h2)
      refine ⟨it0, ft0, rfl, hown.sizes ▸ a1, hown.sizes ▸ a2, ?_, ?_⟩
      · rw [hfixT _ a3]; exact a5
      · rw [hfixT _ a4]; exact a6
    · have hN : XTLFixed.fixedAt t.function.variables t.function.variables.size = none := by
        unfold XTLFixed.fixedAt; rw [Array.getElem?_eq_none (Nat.le_refl _)]; rfl
      exact ⟨_, _, entryCode_short pairs h2 _ _ _ _, Nat.le_trans hpsize hvarsT.1,
        Nat.le_trans hpsize hvarsT.1, hN, hN⟩
  obtain ⟨it, ft, hcodeEq, hit1, hft1, hit2, hft2⟩ := htmp
  rw [hcodeEq] at helim
  have hB0 : ∃ B0, (eliminateDeadCode t.initial t.initialLiveness).1.blocks[I.size]? = some B0 ∧
      B0.instructions = entryCode pairs it ft ++ [.branch f.fn_entrypoint] := by
    rw [eliminateDeadCode_blocks, hlast0]
    refine ⟨_, rfl, ?_⟩
    simp only [eliminatedBlock]
    rw [eliminateBlock_branch, helim]
  obtain ⟨B0, hB0, hB0i⟩ := hB0
  -- the final round's entry block
  have hfinal : ∃ block moves, t.function.entry = I.size ∧ t.function.blocks[I.size]? = some block ∧
      block.instructions = moves ++ [.branch f.fn_entrypoint] ∧
      (moves = entryCode pairs it ft ∨ ∃ s d tmp, pairs = [(s, d)] ∧
        moves = [.reload s tmp, .spill tmp d] ∧ t.initial.variables.size ≤ tmp ∧ tmp ≠ s ∧ tmp ≠ d) := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · refine ⟨B0, _, by rw [hg, hentry1, hentry0], by rw [hg]; exact hB0, hB0i, .inl rfl⟩
    · have hb : (eliminateDeadCode t.initial t.initialLiveness).1.blocks[
          (eliminateDeadCode t.initial t.initialLiveness).1.entry]? = some B0 := by
        rw [hentry1, hentry0]; exact hB0
      obtain ⟨hge, maxAge, st, hrun, hgblk⟩ := insertSpills_entry hb hs
      rw [hB0i] at hrun
      obtain ⟨stP, hrunP, hcodeP⟩ := spill_branch hrun
      have hlt : ∀ p ∈ pairs, p.1 < (eliminateDeadCode t.initial t.initialLiveness).1.variables.size ∧
          p.2 < (eliminateDeadCode t.initial t.initialLiveness).1.variables.size := by
        intro p hp
        rw [hvars1]
        obtain ⟨i, h1, h2⟩ := hpidx p hp
        obtain ⟨l, -, hl⟩ := hloc i _ h1
        obtain ⟨-, -, hy, -⟩ := hdest i _ h2
        exact ⟨fixedAt_lt hl, hy⟩
      rw [hentry1, hentry0] at hgblk
      refine ⟨_, stP.code.toList, by rw [hge, hentry1, hentry0], hgblk, hcodeP, ?_⟩
      rcases spill_entry_shape sp maxAge _ pairs it ft stP hlt _ hrunP with
        h | ⟨s, d, tmp, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · rw [hvars1] at h3
        exact .inr ⟨s, d, tmp, h1, h2, by omega, h4, h5⟩
  obtain ⟨block, moves, hTentry, hblock, hbinstr, hmoves0⟩ := hfinal
  have hmoves : moves = entryCode pairs it ft ∨ ∃ s d tmp, pairs = [(s, d)] ∧
      moves = [.reload s tmp, .spill tmp d] ∧ t.ranges.parents.size ≤ tmp ∧ tmp ≠ s ∧ tmp ≠ d := by
    rcases hmoves0 with h | ⟨s, d, tmp, h1, h2, h3, h4, h5⟩
    · exact .inl h
    · exact .inr ⟨s, d, tmp, h1, h2, Nat.le_trans hpsize h3, h4, h5⟩
  -- the successor
  obtain ⟨hentryL, hentryP, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
  have hentryI : entry < I.size := by simpa using hentryL
  obtain ⟨b0e, hb0e, hb0es⟩ := hblocksI entry hentryI
  obtain ⟨sb, hsb, hsbs, -⟩ := sameCFG_get hcfg hb0e
  have hsrc : I[entry].1 = f.fn_entrypoint := by
    simp only [Array.getElem_toList, beq_iff_eq] at hentryP
    exact regKey_inj hentryP
  have hsucc : block.successors = [entry] := by
    obtain ⟨y, hy, -, hys⟩ := sameCFG_get' hcfg hblock
    rw [hlast0] at hy; cases hy; exact hys
  -- emission
  have hsize : t.function.blocks.size = I.size + 1 := (sameCFG_size hcfg).trans hbsize
  obtain ⟨a, b, hemit⟩ := hfin.2.2.2
  obtain ⟨hep, slot, codeB, slot', hslot, hemits, hget⟩ :=
    emitLTL_last hemit (toList_last _ _ _ hsize hblock) (hTentry ▸ hblock)
  rw [hbinstr] at hemits
  obtain ⟨middle, codeP, codeQ, hP, hQ, rfl⟩ := emitsAll_append hemits
  have hQ' : codeQ = [.Lbranch f.fn_entrypoint] := by
    cases hQ with
    | cons _ _ _ m _ first others he hrest =>
      cases hrest
      simp only [emitInstruction, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
  refine ⟨{
    block := block
    pairs := pairs
    integerTemp := it
    floatTemp := ft
    moves := moves
    successor := entry
    successorBlock := sb
    code := codeP
    slot := slot
    slot' := middle
    block_get := hTentry ▸ hblock
    moves_shape := hmoves
    temps_fresh := ⟨hit1, hft1, hit2, hft2⟩
    block_code := hbinstr
    block_successors := hsucc
    successor_get := hsb
    successor_source := by rw [hsbs, hb0es, hsrc]
    successor_ne := by rw [hTentry]; omega
    pairs_params := ?_
    pairs_live := ?_
    target_code := ?_
    slot_above := hslot
    emitted := hP
    sources_unique := ?_ }, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, h1, h2⟩ := hpidx p hp
    obtain ⟨hi, hy, -, -⟩ := hdest i _ h2
    obtain ⟨l, hl1, hl2⟩ := hloc i _ h1
    exact ⟨i, hi, l, hl1, by rw [hfixT _ (fixedAt_lt hl2)]; exact hl2, hy⟩
  · intro i hi hlive
    have hy : (f.fn_params.map fun r =>
        rangeRoot t.ranges.parents ((t.parameters[regKey r]?).getD 0))[i]? =
        some (paramRoot t f.fn_params[i]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    obtain ⟨-, -, hylt, hyfx⟩ := hdest i _ hy
    have hA := (trace_live_original ht _ _ hylt).2 hlive
    rw [hTentry] at hA
    have hil : i < locations.length := by rw [hdlen]; simpa using hi
    obtain ⟨l, -, hxl⟩ := hloc i _ (List.getElem?_eq_getElem hil)
    have hne : locations[i] ≠ paramRoot t f.fn_params[i] := fun he => by
      rw [he, hyfx] at hxl; cases hxl
    have hc : (t.initialLiveness.after[I.size]?.getD {}).contains (paramRoot t f.fn_params[i]) = true :=
      Std.TreeSet.contains_iff_mem.2 hA
    exact ⟨_, hkeep i _ _ (List.getElem?_eq_getElem hil) hy hne (by rw [hc]; rfl)⟩
  · rw [hep, hget, hQ']; rfl
  · intro i i' b b' hb hb' hs
    obtain ⟨y, hy, hys, -⟩ := sameCFG_get' hcfg hb
    obtain ⟨y', hy', hys', -⟩ := sameCFG_get' hcfg hb'
    exact buildXTL_sources_unique hinit i i' y y' hy hy' (by rw [← hys, ← hys', hs])
  · refine hnodup (nodup_map_on ?_ (nodup_of_norepet hwt.wt_norepet))
    intro r1 h1 r2 h2 he
    obtain ⟨i1, hi1⟩ := hparams r1 h1
    obtain ⟨i2, hi2⟩ := hparams r2 h2
    rw [hi1, hi2, Option.getD_some, Option.getD_some] at he
    have o1 := RangeOrigins.owner_rangeRoot hown i1
    have o2 := RangeOrigins.owner_rangeRoot hown i2
    rw [hgood _ _ hi1] at o1
    rw [hgood _ _ hi2, ← he, o1] at o2
    exact regKey_inj (Option.some.inj o2)
  · intro s d tmp hm
    change moves = _ at hm
    rcases hmoves0 with h | ⟨s', d', tmp', -, h2, h3, -⟩
    · rw [h] at hm
      unfold entryCode at hm
      split at hm <;> simp at hm
    · rw [h2] at hm
      simp only [List.cons.injEq, XInstruction.reload.injEq] at hm
      rw [← hm.1.2]; exact h3

/-- **E1.** -/
theorem entryBlockFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) : EntryBlockFacts cfg context f := fun t ht =>
  ⟨(entryBlock_ext cfg context f t ht).choose⟩

end CompCert4Lean.Allocator.Complete.EntryBlockProof
