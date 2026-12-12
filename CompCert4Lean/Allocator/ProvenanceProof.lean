import CompCert4Lean.Allocator.Allocator
import CompCert4Lean.Allocator.ColorabilityProof

/-!
# Spill requests and register temporaries (plan §2.3)

* `neededSpills_stack`: `neededSpills` only requests variables that are in stack slots.
* `neededSpills_error`: it fails with "machine register required for an allocated operand" only
  if some register temporary (reload destination, spill source, parallel-move temporary) was not
  given a machine register.
* `allocationRounds_spill_step`: once every fresh spill temporary is in a register, a round that
  requests spills proceeds to the next round, so "spill temporary could not be allocated" is
  unreachable.
* `findColoring_registerTemp` (provenance, plan §2.1 step (a)): after a successful
  `findColoring`, every in-range register temporary that is not stack-fixed is in a machine
  register. `buildInterference_unsp` shows the graph marks register temporaries unspillable.
  `colorWorklists_inv` shows that coalescing keeps the parent links a forest (`Forest`), so
  `rangeRoot` always returns a root. It also shows that coalescing passes unspillable marks and
  non-stack-ness from a node to its parent. `assignColors_unspillable_register` then applies.
-/

namespace CompCert4Lean.Allocator.Provenance

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Colorability
open Common.AST Backend.Locations X86.Machregs

/-- Every requested variable is currently in a stack slot. -/
def StackSet (coloring : Coloring) (result : IndexSet) : Prop :=
  ∀ v ∈ result, ∃ sl pos ty, coloring.locations[v]? = some (.S sl pos ty)

theorem stackSet_insert {coloring : Coloring} {result : IndexSet} {v : Nat}
    (h : StackSet coloring result)
    (hv : ∃ sl pos ty, coloring.locations[v]? = some (.S sl pos ty)) :
    StackSet coloring (result.insert v) := by
  intro w hw
  rcases Std.TreeSet.mem_insert.mp hw with hwv | hw
  · have : v = w := by simpa using hwv
    subst this; exact hv
  · exact h w hw

theorem allocatedLocation_ok {coloring : Coloring} {v : Nat} {l : loc}
    (h : allocatedLocation coloring v = .ok l) : coloring.locations[v]? = some l := by
  unfold allocatedLocation at h
  split at h
  · next l' hl => cases h; exact hl
  · cases h

theorem neededSpills_stack (function : XFunction) (coloring : Coloring) (needed : IndexSet)
    (h : neededSpills function coloring = .ok needed) : StackSet coloring needed := by
  unfold neededSpills at h
  obtain ⟨s, h1, h2⟩ := except_bind_ok h
  simp only [pure, Except.pure] at h2
  cases h2
  rw [← Array.forIn_toList] at h1
  refine forIn_except_ok_inv (StackSet coloring) _ ?_ ?_ _ _ _
    (by intro v hv; simp at hv) h1
  · intro block result result' hres hstep
    obtain ⟨r1, h3, h4⟩ := except_bind_ok hstep
    simp only [pure, Except.pure] at h4
    cases h4
    refine forIn_except_ok_inv (StackSet coloring) _ ?_ ?_ _ _ _ hres h3
    · intro instruction result result' hres hstep
      obtain ⟨r2, h5, h6⟩ := except_bind_ok hstep
      have hr2 : StackSet coloring r2 := by
        refine forIn_except_ok_inv (StackSet coloring) _ ?_ ?_ _ _ _ hres h5
        · intro index result result' hres hstep
          obtain ⟨l, h7, h8⟩ := except_bind_ok hstep
          have hloc := allocatedLocation_ok h7
          revert h8
          split
          · intro h8
            simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
            subst h8
            exact stackSet_insert hres ⟨_, _, _, hloc⟩
          · intro h8
            simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
            subst h8
            exact hres
        · intro index result result' hstep
          obtain ⟨l, _, h8⟩ := except_bind_ok hstep
          revert h8
          split <;> simp [pure, Except.pure]
      revert h6
      cases instruction
      case move source destination =>
        intro h6
        obtain ⟨l1, h7, h8⟩ := except_bind_ok h6
        obtain ⟨l2, h9, h10⟩ := except_bind_ok h8
        have hl1 := allocatedLocation_ok h7
        have hl2 := allocatedLocation_ok h9
        revert h10
        split
        · next sl pos ty sl' pos' ty' =>
          split
          · intro h10
            simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
            subst h10
            exact stackSet_insert (stackSet_insert hr2 ⟨_, _, _, hl1⟩) ⟨_, _, _, hl2⟩
          · intro h10
            simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
            subst h10; exact hr2
        · intro h10
          simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h10
          subst h10; exact hr2
      all_goals
        intro h6
        first
        | (obtain ⟨_, _, h8⟩ := except_bind_ok h6
           first
           | (obtain ⟨_, _, h9⟩ := except_bind_ok h8
              simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h9
              subst h9; exact hr2)
           | (simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h8
              subst h8; exact hr2))
        | (simp only [pure, Except.pure, Except.ok.injEq, ForInStep.yield.injEq] at h6
           subst h6; exact hr2)
    · intro instruction result result' hstep
      obtain ⟨r2, _, h6⟩ := except_bind_ok hstep
      revert h6
      cases instruction
      all_goals
        intro h6
        first
        | (obtain ⟨_, _, h8⟩ := except_bind_ok h6
           first
           | (obtain ⟨_, _, h9⟩ := except_bind_ok h8
              first
              | (revert h9; split <;> (try split) <;> simp [pure, Except.pure])
              | simp [pure, Except.pure] at h9)
           | simp [pure, Except.pure] at h8)
        | simp [pure, Except.pure] at h6
  · intro block result result' hstep
    obtain ⟨r1, _, h4⟩ := except_bind_ok hstep
    simp [pure, Except.pure] at h4

/-- The variables an instruction requires in a machine register regardless of spilling: the
reload destination, the spill source and the parallel-move temporaries. -/
def registerTemps : XInstruction → List Nat
  | .reload _ destination => [destination]
  | .spill source _ => [source]
  | .parmove _ _ integerTemp floatTemp => [integerTemp, floatTemp]
  | _ => []

/-- `x` is a register temporary of some instruction of `function`. -/
def IsRegisterTemp (function : XFunction) (x : Nat) : Prop :=
  ∃ block ∈ function.blocks.toList, ∃ instruction ∈ block.instructions,
    x ∈ registerTemps instruction

def machineRegisterError : String := "machine register required for an allocated operand"

theorem forIn_except_mem {α σ ε : Type} (allowed : ε → Prop) (l : List α)
    (g : α → σ → Except ε (ForInStep σ))
    (hstep : ∀ x ∈ l, ∀ s e, g x s = .error e → allowed e) :
    ∀ (s : σ) e, forIn l s g = .error e → allowed e := by
  induction l with
  | nil => intro s e h; simp [List.forIn_nil] at h; cases h
  | cons x rest ih =>
      intro s e h
      rw [List.forIn_cons] at h
      cases hg : g x s with
      | error e' =>
          rw [hg] at h
          have : e' = e := by cases h; rfl
          subst this
          exact hstep x (by simp) s _ hg
      | ok step =>
          rw [hg] at h
          cases step with
          | done s' => cases h
          | yield s' => exact ih (fun y hy => hstep y (by simp [hy])) s' e h

theorem allocatedLocation_error {coloring : Coloring} {v : Nat} {e : String}
    (h : allocatedLocation coloring v = .error e) : e ≠ machineRegisterError := by
  unfold allocatedLocation at h
  split at h
  · cases h
  · cases h; decide

theorem allocatedRegister_error {coloring : Coloring} {v : Nat} {e : String} {r : mreg}
    (hv : coloring.locations[v]? = some (.R r))
    (h : allocatedRegister coloring v = .error e) : False := by
  unfold allocatedRegister allocatedLocation at h
  rw [hv] at h
  simp [bind, Except.bind, pure, Except.pure] at h

/-- `neededSpills` only reports a missing machine register at a register temporary that did not
receive one. -/
theorem neededSpills_error (function : XFunction) (coloring : Coloring) (e : String)
    (htemps : ∀ x, IsRegisterTemp function x → ∃ r, coloring.locations[x]? = some (.R r))
    (h : neededSpills function coloring = .error e) : e ≠ machineRegisterError := by
  unfold neededSpills at h
  rcases except_bind_error h with h1 | ⟨_, _, h2⟩
  · rw [← Array.forIn_toList] at h1
    refine forIn_except_mem (· ≠ machineRegisterError) _ _ ?_ _ _ h1
    intro block hblock result e hstep
    rcases except_bind_error hstep with h3 | ⟨_, _, h4⟩
    · refine forIn_except_mem (· ≠ machineRegisterError) _ _ ?_ _ _ h3
      intro instruction hins result e hstep
      have htemp : ∀ x ∈ registerTemps instruction, ∃ r, coloring.locations[x]? = some (.R r) :=
        fun x hx => htemps x ⟨block, hblock, instruction, hins, hx⟩
      rcases except_bind_error hstep with h5 | ⟨_, _, h6⟩
      · refine forIn_except_mem (· ≠ machineRegisterError) _ _ ?_ _ _ h5
        intro index _ result e hstep
        rcases except_bind_error hstep with h7 | ⟨_, _, h8⟩
        · exact allocatedLocation_error h7
        · revert h8; split <;> simp [pure, Except.pure]
      · revert h6
        cases instruction
        case move =>
          intro h6
          rcases except_bind_error h6 with h7 | ⟨_, _, h8⟩
          · exact allocatedLocation_error h7
          rcases except_bind_error h8 with h9 | ⟨_, _, h10⟩
          · exact allocatedLocation_error h9
          revert h10; split
          · split <;> simp [pure, Except.pure]
          · simp [pure, Except.pure]
        case reload =>
          intro h6
          obtain ⟨r, hr⟩ := htemp _ (List.mem_singleton_self _)
          rcases except_bind_error h6 with h7 | ⟨_, _, h8⟩
          · exact (allocatedRegister_error hr h7).elim
          · simp [pure, Except.pure] at h8
        case spill =>
          intro h6
          obtain ⟨r, hr⟩ := htemp _ (List.mem_singleton_self _)
          rcases except_bind_error h6 with h7 | ⟨_, _, h8⟩
          · exact (allocatedRegister_error hr h7).elim
          · simp [pure, Except.pure] at h8
        case parmove =>
          intro h6
          obtain ⟨r, hr⟩ := htemp _ (List.mem_cons_self ..)
          obtain ⟨r', hr'⟩ := htemp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          rcases except_bind_error h6 with h7 | ⟨_, _, h8⟩
          · exact (allocatedRegister_error hr h7).elim
          rcases except_bind_error h8 with h9 | ⟨_, _, h10⟩
          · exact (allocatedRegister_error hr' h9).elim
          · simp [pure, Except.pure] at h10
        all_goals intro h6; simp [pure, Except.pure] at h6
    · simp [pure, Except.pure] at h4
  · simp [pure, Except.pure] at h2

/-- Every variable from index `original` on that has a location is in a machine register. -/
def FreshInRegisters (original : Nat) (coloring : Coloring) : Prop :=
  ∀ v l, original ≤ v → coloring.locations[v]? = some l → ∃ r, l = .R r

/-- When fresh variables are in registers, `neededSpills` requests none of them. -/
theorem neededSpills_no_fresh (function : XFunction) (coloring : Coloring) (needed : IndexSet)
    (original : Nat) (h : neededSpills function coloring = .ok needed)
    (hfresh : FreshInRegisters original coloring) :
    needed.toList.any (fun index => index >= original) = false := by
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨v, hv, hge⟩ := List.any_eq_true.mp hany
  obtain ⟨sl, pos, ty, hloc⟩ := neededSpills_stack function coloring needed h v
    (Std.TreeSet.mem_toList.mp hv)
  obtain ⟨r, hr⟩ := hfresh v _ (by simpa using hge) hloc
  cases hr

/-- A round that requests spills always proceeds to the next round: the "spill temporary could not
be allocated" check never fires once fresh variables are in registers. -/
theorem allocationRounds_spill_step (configuration : Config.CompilerConfig)
    (context : AllocationContext) (original : XFunction) (dead fuel round : Nat)
    (spilled : IndexSet) (function : XFunction) (reused : Nat) (liveness : Liveness)
    (coloring : Coloring) (needed : IndexSet)
    (h1 : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
      (.ok (function, reused) : Except String (XFunction × Nat)))
    (h2 : analyzeLiveness function = .ok liveness)
    (h3 : findColoring configuration context function liveness = .ok coloring)
    (h4 : neededSpills function coloring = .ok needed) (hne : needed.isEmpty = false)
    (hfresh : FreshInRegisters original.variables.size coloring) :
    allocationRounds configuration context original dead (fuel + 1) round spilled =
      allocationRounds configuration context original dead fuel (round + 1)
        (setUnion spilled needed) := by
  have hany := neededSpills_no_fresh function coloring needed _ h4 hfresh
  conv => lhs; unfold allocationRounds
  by_cases hr : (round == 0) = true
  · simp only [hr, ite_true] at h1 ⊢
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp [bind, Except.bind, pure, Except.pure, h2, h3, h4, hne, hany]
  · simp only [hr, ite_false, Bool.false_eq_true] at h1 ⊢
    simp [bind, Except.bind, h1, h2, h3, h4, hne, hany]

/-! ## Register temporaries are unspillable in the interference graph -/

theorem graphTouch_costs (i : Nat) (g : Interference) : (graphTouch i g).costs = g.costs := rfl
theorem graphEdge_costs (a b : Nat) (g : Interference) : (graphEdge a b g).costs = g.costs := by
  unfold graphEdge; split <;> rfl
theorem graphPreference_costs (a b : Nat) (g : Interference) : (graphPreference a b g).costs = g.costs := by
  unfold graphPreference; split <;> rfl
theorem graphEdgeFromTouched_costs (a b : Nat) (g : Interference) :
    (graphEdgeFromTouched a b g).costs = g.costs := by
  unfold graphEdgeFromTouched; split <;> rfl
theorem graphLive_costs (i : Nat) (live : IndexSet) (g : Interference) :
    (graphLive i live g).costs = g.costs := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  generalize live.toList = l
  show (List.foldl _ (graphTouch i g) l).costs = (graphTouch i g).costs
  generalize graphTouch i g = g
  induction l generalizing g with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih, graphEdgeFromTouched_costs]
theorem graphDestroyed_costs (rs : List mreg) (live : IndexSet) (g : Interference) :
    (graphDestroyed rs live g).costs = g.costs := by
  unfold graphDestroyed
  induction rs generalizing g with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih, graphLive_costs]
theorem graphPairwise_costs (l : List Nat) (g : Interference) :
    (graphPairwise l g).costs = g.costs := by
  unfold graphPairwise
  generalize setOfList l = live
  induction l generalizing g with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih, graphLive_costs]

theorem foldl_costs {α : Type} (F : Interference → α → Interference) (l : List α) (g : Interference)
    (h : ∀ b a, (F b a).costs = b.costs) : (l.foldl F g).costs = g.costs := by
  induction l generalizing g with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih, h]

theorem instructionInterference_costs (cfg : Config.CompilerConfig) (f : XFunction)
    (ins : XInstruction) (live : IndexSet) (g : Interference) :
    (instructionInterference cfg f ins live g).costs = (instructionCosts f ins g).costs := by
  unfold instructionInterference
  generalize instructionCosts f ins g = g0
  cases ins <;> simp only [Id.run_bind, Id.run_pure]
  all_goals (try split) <;> (try split) <;> (try split) <;>
    simp [graphLive_costs, graphPreference_costs, graphDestroyed_costs, graphPairwise_costs,
      foldl_costs]
/-- `x` is marked unspillable in `graph`. -/
def Unsp (graph : Interference) (x : Nat) : Prop := (graph.costs[x]?.getD {}).unspillable = true

/-- `graph'` keeps the cost table size of `graph` and every unspillable mark. -/
def Mono (graph graph' : Interference) : Prop :=
  graph'.costs.size = graph.costs.size ∧ ∀ x, Unsp graph x → Unsp graph' x

theorem Mono.refl (graph : Interference) : Mono graph graph := ⟨rfl, fun _ h => h⟩

theorem Mono.trans {a b c : Interference} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨h2.1.trans h1.1, fun x h => h2.2 x (h1.2 x h)⟩

theorem Mono.of_costs {a b : Interference} (h : b.costs = a.costs) : Mono a b :=
  ⟨by rw [h], fun x hx => by unfold Unsp at *; rw [h]; exact hx⟩

theorem charge_mono (l : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool)
    (graph : Interference) : Mono graph (charge l amount accesses unspillable stackOnly graph) ∧
      (unspillable = true → ∀ x ∈ l, x < graph.costs.size →
        Unsp (charge l amount accesses unspillable stackOnly graph) x) := by
  unfold charge
  induction l generalizing graph with
  | nil => exact ⟨Mono.refl _, by simp⟩
  | cons i rest ih =>
      simp only [List.foldl_cons]
      generalize hg' : ({ graph with
          present := graph.present.insert i
          costs := graph.costs.set! i {
            amount := (graph.costs[i]?.getD {}).amount + amount
            accesses := (graph.costs[i]?.getD {}).accesses + accesses
            unspillable := (graph.costs[i]?.getD {}).unspillable || unspillable
            stackOnly := (graph.costs[i]?.getD {}).stackOnly || stackOnly } } : Interference) = g'
      have hstep : Mono graph g' ∧ (unspillable = true → i < graph.costs.size → Unsp g' i) := by
        subst hg'
        refine ⟨⟨by simp, fun x hx => ?_⟩, fun hu hi => ?_⟩
        · unfold Unsp at *
          simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
          split
          · next hix =>
            subst hix
            split
            · simp [hx]
            · next hlt => rw [Array.getElem?_eq_none (by omega)] at hx; exact hx
          · exact hx
        · unfold Unsp
          simp [Array.set!_eq_setIfInBounds, hi, hu]
      obtain ⟨ih1, ih2⟩ := ih g'
      refine ⟨hstep.1.trans ih1, fun hu x hx hlt => ?_⟩
      rcases List.mem_cons.mp hx with hxi | hx
      · subst hxi; exact ih1.2 _ (hstep.2 hu hlt)
      · exact ih2 hu x hx (by rw [hstep.1.1]; exact hlt)

theorem instructionCosts_mono (f : XFunction) (ins : XInstruction) (graph : Interference) :
    Mono graph (instructionCosts f ins graph) ∧
      ∀ x ∈ registerTemps ins, x < graph.costs.size → Unsp (instructionCosts f ins graph) x := by
  cases ins <;> dsimp only [instructionCosts]
  case reload source destination =>
    have h1 := charge_mono [source] 1 1 false false graph
    have h2 := charge_mono [destination] 0 1 true false (charge [source] 1 1 false false graph)
    refine ⟨h1.1.trans h2.1, fun x hx hlt => h2.2 rfl x hx (by rw [h1.1.1]; exact hlt)⟩
  case spill source destination =>
    have h1 := charge_mono [destination] 1 1 false false graph
    have h2 := charge_mono [source] 0 1 true false (charge [destination] 1 1 false false graph)
    refine ⟨h1.1.trans h2.1, fun x hx hlt => h2.2 rfl x hx (by rw [h1.1.1]; exact hlt)⟩
  case parmove sources destinations integerTemp floatTemp =>
    have h1 := charge_mono (sources ++ destinations) 1 1 false false graph
    have h2 := charge_mono [integerTemp, floatTemp] 0 0 true false
      (charge (sources ++ destinations) 1 1 false false graph)
    refine ⟨h1.1.trans h2.1, fun x hx hlt => h2.2 rfl x hx (by rw [h1.1.1]; exact hlt)⟩
  all_goals
    refine ⟨?_, fun x hx => by simp [registerTemps] at hx⟩
    repeat' split
    all_goals first
      | exact Mono.refl _
      | exact (charge_mono _ _ _ _ _ _).1
      | exact (charge_mono _ _ _ _ _ _).1.trans (charge_mono _ _ _ _ _ _).1

theorem instructionInterference_mono (cfg : Config.CompilerConfig) (f : XFunction)
    (ins : XInstruction) (live : IndexSet) (graph : Interference) :
    Mono graph (instructionInterference cfg f ins live graph) ∧
      ∀ x ∈ registerTemps ins, x < graph.costs.size →
        Unsp (instructionInterference cfg f ins live graph) x := by
  have hc := instructionInterference_costs cfg f ins live graph
  have hm := instructionCosts_mono f ins graph
  refine ⟨hm.1.trans (Mono.of_costs hc), fun x hx hlt => ?_⟩
  unfold Unsp; rw [hc]; exact hm.2 x hx hlt

theorem blockFold_mono (cfg : Config.CompilerConfig) (f : XFunction) (l : List XInstruction)
    (init : IndexSet × Interference) :
    let result := l.foldr (fun instruction (live, graph) =>
      (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) init
    Mono init.2 result.2 ∧ ∀ ins ∈ l, ∀ x ∈ registerTemps ins, x < init.2.costs.size →
      Unsp result.2 x := by
  induction l with
  | nil => exact ⟨Mono.refl _, by simp⟩
  | cons ins rest ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [List.foldr_cons]
      have hstep := instructionInterference_mono cfg f ins
        (rest.foldr (fun instruction (live, graph) =>
          (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
          init).1
        (rest.foldr (fun instruction (live, graph) =>
          (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
          init).2
      refine ⟨ih1.trans hstep.1, fun i hi x hx hlt => ?_⟩
      rcases List.mem_cons.mp hi with hi | hi
      · subst hi; exact hstep.2 x hx (by rw [ih1.1]; exact hlt)
      · exact hstep.1.2 x (ih2 i hi x hx hlt)

theorem buildLoop_mono (cfg : Config.CompilerConfig) (f : XFunction) (liveness : Liveness)
  (g0 : Interference) : ∀ (l : List Nat) (g : Interference), Mono g0 g →
    let r := Id.run (forIn l g fun index __s =>
    match f.blocks[index]? with
    | some block =>
      pure (ForInStep.yield (List.foldr
        (fun instruction x =>
          (liveBefore f instruction x.fst, instructionInterference cfg f instruction x.fst x.snd))
        (liveness.after[index]?.getD ∅, __s) block.instructions).snd)
    | _ => pure (ForInStep.yield __s))
    Mono g r ∧ ∀ j ∈ l, ∀ block, f.blocks[j]? = some block → ∀ ins ∈ block.instructions,
    ∀ x ∈ registerTemps ins, x < g0.costs.size → Unsp r x := by
  intro l
  induction l with
  | nil => intro g _; exact ⟨Mono.refl _, by simp⟩
  | cons j rest ih =>
    intro g hg
    rw [List.forIn_cons]
    cases hb : f.blocks[j]? with
    | none =>
        simp only []
        obtain ⟨h1, h2⟩ := ih g hg
        refine ⟨h1, fun k hk block hblock => ?_⟩
        rcases List.mem_cons.mp hk with hk | hk
        · subst hk; rw [hb] at hblock; cases hblock
        · exact h2 k hk block hblock
    | some block' =>
        simp only []
        have hf := blockFold_mono cfg f block'.instructions (liveness.after[j]?.getD ∅, g)
        obtain ⟨h1, h2⟩ := ih _ (hg.trans hf.1)
        refine ⟨hf.1.trans h1, fun k hk block hblock ins hins x hx hlt => ?_⟩
        rcases List.mem_cons.mp hk with hk | hk
        · subst hk
          rw [hb] at hblock; cases hblock
          exact h1.2 x (hf.2 ins hins x hx (by rw [hg.1]; exact hlt))
        · exact h2 k hk block hblock ins hins x hx hlt

theorem buildInterference_unsp (cfg : Config.CompilerConfig) (f : XFunction) (liveness : Liveness)
    (x : Nat) (hx : IsRegisterTemp f x) (hlt : x < f.variables.size) :
    Unsp (buildInterference cfg f liveness) x := by
  obtain ⟨block, hblock, ins, hins, hxt⟩ := hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hblock
  rw [Array.getElem?_toList] at hi
  have hilt : i < f.blocks.size := (Array.getElem?_eq_some_iff.mp hi).1
  unfold buildInterference
  simp only [Id.run_bind]
  unfold Unsp
  show ((graphDestroyed _ _ _).costs[x]?.getD {}).unspillable = true
  rw [graphDestroyed_costs]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (buildLoop_mono cfg f liveness _ _ _ (Mono.refl _)).2 i (by simp [List.mem_range']; omega)
    block hi ins hins x hxt (by simpa using hlt)

/-! ## Coalescing forests -/

/-- One step towards the range representative. -/
def step (parents : Array Nat) (x : Nat) : Nat := parents[x]?.getD x

/-- `x` is not its own representative. -/
def Nonroot (parents : Array Nat) (x : Nat) : Prop := step parents x ≠ x

instance (parents : Array Nat) (x : Nat) : Decidable (Nonroot parents x) :=
  inferInstanceAs (Decidable (_ ≠ _))

theorem search_closed (P : Nat → Prop) (parents : Array Nat)
    (hP : ∀ x, P x → P (step parents x)) : ∀ fuel x, P x → P (rangeRoot.search parents fuel x)
  | 0, x, h => by simpa [rangeRoot.search] using h
  | fuel + 1, x, h => by
      simp only [rangeRoot.search]
      split
      · exact h
      · exact search_closed P parents hP fuel _ (hP x h)

theorem rangeRoot_closed (P : Nat → Prop) (parents : Array Nat)
    (hP : ∀ x, P x → P (step parents x)) (x : Nat) (h : P x) : P (rangeRoot parents x) :=
  search_closed P parents hP _ x h

/-- Coalescing keeps the parent links a forest: every link either stays inside `[0, n)` or is a
self-loop, and an injective-on-chains rank `t` bounded by the merge count increases along links
between non-roots. -/
structure Forest (n : Nat) (parents : Array Nat) (count : Nat) : Prop where
  size : parents.size = n
  bound : ∀ x, step parents x < n ∨ step parents x = x
  rank : ∃ t : Nat → Nat, ∀ x, Nonroot parents x →
    t x < count ∧ (Nonroot parents (step parents x) → t x < t (step parents x))

theorem nonroot_lt {parents : Array Nat} {x : Nat} (h : Nonroot parents x) : x < parents.size := by
  unfold Nonroot step at h
  cases hx : parents[x]? with
  | none => rw [hx] at h; exact absurd rfl h
  | some y => exact (Array.getElem?_eq_some_iff.mp hx).1

theorem countP_lt_countP {α : Type} {l : List α} {p q : α → Bool} (hpq : ∀ a ∈ l, p a → q a)
    {a : α} (ha : a ∈ l) (hq : q a = true) (hp : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons x rest ih =>
      simp only [List.countP_cons]
      have hmono : rest.countP p ≤ rest.countP q :=
        List.countP_mono_left (fun y hy hpy => hpq y (by simp [hy]) hpy)
      rcases List.mem_cons.mp ha with hx | hx
      · subst hx; simp [hq, hp]; omega
      · have := ih (fun y hy hpy => hpq y (by simp [hy]) hpy) hx
        by_cases hpx : p x = true
        · simp [hpx, hpq x (by simp) hpx]; omega
        · simp [hpx]; split <;> omega

theorem Forest.root {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    (x : Nat) : ¬ Nonroot parents (rangeRoot parents x) := by
  obtain ⟨t, ht⟩ := hF.rank
  let D : Nat → Nat := fun x =>
    (List.range n).countP (fun y => decide (Nonroot parents y) && decide (t x ≤ t y))
  have hD : ∀ x, Nonroot parents x → 0 < D x := by
    intro x hx
    have hlt := nonroot_lt hx
    rw [hF.size] at hlt
    apply List.countP_pos_iff.mpr
    exact ⟨x, List.mem_range.mpr hlt, by simp [hx]⟩
  have hdec : ∀ x, Nonroot parents x → Nonroot parents (step parents x) →
      D (step parents x) < D x := by
    intro x hx hy
    have hxy := (ht x hx).2 hy
    have hlt := nonroot_lt hx
    rw [hF.size] at hlt
    apply countP_lt_countP (a := x)
    · intro z _ hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
      exact ⟨hz.1, by omega⟩
    · exact List.mem_range.mpr hlt
    · simp [hx]
    · simp; omega
  have hle : ∀ x, D x ≤ n := fun x => Nat.le_trans List.countP_le_length (by simp)
  have key : ∀ fuel x, (Nonroot parents x → D x ≤ fuel) →
      ¬ Nonroot parents (rangeRoot.search parents fuel x) := by
    intro fuel
    induction fuel with
    | zero =>
        intro x h hx
        simp only [rangeRoot.search] at hx
        have := hD x hx; have := h hx; omega
    | succ fuel ih =>
        intro x h
        simp only [rangeRoot.search]
        split
        · next heq =>
          intro hx; exact hx (by simpa [step] using heq)
        · next hne =>
          apply ih
          intro hy
          have hx : Nonroot parents x := by
            intro e; apply hne; simp [step] at e; simp [e]
          have h1 : D (step parents x) < D x := hdec x hx hy
          have := h hx
          change D (step parents x) ≤ fuel; omega
  exact key _ x (fun _ => by rw [hF.size]; exact hle x)

theorem step_set (parents : Array Nat) (right left z : Nat) :
    step (parents.set! right left) z =
      if z = right ∧ right < parents.size then left else step parents z := by
  unfold step
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hz : right = z
  · subst hz
    by_cases hr : right < parents.size
    · simp [hr]
    · simp [hr]
  · simp [hz, Ne.symm hz]

/-- Linking a root `right` under another root `left` keeps a forest. -/
theorem Forest.set {n : Nat} {parents : Array Nat} {count : Nat} (hF : Forest n parents count)
    {left right : Nat} (hl : ¬ Nonroot parents left) (hne : left ≠ right) (hln : left < n) :
    Forest n (parents.set! right left) (count + 1) := by
  obtain ⟨t, ht⟩ := hF.rank
  have hs := step_set parents right left
  refine ⟨by simp [hF.size], ?_, ?_⟩
  · intro z
    rw [hs]
    split
    · exact .inl hln
    · exact hF.bound z
  · refine ⟨fun z => if z = right then count else t z, ?_⟩
    have hstepl : step (parents.set! right left) left = left := by
      rw [hs]
      split
      · next h => exact absurd h.1 hne
      · exact Classical.not_not.mp hl
    intro z hz
    unfold Nonroot at hz ⊢
    by_cases hzr : z = right ∧ right < parents.size
    · have e : step (parents.set! right left) z = left := by rw [hs]; simp [hzr]
      rw [e] at hz ⊢
      obtain ⟨rfl, _⟩ := hzr
      refine ⟨by simp, fun h => absurd hstepl h⟩
    · have e : step (parents.set! right left) z = step parents z := by
        rw [hs]; split
        · next h => exact absurd h hzr
        · rfl
      rw [e] at hz ⊢
      have hzn : Nonroot parents z := hz
      have hzne : z ≠ right := by
        intro e; subst e
        exact hzn (by unfold step; rw [Array.getElem?_eq_none (by omega)]; rfl)
      simp only [hzne, ite_false]
      refine ⟨by have := (ht z hzn).1; omega, fun hy => ?_⟩
      by_cases hyr : step parents z = right
      · rw [hyr]; simp; exact (ht z hzn).1
      · simp only [hyr, ite_false]
        have e' : step (parents.set! right left) (step parents z) = step parents (step parents z) := by
          rw [hs]; split
          · next h => exact absurd h.1 hyr
          · rfl
        rw [e'] at hy
        exact (ht z hzn).2 hy

/-- A property that holds along old links, of `left`, and that `right` passes to `left`, holds
along the new links. -/
theorem closed_set {parents : Array Nat} {left right : Nat} (P Q : Nat → Prop)
    (hP : ∀ x, P x → P (step parents x)) (hl : ¬ Nonroot parents left)
    (hQP : ∀ x, Q x → x ≠ left → P x) (hPQ : ∀ x, P x → Q x) (hrl : Q right → Q left) :
    ∀ x, Q x → Q (step (parents.set! right left) x) := by
  intro z hz
  rw [step_set]
  split
  · next h => obtain ⟨rfl, _⟩ := h; exact hrl hz
  · by_cases hzl : z = left
    · subst hzl; rw [Classical.not_not.mp hl]; exact hz
    · exact hPQ _ (hP z (hQP z hz hzl))

/-! ## Steps of the worklist phase -/

/-- `s'` agrees with `s` on the graph, the parent links, the merge count and the move table. -/
def Frame (s s' : ColoringState) : Prop :=
  s'.graph = s.graph ∧ s'.parents = s.parents ∧ s'.coalesced = s.coalesced ∧ s'.moves = s.moves

theorem Frame.refl (s : ColoringState) : Frame s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Frame.trans {a b c : ColoringState} (h1 : Frame a b) (h2 : Frame b c) : Frame a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem refreshNodes_frame (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (s : ColoringState) :
    Frame s (refreshNodes context function indices s) := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices s
  rw [h]; exact Frame.refl _

theorem MovesOnly.frame {s s' : ColoringState} (h : MovesOnly s s') : Frame s s' := by
  obtain ⟨_, _, rfl, _⟩ := h; exact Frame.refl _

theorem removeNode_frame (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : Frame s (removeNode context function index s) := by
  unfold removeNode
  refine Frame.trans ?_ (refreshNodes_frame _ _ _ _)
  refine Frame.trans ?_ (MovesOnly.frame (enableMoves_spec _ _))
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem freezeMoves_frame (context : AllocationContext) (function : XFunction) (index : Nat)
    (s : ColoringState) : Frame s (freezeMoves context function index s) := by
  unfold freezeMoves
  exact (MovesOnly.frame (freezeFold_spec _ _)).trans (refreshNodes_frame _ _ _ _)

theorem combineGraph_costs (left right : Nat) (graph : Interference) :
    (combineGraph left right graph).costs = graph.costs.set! left {
      amount := (graph.costs[left]?.getD {}).amount + (graph.costs[right]?.getD {}).amount
      accesses := (graph.costs[left]?.getD {}).accesses + (graph.costs[right]?.getD {}).accesses
      unspillable := (graph.costs[left]?.getD {}).unspillable ||
        (graph.costs[right]?.getD {}).unspillable
      stackOnly := (graph.costs[left]?.getD {}).stackOnly ||
        (graph.costs[right]?.getD {}).stackOnly } := by
  unfold combineGraph
  have hloop : ∀ (l : List Nat) (g : Interference)
      (body : Nat → Interference → Id (ForInStep Interference)),
      (∀ x g, ∃ g', body x g = pure (.yield g') ∧ g'.costs = g.costs) →
      (Id.run (forIn l g body)).costs = g.costs := by
    intro l
    induction l with
    | nil => intro g body _; rfl
    | cons x rest ih =>
        intro g body hb
        obtain ⟨g', hg', hc⟩ := hb x g
        rw [List.forIn_cons, hg']
        exact (ih g' body hb).trans hc
  simp only [Id.run_bind]
  rw [hloop, hloop]
  · rfl
  all_goals
    intro x g
    split
    · exact ⟨_, rfl, by first | rw [graphEdge_costs] | rw [graphPreference_costs]⟩
    · exact ⟨_, rfl, rfl⟩

theorem combineNodes_fields (context : AllocationContext) (function : XFunction)
    (left right : Nat) (s : ColoringState) :
    let s' := combineNodes context function left right s
    s'.graph = combineGraph left right s.graph ∧ s'.parents = s.parents.set! right left ∧
      s'.coalesced = s.coalesced + 1 ∧ s'.moves = s.moves := by
  unfold combineNodes
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(refreshNodes_frame _ _ _ _).1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).1]
  · rw [(refreshNodes_frame _ _ _ _).2.1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.1]
  · rw [(refreshNodes_frame _ _ _ _).2.2.1]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.2.1]
  · rw [(refreshNodes_frame _ _ _ _).2.2.2]; simp only [refreshDegrees]
    rw [(MovesOnly.frame (enableMoves_spec _ _)).2.2.2]

theorem unsp_combineGraph (left right : Nat) (graph : Interference) (x : Nat) :
    Unsp (combineGraph left right graph) x ↔
      if x = left ∧ left < graph.costs.size then Unsp graph left ∨ Unsp graph right
      else Unsp graph x := by
  unfold Unsp
  rw [combineGraph_costs, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hx : left = x
  · subst hx
    by_cases hl : left < graph.costs.size
    · simp [hl]
    · simp [hl]
  · simp [hx, Ne.symm hx]

theorem mono_combineGraph (left right : Nat) (graph : Interference) :
    Mono graph (combineGraph left right graph) := by
  refine ⟨by rw [combineGraph_costs]; simp, fun x hx => ?_⟩
  rw [unsp_combineGraph]
  split
  · next h => obtain ⟨rfl, _⟩ := h; exact .inl hx
  · exact hx

/-- The worklist-phase invariant behind provenance: parent links form a forest, unspillable
marks only grow and pass from a node to its parent, non-stack nodes only link to non-stack nodes,
and every move starts at an in-range node and joins two register nodes. -/
structure WInv (function : XFunction) (g0 : Interference) (s : ColoringState) : Prop where
  forest : Forest function.variables.size s.parents s.coalesced
  mono : Mono g0 s.graph
  unsp : ∀ x, Unsp s.graph x → Unsp s.graph (step s.parents x)
  reg : ∀ x, registerNode function x = true → registerNode function (step s.parents x) = true
  moves : ∀ (m a b : Nat), s.moves[m]? = some (a, b) →
    a < function.variables.size ∧ registerNode function a = true ∧ registerNode function b = true

theorem WInv.frame {function : XFunction} {g0 : Interference} {s s' : ColoringState}
    (h : WInv function g0 s) (hf : Frame s s') : WInv function g0 s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, h3]; exact h.forest
  · rw [h1]; exact h.mono
  · rw [h1, h2]; exact h.unsp
  · rw [h2]; exact h.reg
  · rw [h4]; exact h.moves

theorem precolored_lt {function : XFunction} {x : Nat} (h : precolored function x = true) :
    x < function.variables.size := by
  unfold precolored variableInfo at h
  rcases Nat.lt_or_ge x function.variables.size with hx | hx
  · exact hx
  · rw [Array.getElem?_eq_none hx] at h; simp at h

theorem rangeRoot_lt {parents : Array Nat} {n : Nat}
    (hb : ∀ x, step parents x < n ∨ step parents x = x) {x : Nat} (hx : x < n) :
    rangeRoot parents x < n :=
  rangeRoot_closed (· < n) parents (fun y hy => by rcases hb y with h | h; exact h; rw [h]; exact hy) x hx

theorem combine_inv {function : XFunction} {g0 : Interference} {s : ColoringState}
    (context : AllocationContext) (h : WInv function g0 s)
    (hsize : g0.costs.size = function.variables.size)
    {left right : Nat} (hl : ¬ Nonroot s.parents left) (hne : left ≠ right)
    (hln : left < function.variables.size) (hreg : registerNode function left = true) :
    WInv function g0 (combineNodes context function left right s) := by
  obtain ⟨e1, e2, e3, e4⟩ := combineNodes_fields context function left right s
  have hcs : s.graph.costs.size = function.variables.size := h.mono.1.trans hsize
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e2, e3]; exact h.forest.set hl hne hln
  · rw [e1]; exact h.mono.trans (mono_combineGraph _ _ _)
  · rw [e1, e2]
    refine closed_set (Unsp s.graph) _ h.unsp hl ?_ (mono_combineGraph _ _ _).2 ?_
    · intro x hx hxl
      rw [unsp_combineGraph] at hx
      simpa [hxl] using hx
    · intro hr
      rw [unsp_combineGraph] at hr
      simp only [Ne.symm hne, false_and, ite_false] at hr
      rw [unsp_combineGraph]
      simp only [true_and, show left < s.graph.costs.size by omega, ite_true]
      exact .inr hr
  · rw [e2]
    exact closed_set (fun x => registerNode function x = true) _ h.reg hl (fun x hx _ => hx)
      (fun x hx => hx) (fun _ => hreg)
  · rw [e4]; exact h.moves

theorem coalesceMove_inv {function : XFunction} {g0 : Interference} {s : ColoringState}
    (context : AllocationContext) (h : WInv function g0 s)
    (hsize : g0.costs.size = function.variables.size) (move : Nat) :
    WInv function g0 (coalesceMove context function move s) := by
  have h1 : WInv function g0 { s with workMoves := s.workMoves.erase move } :=
    h.frame ⟨rfl, rfl, rfl, rfl⟩
  unfold coalesceMove
  dsimp only
  cases hm : s.moves[move]? with
  | none =>
      rw [show ((none : Option (Nat × Nat)).getD (0, 0)) = (0, 0) from rfl]
      generalize hp : (if precolored function (rangeRoot s.parents (0, 0).snd) = true then
        (rangeRoot s.parents (0, 0).snd, rangeRoot s.parents (0, 0).fst) else
        (rangeRoot s.parents (0, 0).fst, rangeRoot s.parents (0, 0).snd)) = pr
      obtain ⟨left, right⟩ := pr
      have hlr : left = right := by split at hp <;> cases hp <;> rfl
      subst hlr
      dsimp only
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact h1.frame (refreshNodes_frame _ _ _ _)
  | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨ha, hra, hrb⟩ := h.moves move a b hm
      simp only [Option.getD_some]
      have hF := h.forest
      have hra' := rangeRoot_closed _ s.parents h.reg a hra
      have hrb' := rangeRoot_closed _ s.parents h.reg b hrb
      have hal := rangeRoot_lt hF.bound ha
      generalize hp : (if precolored function (rangeRoot s.parents b) = true then
        (rangeRoot s.parents b, rangeRoot s.parents a) else
        (rangeRoot s.parents a, rangeRoot s.parents b)) = pr
      obtain ⟨left, right⟩ := pr
      have hleft : ¬ Nonroot s.parents left ∧ left < function.variables.size ∧
          registerNode function left = true := by
        split at hp
        · next hpre => cases hp; exact ⟨hF.root _, precolored_lt hpre, hrb'⟩
        · cases hp; exact ⟨hF.root _, hal, hra'⟩
      dsimp only
      split
      · exact h1.frame (refreshNodes_frame _ _ _ _)
      · next hc =>
        split
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
          exact combine_inv context h1 hsize hleft.1 hc.1.1 hleft.2.1 hleft.2.2
        · exact h1.frame ⟨rfl, rfl, rfl, rfl⟩

theorem colorWorklists_inv (context : AllocationContext) (function : XFunction)
    (g0 : Interference) (hsize : g0.costs.size = function.variables.size) :
    ∀ (s : ColoringState) (hinv : WorkInv s), WInv function g0 s →
      WInv function g0 (colorWorklists context function s hinv) := by
  intro s hinv
  induction s, hinv using colorWorklists.induct context function with
  | case1 s hinv first hs ih =>
      intro h; rw [colorWorklists]
      split
      · next index hidx => rw [hs] at hidx; cases hidx; exact ih (h.frame (removeNode_frame _ _ _ _))
      · next hidx => rw [hs] at hidx; cases hidx
  | case2 s hinv hs first hw ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next move hm => rw [hw] at hm; cases hm; exact ih (coalesceMove_inv context h hsize first)
        · next hm => rw [hw] at hm; cases hm
  | case3 s hinv hs hw first hf ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next index hi => rw [hf] at hi; cases hi; exact ih (h.frame (freezeMoves_frame _ _ _ _))
          · next hi => rw [hf] at hi; cases hi
  | case4 s hinv hs hw hf first hsp index ih =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next index' hi =>
              rw [hsp] at hi; cases hi
              exact ih (h.frame ((freezeMoves_frame _ _ _ _).trans (removeNode_frame _ _ _ _)))
            · next hi => rw [hsp] at hi; cases hi
  | case5 s hinv hs hw hf hsp =>
      intro h; rw [colorWorklists]
      split
      · next hidx => rw [hs] at hidx; cases hidx
      · split
        · next hm => rw [hw] at hm; cases hm
        · split
          · next hi => rw [hf] at hi; cases hi
          · split
            · next hi => rw [hsp] at hi; cases hi
            · exact h

theorem forIn_id_inv {α σ : Type} (P : σ → Prop) (l : List α) (body : α → σ → Id (ForInStep σ))
    (h : ∀ x ∈ l, ∀ s, P s → ∃ s', body x s = pure (.yield s') ∧ P s') :
    ∀ init, P init → P (Id.run (forIn l init body)) := by
  induction l with
  | nil => intro init hi; exact hi
  | cons x rest ih =>
      intro init hi
      obtain ⟨s', hs', hp⟩ := h x (by simp) init hi
      rw [List.forIn_cons, hs']
      exact ih (fun y hy => h y (by simp [hy])) s' hp

/-! ## The preference table keeps its size -/

theorem graphEdge_prefs (a b : Nat) (g : Interference) :
    (graphEdge a b g).preferences.size = g.preferences.size := by
  unfold graphEdge; split <;> rfl
theorem graphPreference_prefs (a b : Nat) (g : Interference) :
    (graphPreference a b g).preferences.size = g.preferences.size := by
  unfold graphPreference; split
  · rfl
  · simp [graphTouch]
theorem graphEdgeFromTouched_prefs (a b : Nat) (g : Interference) :
    (graphEdgeFromTouched a b g).preferences.size = g.preferences.size := by
  unfold graphEdgeFromTouched; split <;> rfl
theorem foldl_prefs {α : Type} (F : Interference → α → Interference) (l : List α) (g : Interference)
    (h : ∀ b a, (F b a).preferences.size = b.preferences.size) :
    (l.foldl F g).preferences.size = g.preferences.size := by
  induction l generalizing g with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih, h]
theorem graphLive_prefs (i : Nat) (live : IndexSet) (g : Interference) :
    (graphLive i live g).preferences.size = g.preferences.size := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList, foldl_prefs _ _ _ (fun _ _ => graphEdgeFromTouched_prefs _ _ _)]
  rfl
theorem graphDestroyed_prefs (rs : List mreg) (live : IndexSet) (g : Interference) :
    (graphDestroyed rs live g).preferences.size = g.preferences.size := by
  unfold graphDestroyed; exact foldl_prefs _ _ _ (fun _ _ => graphLive_prefs _ _ _)
theorem graphPairwise_prefs (l : List Nat) (g : Interference) :
    (graphPairwise l g).preferences.size = g.preferences.size := by
  unfold graphPairwise; exact foldl_prefs _ _ _ (fun _ _ => graphLive_prefs _ _ _)
theorem charge_prefs (l : List Nat) (amount accesses : Nat) (unspillable stackOnly : Bool)
    (g : Interference) :
    (charge l amount accesses unspillable stackOnly g).preferences.size = g.preferences.size := by
  unfold charge; exact foldl_prefs _ _ _ (fun _ _ => rfl)
theorem instructionCosts_prefs (f : XFunction) (ins : XInstruction) (g : Interference) :
    (instructionCosts f ins g).preferences.size = g.preferences.size := by
  cases ins <;> dsimp only [instructionCosts]
  all_goals
    repeat' split
    all_goals simp only [charge_prefs]
theorem instructionInterference_prefs (cfg : Config.CompilerConfig) (f : XFunction)
    (ins : XInstruction) (live : IndexSet) (g : Interference) :
    (instructionInterference cfg f ins live g).preferences.size = g.preferences.size := by
  unfold instructionInterference
  rw [← instructionCosts_prefs f ins g]
  generalize instructionCosts f ins g = g0
  cases ins <;> simp only [Id.run_bind, Id.run_pure]
  all_goals (try split) <;> (try split) <;> (try split) <;>
    simp [graphLive_prefs, graphPreference_prefs, graphDestroyed_prefs, graphPairwise_prefs,
      foldl_prefs]

theorem buildInterference_prefs (cfg : Config.CompilerConfig) (f : XFunction) (liveness : Liveness) :
    (buildInterference cfg f liveness).preferences.size = f.variables.size := by
  unfold buildInterference
  simp only [Id.run_bind]
  show (graphDestroyed _ _ _).preferences.size = _
  rw [graphDestroyed_prefs, Std.Legacy.Range.forIn_eq_forIn_range']
  refine forIn_id_inv (fun g : Interference => g.preferences.size = f.variables.size) _ _ ?_ _
    (by simp)
  intro j _ g hg
  split
  · next block _ =>
    refine ⟨_, rfl, ?_⟩
    rw [← hg]
    generalize liveness.after[j]?.getD ∅ = live
    induction block.instructions with
    | nil => rfl
    | cons ins rest ih => simp only [List.foldr_cons]; rw [instructionInterference_prefs, ih]
  · exact ⟨_, rfl, hg⟩

/-- The fields of `initialMoves` that the provenance invariant tracks. -/
def InitShape (function : XFunction) (graph : Interference) (s : ColoringState) : Prop :=
  s.graph = graph ∧ s.parents = (List.range function.variables.size).toArray ∧ s.coalesced = 0 ∧
    ∀ (m a b : Nat), s.moves[m]? = some (a, b) →
      a < function.variables.size ∧ registerNode function a = true ∧ registerNode function b = true

theorem initialMoves_shape (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hpref : graph.preferences.size = function.variables.size) :
    InitShape function graph (initialMoves context function graph) := by
  have key : ∀ (X : ColoringState) (d : Array Nat), InitShape function graph X →
      InitShape function graph { X with degrees := d } := fun X d h => h
  unfold initialMoves
  simp only [Id.run_bind]
  refine key _ _ ?_
  refine forIn_id_inv (InitShape function graph) _ _ ?_ _ ⟨rfl, rfl, rfl, fun m a b h => by simp at h⟩
  intro left hleft s hs
  refine ⟨_, rfl, ?_⟩
  refine forIn_id_inv (InitShape function graph) _ _ ?_ _ hs
  intro right hright s hs
  split
  · next hc =>
    repeat' split
    all_goals first
      | exact ⟨_, rfl, hs⟩
      | skip
    all_goals
      refine ⟨_, rfl, hs.1, hs.2.1, hs.2.2.1, ?_⟩
      intro m a b hm
      simp only [Array.getElem?_push] at hm
      split at hm
      · cases hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, hc.1.1.2, hc.1.2⟩
        rw [← hpref]
        cases hp : graph.preferences[left]? with
        | none => rw [hp] at hright; simp at hright
        | some _ => exact (Array.getElem?_eq_some_iff.mp hp).1
      · exact hs.2.2.2 m a b hm
  · exact ⟨_, rfl, hs⟩

theorem step_range (n x : Nat) : step (List.range n).toArray x = x := by
  unfold step
  rw [List.getElem?_toArray]
  by_cases hx : x < n <;> simp [hx]

theorem initialColoring_inv (context : AllocationContext) (function : XFunction)
    (graph : Interference) (hpref : graph.preferences.size = function.variables.size) :
    WInv function graph (initialColoring context function graph) := by
  obtain ⟨h1, h2, h3, h4⟩ := initialMoves_shape context function graph hpref
  unfold initialColoring
  refine WInv.frame ?_ (refreshNodes_frame _ _ _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ⟨fun _ => 0, ?_⟩⟩
    · show (initialMoves context function graph).parents.size = _
      rw [h2]; simp
    · intro x; right; show step (initialMoves context function graph).parents x = x
      rw [h2, step_range]
    · intro x hx
      exact absurd (by show step (initialMoves context function graph).parents x = x
                       rw [h2, step_range]) hx
  · show Mono graph (initialMoves context function graph).graph
    rw [h1]; exact Mono.refl _
  · intro x hx; show Unsp _ (step (initialMoves context function graph).parents x)
    rw [h2, step_range]; exact hx
  · intro x hx; show registerNode _ (step (initialMoves context function graph).parents x) = true
    rw [h2, step_range]; exact hx
  · exact h4

theorem buildInterference_costs_size (cfg : Config.CompilerConfig) (f : XFunction)
    (liveness : Liveness) : (buildInterference cfg f liveness).costs.size = f.variables.size := by
  unfold buildInterference
  simp only [Id.run_bind]
  show (graphDestroyed _ _ _).costs.size = _
  rw [graphDestroyed_costs, Std.Legacy.Range.forIn_eq_forIn_range']
  exact ((buildLoop_mono cfg f liveness _ _ _ (Mono.refl _)).1.1).trans (by simp)

/-- **Provenance.** After a successful `findColoring`, every register temporary (reload
destination, spill source, parallel-move temporary) that is not fixed to a stack slot is in a
machine register. The interference graph marks it unspillable, coalescing passes the mark to its
range representative, and that representative is not stack-fixed. -/
theorem findColoring_registerTemp (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : XFunction) (liveness : Liveness) (coloring : Coloring)
    (h : findColoring cfg context f liveness = .ok coloring) (x : Nat) (hx : IsRegisterTemp f x)
    (hlt : x < f.variables.size) (hreg : registerNode f x = true) (l : loc)
    (hl : coloring.locations[x]? = some l) : ∃ r, l = .R r := by
  unfold findColoring at h
  dsimp only at h
  have hinv := colorWorklists_inv context f (buildInterference cfg f liveness)
    (buildInterference_costs_size cfg f liveness) _
    (initialColoring_work context f (buildInterference cfg f liveness))
    (initialColoring_inv context f _ (buildInterference_prefs cfg f liveness))
  refine Colorability.assignColors_unspillable_register context f _ coloring h x l hl ?_ ?_
  · exact rangeRoot_closed _ _ hinv.unsp x (hinv.mono.2 x (buildInterference_unsp cfg f liveness x hx hlt))
  · have := rangeRoot_closed _ _ hinv.reg x hreg
    intro sl d t hfix
    unfold registerNode at this
    rw [hfix] at this
    cases this

end CompCert4Lean.Allocator.Provenance
