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

end CompCert4Lean.Allocator.Provenance
