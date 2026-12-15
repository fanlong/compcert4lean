import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Allocator.Complete.ColorabilityProof

/-!
# The completeness premise on builtins

`builtinFits` is the check `allocate` runs. Its clobber count `|destroyed ∩ pool|` misses the
unreserved registers of a class outside the allocatable pool: `FP0` (class 1), which inline
assembly destroys when it clobbers `"ST0"`. Such a register still conflicts with every operand
of the statement, and the colourability argument (`Degenerate`) counts it among the competitors
of an operand's reload temporary. So for inline assembly with full float demand that clobbers
`"ST0"`, `builtinFits` holds, allocation happens to succeed, but no argument through
`Degenerate` covers it.

`builtinFitsStrict` is the proof-side premise: it counts every unreserved register of the class
the builtin destroys (`strictClobbered`). It implies `builtinFits` (`builtinFits_of_strict`), and
only differs from it on inline assembly clobbering `"ST0"` at full float demand.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinFitsStrict

open CompCert4Lean
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Backend
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

/-- The machine registers of class `c`. -/
def classRegisters (c : Nat) : List mreg := all_mregs.filter fun r => machineClass r == c

/-- The unreserved registers of class `c` that `destroyed` names. -/
def strictClobbered (context : AllocationContext) (c : Nat) (destroyed : List mreg) : Nat :=
  ((classRegisters c).filter fun r =>
    destroyed.any (regEqual r) && !context.reserved.any (regEqual r)).length

/-- `builtinDemand`'s needed count, with `strictClobbered` for the clobbers. -/
def strictDemand (context : AllocationContext) (types : RTLtyping.regenv) (c : Nat)
    (arguments : List (builtin_arg Registers.reg)) (result : builtin_res Registers.reg)
    (pins : List (Option mreg) × List (Option mreg)) (destroyed : List mreg) : Nat :=
  max (operandDemand context types c (params_of_builtin_args arguments) pins.1)
      (operandDemand context types c (params_of_builtin_res result) pins.2) +
    strictClobbered context c destroyed

/-- One builtin fits in the strict sense in both register classes. -/
def builtinFitsStrictAt (context : AllocationContext) (types : RTLtyping.regenv)
    (ef : external_function) (arguments : List (builtin_arg Registers.reg))
    (result : builtin_res Registers.reg) : Bool :=
  !builtinNeedsRegisters ef ||
    [0, 1].all fun c => decide (strictDemand context types c arguments result
      (builtinConstraints ef) (destroyed_by_builtin ef) ≤ (registerPool context c).length)

/-- **The completeness premise on builtins**: every builtin that needs registers fits, counting
every unreserved destroyed register of the class. -/
def builtinFitsStrict (context : AllocationContext) (types : RTLtyping.regenv)
    (function : RTL.function) : Bool :=
  (PTree.elements function.fn_code).all fun
    | (_, .Ibuiltin ef arguments result _) => builtinFitsStrictAt context types ef arguments result
    | _ => true

theorem classRegisters_nodup (c : Nat) : (classRegisters c).Nodup :=
  (by decide : all_mregs.Nodup).filter _

theorem mem_classRegisters {c : Nat} {r : mreg} : r ∈ classRegisters c ↔ machineClass r = c := by
  unfold classRegisters
  simp only [List.mem_filter, beq_iff_eq, and_iff_right_iff_imp]
  intro _
  exact all_mregs_complete r

theorem machineClass_of_mem_pool {context : AllocationContext} {c : Nat} {r : mreg}
    (hc : c = 0 ∨ c = 1) (h : r ∈ registerPool context c) :
    machineClass r = c ∧ context.reserved.any (regEqual r) = false := by
  have hcls : ∀ l : List mreg, (∀ x ∈ l, machineClass x = c) →
      r ∈ available context l → machineClass r = c ∧ context.reserved.any (regEqual r) = false :=
    fun l hl hr => by
      unfold available at hr
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
      exact ⟨hl r hr.1, hr.2⟩
  unfold registerPool preferredRegisters remainingRegisters at h
  rcases hc with rfl | rfl
  · simp only [beq_self_eq_true, ite_true, List.mem_append] at h
    rcases h with h | h
    · exact hcls _ (by decide) h
    · exact hcls _ (by decide) h
  · simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ite_false,
      List.mem_append] at h
    rcases h with h | h
    · exact hcls _ (by decide) h
    · simp [available] at h

/-- The pool clobber count is at most the strict one. -/
theorem clobbered_le_strict (context : AllocationContext) {c : Nat} (hc : c = 0 ∨ c = 1)
    (destroyed : List mreg) :
    ((registerPool context c).filter fun r => destroyed.any (regEqual r)).length ≤
      strictClobbered context c destroyed := by
  have hnd : (registerPool context c).Nodup := by
    have := Colorability.selectPool_nodup context c
    have hc2 : c ≠ 2 := by omega
    simpa [Colorability.selectPool, hc2] using this
  refine List.Nodup.length_le_of_subset (hnd.filter _) ?_
  intro r hr
  obtain ⟨hp, hd⟩ := List.mem_filter.mp hr
  obtain ⟨hcl, hres⟩ := machineClass_of_mem_pool hc hp
  exact List.mem_filter.mpr ⟨mem_classRegisters.mpr hcl, by simp [hd, hres]⟩

/-- The strict clobber count is at most the number of destroyed registers. -/
theorem strictClobbered_le (context : AllocationContext) (c : Nat) (destroyed : List mreg) :
    strictClobbered context c destroyed ≤ destroyed.length := by
  unfold strictClobbered
  refine List.Nodup.length_le_of_subset ((classRegisters_nodup c).filter _) ?_
  intro r hr
  obtain ⟨-, hd⟩ := List.mem_filter.mp hr
  simp only [Bool.and_eq_true, List.any_eq_true] at hd
  obtain ⟨⟨y, hy, hry⟩, -⟩ := hd
  rw [(Colorability.regEqual_iff r y).mp hry]
  exact hy

/-- **The strict premise implies the check `allocate` runs.** -/
theorem builtinFits_of_strict {context : AllocationContext} {types : RTLtyping.regenv}
    {f : RTL.function} (h : builtinFitsStrict context types f = true) :
    builtinFits context types f = true := by
  unfold builtinFits builtinOverflow
  rw [Option.isNone_iff_eq_none, List.findSome?_eq_none_iff]
  rintro ⟨node, i⟩ hmem
  have hi := List.all_eq_true.mp h _ hmem
  cases i with
  | Ibuiltin ef args res s =>
      dsimp only at hi ⊢
      split
      · rename_i hn
        simp only [builtinFitsStrictAt, hn, Bool.not_true, Bool.false_or, List.all_cons,
          List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hi
        rw [List.findSome?_eq_none_iff]
        intro c hc
        have hc' : c = 0 ∨ c = 1 := by simpa using hc
        have hle : (builtinDemand context types c args res (builtinConstraints ef)
            (destroyed_by_builtin ef)).1 ≤ (builtinDemand context types c args res
            (builtinConstraints ef) (destroyed_by_builtin ef)).2 := by
          have hs : strictDemand context types c args res (builtinConstraints ef)
              (destroyed_by_builtin ef) ≤ (registerPool context c).length := by
            rcases hc' with rfl | rfl
            · exact hi.1
            · exact hi.2
          have := clobbered_le_strict context hc' (destroyed_by_builtin ef)
          simp only [builtinDemand, strictDemand] at hs ⊢
          omega
        revert hle
        generalize builtinDemand context types c args res (builtinConstraints ef)
          (destroyed_by_builtin ef) = d
        obtain ⟨n, a⟩ := d
        intro hle
        simp only at hle ⊢
        split
        · omega
        · rfl
      · rfl
  | _ => rfl

end CompCert4Lean.Allocator.Complete.BuiltinFitsStrict
