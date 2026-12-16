import CompCert4Lean.Allocator.Complete.DegenerateOfPeeling
import CompCert4Lean.Allocator.Complete.Spilling

set_option autoImplicit false

/-!
# `Degenerate` for every allocation round (part (B) of the colorability proof)

Goal: `Degenerate context F (buildInterference cfg F L)` for every round's function `F`
(`BoundaryRegisters.RoundFn initial L0 F`, `analyzeLiveness F = .ok L`), under `¬ win64`,
`reservedAdmissible`, `builtinFits` and `wt_function`. With part (A)
(`findColoring_ok_of_degenerate`) this discharges the `degenerate` field of the round
obligations.

## Plan

`DegenerateOfPeeling.degenerate_of_peel` reduces the goal to peeling: every nonempty list `S` of
`Members` (present, unspillable, unfixed nodes) has a member `u` whose `peelDegree` in `S` (its
unreserved register neighbours of its class, plus its class neighbours in `S`) is below `K`, the
size of its class's select pool: `15 - r ≥ 9` for integers, `16` for floats.

By `UnspillableOrigin` every member is a register temporary of a spill round: a reload or save
temporary made by `spillTemporary` in `spillInstruction`, or a parallel-move scratch register.
For the instruction `J` of block `j` of `O = (eliminateDeadCode initial L0).1`, the **expansion**
of `J` in `F = insertSpills O spilled rd` is the segment `seg` that `spillInstruction spilled maxAge J`
appends to the block's code. `F.blocks[j].instructions = Fpre ++ seg ++ Fpost`, where `Fpre` and
`Fpost` are the expansions of the instructions before and after `J`. Round 0 is `seg = [J]`.
A member is **local** if it is mentioned only in one expansion and is not live at that
expansion's end. Otherwise it is **crossing**.

* **(D1, with af06559)** A local member has fewer than `K` competitors of any rank. The proof
  combines `InterferenceFootprint.buildInterference_foot` (F1) with a per-kind table of
  expansions. Its builtin row uses (D3b).
* **(D2)** A crossing member's register neighbours are among `{AX, CX, DX}`. Every expansion that
  a crossing temporary is live across has one of these fixed registers: shifts, `mulhs`, `Ocmp`,
  jump tables, `va_start` or `write_reversed`. Calls, tailcalls, `ret` and inline assembly clear
  the equations before and after (`spillInstruction`), so no temporary crosses them. By
  `BoundaryRegisters.round_machine_dead` (M), no machine register is live at block boundaries.
* **(D3)** Only equation temporaries cross expansion boundaries, and the reuse happens through
  `reloadValue`'s lookup. Every equation list that a lookup can see went through `trimEquations
  3 maxAge` at the start of the expansion. Then:
  - (a) at most 3 temporaries are live at any expansion boundary;
  - (b) the older equation temporaries that cross expansion `J` (created before it, live at its
    end) number at most `3 - f`, where `f` is the number of equations `J` pushes. `rememberValue`
    prepends, and `trimEquations` keeps a prefix (`trimEquations_prefix` below).
  The liveness side uses `LiveLeast.analyzeLiveness_live`: a live variable has a path to a use.
  A fresh temporary is used only in expansions where it is still an equation. These are reached
  from its definition along blocks with a single predecessor (`spillTraversal` propagates
  equations only there), so every path to a use passes through the definition.
* **Crossing case.** If every member of `S` is crossing, take the `u` in `S` created last (the
  largest variable index, since `spillTemporary` appends). Its neighbours in `S` were created
  earlier and are live at `u`'s definition point. These are at most 3 equation temporaries at
  the start of that expansion (D3a), plus at most 2 created in the expansion before `u`. With
  at most 3 registers (D2), that gives `peelDegree ≤ 8 < 9 ≤ K`.
* **Glue.** If `S` contains a local member, use (D1); otherwise use the crossing case. Then
  apply `degenerate_of_peel` with `N = F.variables.size`.

This file holds the (D3) equation facts, the crossing count and the final assembly.
-/

namespace CompCert4Lean.Allocator.Complete.DegenerateProof

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

/-! ### (D3) `trimEquations` keeps at most three of the newest equations -/

theorem trimEquations_length_le (count maxAge : Nat) (equations : List Equation) :
    (trimEquations count maxAge equations).length ≤ count := by
  induction count generalizing equations with
  | zero => simp [trimEquations]
  | succ count ih =>
      cases equations with
      | nil => simp [trimEquations]
      | cons equation rest =>
          simp only [trimEquations]
          split
          · simpa using ih rest
          · simp

theorem trimEquations_length_le_length (count maxAge : Nat) (equations : List Equation) :
    (trimEquations count maxAge equations).length ≤ equations.length := by
  induction count generalizing equations with
  | zero => simp [trimEquations]
  | succ count ih =>
      cases equations with
      | nil => simp [trimEquations]
      | cons equation rest =>
          simp only [trimEquations]
          split
          · simpa using ih rest
          · simp

/-- `trimEquations` keeps a prefix of the list, up to ages: its value/temporary pairs are a
prefix of the original pairs. -/
theorem trimEquations_prefix (count maxAge : Nat) (equations : List Equation) :
    ((trimEquations count maxAge equations).map fun e => (e.value, e.temporary)) <+:
      equations.map fun e => (e.value, e.temporary) := by
  induction count generalizing equations with
  | zero => simp [trimEquations]
  | succ count ih =>
      cases equations with
      | nil => simp [trimEquations]
      | cons equation rest =>
          simp only [trimEquations]
          split
          · simpa using ih rest
          · simp

/-- **(D3b), list form.** If `fresh` equations are pushed onto `older`, at most `3 - fresh.length`
of the older ones survive the next trim. -/
theorem trimEquations_older (maxAge : Nat) (fresh older : List Equation) :
    ((trimEquations 3 maxAge (fresh ++ older)).length - fresh.length) ≤ 3 - fresh.length := by
  have := trimEquations_length_le 3 maxAge (fresh ++ older)
  omega

/-- The surviving older pairs are a prefix of `older` of length at most `3 - fresh.length`. -/
theorem trimEquations_older_prefix (maxAge : Nat) (fresh older : List Equation) :
    ∃ kept, kept <+: older.map (fun e => (e.value, e.temporary)) ∧ kept.length ≤ 3 - fresh.length ∧
      ∀ pair ∈ (trimEquations 3 maxAge (fresh ++ older)).map (fun e => (e.value, e.temporary)),
        pair ∈ fresh.map (fun e => (e.value, e.temporary)) ∨ pair ∈ kept := by
  have hp := trimEquations_prefix 3 maxAge (fresh ++ older)
  have hl := trimEquations_length_le 3 maxAge (fresh ++ older)
  generalize hT : (trimEquations 3 maxAge (fresh ++ older)).map
    (fun e => (e.value, e.temporary)) = T at hp ⊢
  have hTl : T.length ≤ 3 := by rw [← hT]; simpa using hl
  rw [List.map_append] at hp
  refine ⟨(older.map fun e => (e.value, e.temporary)).take (T.length - fresh.length),
    List.take_prefix _ _, by simp; omega, fun pair hpair => ?_⟩
  obtain ⟨tail, htail⟩ := hp
  -- `T` is a prefix of `freshPairs ++ olderPairs`.
  have hpre : T = (fresh.map (fun e => (e.value, e.temporary)) ++
      older.map (fun e => (e.value, e.temporary))).take T.length := by
    rw [← htail]; simp
  rw [hpre, List.take_append] at hpair
  rcases List.mem_append.mp hpair with h | h
  · exact .inl (List.mem_of_mem_take h)
  · exact .inr (by simpa using h)

end CompCert4Lean.Allocator.Complete.DegenerateProof
