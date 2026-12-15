import CompCert4Lean.Allocator.Complete.SpillReuse
import CompCert4Lean.Allocator.Complete.EntryBlockProof
import CompCert4Lean.Allocator.Complete.EntryObligation

set_option autoImplicit false

/-!
# Item (c1) for an allocation trace, premise-free

`SpillReuse.insertSpills_reuse` for the final round of `allocateTrace`. Its premises come from
the trace:
- the original function (dead-code-eliminated first XTL) mirrors predecessors;
- its instructions define only its variables;
- variables from the original count upward are not range roots.
-/

namespace CompCert4Lean.Allocator.Complete.SpillReuseTrace

open CompCert4Lean.Allocator.Complete BudgetAnnotation SpillReuse SpillTraversal LivenessSound
open EntryPremises

theorem xtlDefs_sub_instrVars (ins : XInstruction) : ∀ x ∈ xtlDefs ins, x ∈ instrVars ins := by
  intro x hx
  cases ins <;> simp_all [xtlDefs, instrVars]

/-- A range variable is below the range count. -/
theorem rangeOf_lt {t : Trace} {owner : Nat → Option Nat} (hown : RangeOrigins.Owned owner t.ranges)
    (hgood : RangeOrigins.Good owner t.parameters) {x k : Nat} (h : RangeOf t x k) :
    x < t.ranges.parents.size := by
  obtain ⟨m, hm, i, hi, rfl⟩ := h
  have hgm : RangeOrigins.Good owner m := by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hgood
    · obtain ⟨e, he, hme⟩ := List.mem_flatMap.1 hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
      have hE := hown.entries j
      rw [Array.getElem?_toList] at hj
      rw [hj] at hE
      simp only [Option.getD_some] at hE
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl | rfl | rfl
      · exact hE.1
      · exact hE.2.1
      · exact hE.2.2.1
      · exact hE.2.2.2
  have hown_i := hgm k i hi
  have hlt : i < t.ranges.parents.size := by
    rcases Nat.lt_or_ge i t.ranges.parents.size with h | h
    · exact h
    · rw [hown.fresh i h] at hown_i; cases hown_i
  refine ColoringInvariants.rangeRoot_lt (fun y => ?_) hlt
  unfold ColoringInvariants.step
  rcases Nat.lt_or_ge y t.ranges.parents.size with hy | hy
  · rw [Array.getElem?_eq_getElem hy]; exact .inl (hown.bound y hy)
  · rw [Array.getElem?_eq_none hy]; exact .inr rfl

open TraceConflicts SpillLiveness in
/-- **Item (c1), premise-free.** The final round is the original function, or a spill round of
it in which every block is a rewriting from equations whose fresh temporaries hold their values'
keys in the unfiltered holds traversal (`shadowHolds`). -/
theorem trace_reuse {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    {origin : Array (List Nat)} (ho : rangeOrigins t = .ok origin) :
    t.function = (eliminateDeadCode t.initial t.initialLiveness).1 ∨
      ∃ (spilled : IndexSet) (round n : Nat),
        insertSpills (eliminateDeadCode t.initial t.initialLiveness).1 spilled round =
          .ok (t.function, n) ∧
        ∀ (j : Nat) (b : XBlock), t.function.blocks[j]? = some b →
          ∃ (b0 : XBlock) (s0 s1 : SpillState),
            (eliminateDeadCode t.initial t.initialLiveness).1.blocks[j]? = some b0 ∧
            s0.code = #[] ∧ t.initial.variables.size ≤ s0.variables.size ∧
            (b0.instructions.forM (spillStep spilled (roundAge round) (touchesOutside b0))).run s0 =
              .ok ((), s1) ∧
            b.instructions = s1.code.toList ∧
            Reuse origin t.initial.variables.size s0.equations
              ((shadowHolds origin t.function).1[j]?.getD {}) s0.variables := by
  rcases (trace_final h).1 with he | ⟨sp, rd, n, hs⟩
  · exact .inl he
  refine .inr ⟨sp, rd, n, hs, ?_⟩
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial h
  have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
  obtain ⟨hwf1, -, hvars1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  have hpred1 : PredWF (eliminateDeadCode t.initial t.initialLiveness).1 :=
    predWF_of_sameCFG (sameCFG_eliminateDeadCode _ _) hpred0
  obtain ⟨R, P, I, -, -, -, hsplit, -, -, -, -, -, hRV, -⟩ := EntryBlockProof.buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, -, -⟩ := hsplit
  subst hR
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hpsize : t.ranges.parents.size ≤ t.initial.variables.size := hown.sizes ▸ hRV
  have hdefs : ∀ (j : Nat) (b : XBlock),
      (eliminateDeadCode t.initial t.initialLiveness).1.blocks[j]? = some b →
      ∀ ins ∈ b.instructions, ∀ x ∈ xtlDefs ins,
        x < (eliminateDeadCode t.initial t.initialLiveness).1.variables.size := by
    intro j b hb ins hins x hx
    have hmem : b ∈ (eliminateDeadCode t.initial t.initialLiveness).1.blocks.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
    exact (hwf1.2 b hmem).2 ins hins |>.1 x (xtlDefs_sub_instrVars ins x hx)
  have hroot : ∀ x, (eliminateDeadCode t.initial t.initialLiveness).1.variables.size ≤ x →
      NonRoot origin x := by
    intro x hx k l hxl
    rw [hvars1] at hx
    rcases EntryObligation.origin_sound ho x _ hxl with hn | ⟨k', hk', hR⟩
    · cases hn
    · have := rangeOf_lt hown hgood hR
      omega
  have := insertSpills_reuse origin hpred1 hdefs hroot hs
  rw [hvars1] at this
  exact this

end CompCert4Lean.Allocator.Complete.SpillReuseTrace
