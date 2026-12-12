import CompCert4Lean.Allocator.StartCurrentProof
import CompCert4Lean.Allocator.StartArgsProof
import CompCert4Lean.Allocator.OperandChainsProof

set_option autoImplicit false

/-!
# Operand chains at block start (`StartArgs.StartChains`)

The reuse invariant of `FilteredReuse.block_reuseF`, carried across the edges of the final spill
round with `SpillTraversal.insertSpills_runsIx`. A reload equation entering block `j` is OK in the
annotation's holds at the start of `j` whenever its value is `Current` at `j`
(`StartCurrent.Current`). `StartCurrent.EdgeCurrent` moves currency back across the edge; the
holds at the end of the predecessor keep the key, because the annotation's end filter
(`holdsClose`) drops only keys no root definition of the block realises.
-/

namespace CompCert4Lean.Allocator.StartChainsProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator BudgetAnnotation SpillReuse FilteredReuse StartCurrent

section Edge

variable {origin : Array (List Nat)}

/-- **One edge.** The reuse invariant after a block, closed by the annotation's end filter,
for the values current at a successor. -/
theorem edge_reuse (t : Trace) (origin : Array (List Nat)) {N : Nat} {B : Nat → Prop}
    (hroot : ∀ x, N ≤ x → NonRoot origin x)
    (spilled : IndexSet) (maxAge : Nat) (b0 : XBlock)
    (hdefs : ∀ ins ∈ b0.instructions, ∀ x ∈ xtlDefs ins, x < N) (s0 s1 : SpillState) (H : Holds)
    (hS : N ≤ s0.variables.size) (hc : s0.code = #[])
    (hI : ReuseF origin N B s0.equations H s0.variables)
    (hr : (b0.instructions.forM (spillInstruction spilled maxAge)).run s0 = .ok ((), s1))
    (hA : ∀ x ∈ b0.instructions, ∀ v ∈ xtlDefs x, ∃ y ∈ s1.code.toList, v ∈ xtlDefs y)
    (C : Nat → Prop)
    (hB : ∀ v, C v → B v ∨ ∃ y ∈ b0.instructions, v ∈ xtlDefs y)
    (hC2 : ∀ v, C v → ∀ y ∈ b0.instructions, ∀ d ∈ xtlDefs y, d ≠ v →
      ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD [])
    (hC3 : ∀ v, C v → ∀ ins, PTree.get b0.source t.source.fn_code = some ins →
      ∀ k ∈ origin[v]?.getD [], k ∈ closedDefs ins → ∃ y ∈ b0.instructions, v ∈ xtlDefs y) :
    N ≤ s1.variables.size ∧ s0.variables.size ≤ s1.variables.size ∧
    ReuseF origin N C s1.equations
      (holdsClose t origin { b0 with instructions := s1.code.toList }
        (s1.code.toList.foldl (holdsStep origin) H)) s1.variables := by
  obtain ⟨hN1, hsz, heqs, hhits⟩ :=
    block_reuseF hroot spilled maxAge b0.instructions hdefs s0 s1 H hS hc hI hr
  refine ⟨hN1, hsz, fun e he => ?_⟩
  obtain ⟨h1, h2, h3⟩ := heqs e he
  refine ⟨h1, h2, fun hcur => ?_⟩
  have hok := h3 ⟨(hB _ hcur).imp id fun ⟨y, hy, hv⟩ => hA y hy _ hv, fun y hy d hd hne k hk => by
    rcases hhits y hy d hd with hN | ⟨x, hx, hdx⟩
    · rw [nonroot_origin (hroot d hN)] at hk; cases hk
    · exact hC2 _ hcur x hx d hdx hne k hk⟩
  intro k hk
  have hk' := hok k hk
  unfold holdsClose
  split
  · exact hk'
  · rename_i ins hins
    rw [getD_holds_map _ _ _ fun z => by split <;> simp]
    rw [nonroot_origin (hroot _ h1)]
    simp only [List.isEmpty_nil, ↓reduceIte, List.mem_filter, hk', true_and]
    simp only [lostDefs, List.contains_eq_mem, List.mem_filter, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, List.mem_flatMap, not_exists, not_and]
    intro hcl
    obtain ⟨y, hy, hv⟩ := hA _ (hC3 _ hcur ins hins k hk hcl).choose_spec.1 _
      (hC3 _ hcur ins hins k hk hcl).choose_spec.2
    exact fun h => h e.value ⟨y, hy, hv⟩ hk

end Edge

end CompCert4Lean.Allocator.StartChainsProof
