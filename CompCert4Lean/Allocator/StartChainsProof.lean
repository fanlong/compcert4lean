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

/-- **The final spill round.** Every rewritten block starts from equations whose values, when
current at the block (`C j`), are OK in the filtered holds traversal. -/
theorem insertSpills_reuseF (t : Trace) (origin : Array (List Nat)) {original g : XFunction}
    {spilled : IndexSet} {round n : Nat} (hpred : LivenessSound.PredWF original)
    (hdefs : ∀ (j : Nat) (b : XBlock), original.blocks[j]? = some b →
      ∀ ins ∈ b.instructions, ∀ x ∈ xtlDefs ins, x < original.variables.size)
    (hroot : ∀ x, original.variables.size ≤ x → NonRoot origin x)
    (hA : ∀ (s0 s1 : SpillState) (xs : List XInstruction),
      (xs.forM (spillInstruction spilled (SpillTraversal.roundAge round))).run s0 = .ok ((), s1) →
      ∀ x ∈ xs, ∀ v ∈ xtlDefs x, ∃ y ∈ s1.code.toList, v ∈ xtlDefs y)
    (C : Nat → Nat → Prop)
    (hedge : ∀ (p : Nat) (b0 : XBlock), original.blocks[p]? = some b0 → ∀ j ∈ b0.successors,
      ∀ v, C j v →
        ((SpillTraversal.Single original p → C p v) ∨ ∃ y ∈ b0.instructions, v ∈ xtlDefs y) ∧
        (∀ y ∈ b0.instructions, ∀ d ∈ xtlDefs y, d ≠ v →
          ∀ k ∈ origin[d]?.getD [], k ∉ origin[v]?.getD []) ∧
        (∀ ins, PTree.get b0.source t.source.fn_code = some ins →
          ∀ k ∈ origin[v]?.getD [], k ∈ closedDefs ins → ∃ y ∈ b0.instructions, v ∈ xtlDefs y))
    (h : insertSpills original spilled round = .ok (g, n)) :
    ∀ (j : Nat) (b : XBlock), g.blocks[j]? = some b →
      ∃ (b0 : XBlock) (s0 s1 : SpillState), original.blocks[j]? = some b0 ∧ s0.code = #[] ∧
        original.variables.size ≤ s0.variables.size ∧
        (b0.instructions.forM (spillInstruction spilled (SpillTraversal.roundAge round))).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList ∧
        ReuseF origin original.variables.size (C j) s0.equations
          ((holdsTraversal g.blocks (holdsStep origin) (holdsClose t origin)
            (g.entry :: (List.range g.blocks.size).filter (fun index =>
              (g.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false) ++
              List.range g.blocks.size) {}
            (Array.replicate g.blocks.size {}) (Array.replicate g.blocks.size {})).1[j]?.getD {})
          s0.variables := by
  let N := original.variables.size
  obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runsIx (original := original)
    (spilled := spilled) (step := holdsStep origin) (close := holdsClose t origin)
    (I := fun j E H vs => ReuseF origin N (C j) E H vs ∧
      (E ≠ [] → SpillTraversal.Single original j))
    (S := fun s => N ≤ s.variables.size)
    (R := fun s s' => s.variables.size ≤ s'.variables.size) round hpred
    (fun _ _ _ => ⟨fun e he => by simp at he, fun h => absurd rfl h⟩) (fun _ _ h => h)
    (fun _ => Nat.le_refl _) (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) (fun _ _ => Nat.le_refl _)
    (fun _ _ _ _ _ hR hI => ⟨fun e he => let ⟨a, b, c⟩ := hI.1 e he;
      ⟨a, Nat.lt_of_lt_of_le b hR, c⟩, hI.2⟩)
    (fun index block hblock s0 s1 H hS hc hI hr => by
      have hI' : ReuseF origin N (fun v => SpillTraversal.Single original index → C index v)
          s0.equations H s0.variables := fun e he => by
        obtain ⟨a, b, c⟩ := hI.1 e he
        exact ⟨a, b, fun hB => c (hB (hI.2 fun h => by rw [h] at he; cases he))⟩
      have hA' := hA s0 s1 block.instructions hr
      refine ⟨?_, ?_, fun j hj hsj => ⟨?_, fun _ => hsj⟩⟩
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ h => h.elim)).1
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ h => h.elim)).2.1
      · exact (edge_reuse t origin hroot spilled _ block (hdefs index block hblock) s0 s1 H hS hc
          hI' hr hA' (C j) (fun v hv => (hedge index block hblock j hj v hv).1)
          (fun v hv => (hedge index block hblock j hj v hv).2.1)
          (fun v hv => (hedge index block hblock j hj v hv).2.2)).2.2)
    (Nat.le_refl _) h
  intro j b hb
  obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc, hE, hr, hcode, hinc, -⟩ := hall j b hb
  rw [hb] at hb'; cases hb'
  refine ⟨b0, s0, s1, hb0, hc, hS0, hr, hcode, ?_⟩
  rcases hinc with hn | ⟨hI, -⟩
  · rw [hE, hn]; intro e he; simp at he
  · rw [hE]; exact hI.1

end Edge

end CompCert4Lean.Allocator.StartChainsProof
