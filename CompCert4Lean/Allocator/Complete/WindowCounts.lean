import CompCert4Lean.Allocator.Complete.LocalCompetitors

/-!
# Counting the competitors of a window-local temporary (D1, numeric part)

Machine-register variables live inside a block are read later in the block
(`segs_read`, `cut_registers`).
-/

namespace CompCert4Lean.Allocator.Complete.WindowCounts

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SlotSeparation InterferenceSound
open InterferenceFootprint BoundaryRegisters LocalCompetitors
open Common.AST Backend Backend.Locations X86.Machregs

/-- A variable below `V` live before rewritten code is live after it or read by an original
instruction. -/
theorem segs_read {V : Nat} {g : XFunction} : ∀ {P N : List XInstruction}, Segs V P N →
    ∀ (X : IndexSet) (x : Nat), x ∈ N.foldr (liveBefore g) X → x < V →
      x ∈ X ∨ ∃ i ∈ P, LUse i x
  | _, _, .nil, _, _, h, _ => .inl h
  | _, _, .cons (i := i) (rest := rest) hg hs, X, x, h, hV => by
      rw [List.foldr_append] at h
      rcases hg g _ x h hV with ⟨h, _⟩ | hu
      · rcases segs_read hs X x h hV with h | ⟨k, hk, hu⟩
        · exact .inl h
        · exact .inr ⟨k, List.mem_cons_of_mem _ hk, hu⟩
      · exact .inr ⟨i, List.mem_cons_self, hu⟩

/-- A machine-register variable live at a cut inside a block is read by a later original
instruction of that block. -/
theorem cut_registers (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hF : RoundFn initial L0 F) (hL : analyzeLiveness F = .ok L)
    {x : Nat} {r : mreg} (hx : (variableInfo F x).fixed = some (.R r))
    {V : Nat} {post Fpost : List XInstruction} (hseg : Segs V post Fpost) (hxV : x < V) (j : Nat)
    (hlive : x ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {})) :
    ∃ i ∈ post, LUse i x := by
  rcases segs_read hseg _ x hlive hxV with h | h
  · exact absurd h (round_machine_dead htypes hinit hL0 hF hL hx j).1
  · exact h

end CompCert4Lean.Allocator.Complete.WindowCounts
