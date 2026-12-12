import CompCert4Lean.Allocator.DegenerateOfPeeling
import CompCert4Lean.Allocator.ColoringInvariants
import CompCert4Lean.Allocator.LocalCompetitors
import CompCert4Lean.Allocator.SpillDefs
import CompCert4Lean.Allocator.BudgetAnnotation

set_option autoImplicit false

/-!
# The crossing case of the peeling argument

`peel_count`: a member's `peelDegree` is at most the number of its candidate register
neighbours, plus the visible equation temporaries, plus the other trimmed end equation
temporaries. For the newest member of a set of crossing members these are at most `3`, `3` and
`2`, so the degree is below `9`.
-/

namespace CompCert4Lean.Allocator.CrossingCount

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Colorability Degenerate DegenerateOfPeeling
open Backend.Locations X86.Machregs

variable {context : AllocationContext} {function : XFunction} {g0 : Interference}

/-- **The count.** If `u` is not its own neighbour, its register neighbours that count are in
`Fx`, and its unfixed class neighbours in `S` are in `Vis` or `T`, where `u ∈ T`, then
`peelDegree S u ≤ |Fx| + |Vis| + (|T| - 1)`. -/
theorem peel_count (S : List Nat) (u : Nat) (Fx Vis T : List Nat)
    (hirr : u ∉ g0.adjacency[u]?.getD {})
    (hfix : ∀ w ∈ g0.adjacency[u]?.getD {}, ∀ r, (variableInfo function w).fixed = some (.R r) →
      machineClass r = nodeClass function g0 u → context.reserved.any (regEqual r) = false →
      w ∈ Fx)
    (hunf : ∀ w ∈ g0.adjacency[u]?.getD {}, (variableInfo function w).fixed = none → w ∈ S →
      nodeClass function g0 w = nodeClass function g0 u → w ∈ Vis ∨ w ∈ T)
    (huT : u ∈ T) :
    peelDegree context function g0 S u ≤ Fx.length + Vis.length + (T.length - 1) := by
  unfold peelDegree
  have hnd := (ColoringInvariants.nodup_toList (g0.adjacency[u]?.getD {})).filter
    (fun w => match (variableInfo function w).fixed with
      | some (.R r) => machineClass r == nodeClass function g0 u && !context.reserved.any (regEqual r)
      | some (.S ..) => false
      | none => decide (w ∈ S) && nodeClass function g0 w == nodeClass function g0 u)
  have hsub := List.Nodup.length_le_of_subset (l₂ := Fx ++ Vis ++ T.erase u) hnd (by
    intro w hw
    obtain ⟨hwl, hp⟩ := List.mem_filter.1 hw
    have hwa : w ∈ g0.adjacency[u]?.getD {} := Std.TreeSet.mem_toList.1 hwl
    have hne : w ≠ u := by rintro rfl; exact hirr hwa
    split at hp
    · next r hr =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
        exact List.mem_append_left _ (List.mem_append_left _ (hfix w hwa r hr hp.1 hp.2))
    · simp at hp
    · next hr =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        rcases hunf w hwa hr hp.1 hp.2 with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ ((List.mem_erase_of_ne hne).2 h))
  simp only [List.length_append, List.length_erase_of_mem huT] at hsub
  omega

/-! ## Footprint edges start at definitions -/

open InterferenceFootprint LivenessSound BudgetAnnotation SpillDefs in
/-- The defining side of a footprint edge is a definition, a parallel move scratch or a machine
register. The other side is live after the instruction or mentioned by it. -/
theorem foot_defs (cfg : Config.CompilerConfig) (f : XFunction) (ins : XInstruction) (A : IndexSet)
    {x y : Nat} (h : Foot cfg f ins A x y) :
    (x ∈ xtlDefs ins ∨ x ∈ scratchOf ins ∨ ∃ m, x = machineIndex m) ∧
      (y ∈ A ∨ y ∈ instrVars ins) := by
  refine ⟨?_, (LocalCompetitors.foot_sides cfg f ins A h).2⟩
  cases ins <;> simp only [Foot] at h <;>
    simp only [xtlDefs, scratchOf, List.mem_cons, List.not_mem_nil,
      or_false] at h ⊢
  all_goals grind

end CompCert4Lean.Allocator.CrossingCount
