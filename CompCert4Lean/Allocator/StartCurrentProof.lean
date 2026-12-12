import CompCert4Lean.Allocator.StartCurrent
import CompCert4Lean.Allocator.EntryLayoutProof
import CompCert4Lean.Allocator.EntryObligation

set_option autoImplicit false

/-!
# Current range roots at block starts (proofs)

* `entryShape`: the dead-code-eliminated entry block is `entryCode` of the surviving parameter
  pairs followed by a branch (`EntryBlockProof.dce_entry`); its move sources are the parameters'
  fixed locations, and a fixed variable is not a range root (`EntryObligation.origin_sound`,
  `EntryBlockProof.root_unfixed`).
-/

namespace CompCert4Lean.Allocator.StartCurrentProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof
open StartCurrent

/-! ## The entry block -/

theorem entryShape (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    EntryShape cfg context f := by
  intro t origin ht ho b0 hb0 y hy
  obtain ⟨types, -, hinit, -, instrs, hsplitT⟩ := SpillLiveness.trace_initial ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, -, -, hentry0, -, hlast0, -,
    hloclen, hlocs, -, hshape, -, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  -- a variable fixed in the first XTL is not a range root
  have hnr : ∀ a l, fixedAt t.initial.variables a = some l → origin[a]?.getD [] = [] := by
    intro a l ha
    cases hoa : origin[a]? with
    | none => rfl
    | some o =>
      rcases EntryObligation.origin_sound ho a o hoa with h | ⟨k, -, m, hm, i, hi, hx⟩
      · simp [h]
      · exfalso
        obtain ⟨hlt, hfx⟩ := root_unfixed hown (EntryLayoutProof.rangeOf_owner hown hgood hm hi)
        rw [hx] at hlt hfx
        unfold fixedAt at hfx ha
        rw [hpre.2 _ hlt, hfx] at ha
        cases ha
  have hloc : ∀ (i x : Nat), locations[i]? = some x → origin[x]?.getD [] = [] := by
    intro i x hx
    have hi : i < locations.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨l, v, -, h2, h3⟩ := hlocs i (hloclen ▸ hi)
    rw [hx] at h2; cases h2
    exact hnr _ _ h3
  obtain ⟨pairs, it0, ft0, helim, -, hpidx, -⟩ :=
    dce_entry t.initial (t.initialLiveness.after[I.size]?.getD {}) locations _ code0 hshape
  have hsrc : ∀ p ∈ pairs, origin[p.1]?.getD [] = [] := fun p hp => by
    obtain ⟨i, h1, -⟩ := hpidx p hp
    exact hloc i _ h1
  rw [hentry0, eliminateDeadCode_blocks, hlast0] at hb0
  simp only [Option.map_some, Option.some.injEq] at hb0
  subst hb0
  simp only [eliminatedBlock] at hy
  rw [eliminateBlock_branch, helim] at hy
  rcases List.mem_append.1 hy with hy | hy
  · unfold entryCode at hy
    split at hy
    · cases hy
    · rename_i s d _
      rw [List.mem_singleton] at hy
      exact .inl ⟨s, d, hy, hsrc (s, d) (by simp)⟩
    · rw [List.mem_singleton] at hy
      refine .inr (.inl ⟨_, _, _, _, hy, fun a ha => ?_⟩)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact hsrc p hp
  · rw [List.mem_singleton] at hy
    exact .inr (.inr ⟨_, hy⟩)

end CompCert4Lean.Allocator.StartCurrentProof
