import CompCert4Lean.Allocator.Complete.SlotSeparation

set_option autoImplicit false

/-!
# Computed liveness is justified (completeness plan §5.6, item (a))

`analyzeLiveness_least` (`SlotSeparation`) puts the computed liveness below every post-fixpoint
given as live sets. Here the post-fixpoint is a predicate, `LiveB`/`LiveA`: the inductive
(least) liveness, where a variable is live at the start of a block when the block's
`liveBefore` makes it live from a set of variables live at the start of a successor. Its
derivations are the paths to a use. `analyzeLiveness_live`: everything the analysis computes is
`LiveB` (before a block) or `LiveA` (after it).
-/

namespace CompCert4Lean.Allocator.Complete.LiveLeast

open CompCert4Lean.Allocator.Complete LivenessSound SlotSeparation

/-- Inductive liveness at the start of block `i` (`succ v` names the successor each variable of
`S` is live into). -/
inductive LiveB (f : XFunction) : Nat → Nat → Prop
  | step (i : Nat) (b : XBlock) (hb : f.blocks[i]? = some b) (S : IndexSet)
      (succ : Nat → Nat) (hsucc : ∀ v ∈ S, succ v ∈ b.successors)
      (hS : ∀ v ∈ S, LiveB f (succ v) v) (v : Nat)
      (hv : v ∈ b.instructions.foldr (liveBefore f) S) : LiveB f i v

/-- Inductive liveness at the end of block `i`. -/
def LiveA (f : XFunction) (i v : Nat) : Prop :=
  ∃ b, f.blocks[i]? = some b ∧ ∃ s ∈ b.successors, LiveB f s v

/-- The computed live sets are below the predicates `B` (before) and `A` (after). -/
def BelowP (L : Liveness) (B A : Nat → Nat → Prop) : Prop :=
  ∀ i v, (v ∈ L.before[i]?.getD {} → B i v) ∧ (v ∈ L.after[i]?.getD {} → A i v)

theorem belowP_update (f : XFunction) {state : Liveness}
    (hb : BelowP state (LiveB f) (LiveA f)) (index : Nat) (block : XBlock)
    (hblock : f.blocks[index]? = some block) :
    BelowP (liveUpdate state index
      (setUnion (state.before[index]?.getD {})
        (block.instructions.foldr (liveBefore f) (successorsLive block state.before)))
      (successorsLive block state.before)) (LiveB f) (LiveA f) := by
  have hafter : ∀ v ∈ successorsLive block state.before, ∃ s ∈ block.successors, LiveB f s v := by
    intro v hv
    obtain ⟨s, hs, hv⟩ := mem_successorsLive' hv
    exact ⟨s, hs, (hb s v).1 hv⟩
  intro i v
  simp only [liveUpdate, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hi : index = i
  · subst hi
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · by_cases hlt : index < state.before.size
      · simp only [hlt, ite_true, Option.getD_some] at hv
        rcases mem_setUnion.1 hv with hv | hv
        · exact (hb index v).1 hv
        · exact .step index block hblock _ (fun w => if h : w ∈ successorsLive block state.before
            then (hafter w h).choose else 0) (fun w hw => by simp only [hw, dite_true]; exact (hafter w hw).choose_spec.1)
            (fun w hw => by simp only [hw, dite_true]; exact (hafter w hw).choose_spec.2) v hv
      · simp [hlt] at hv
    · by_cases hlt : index < state.after.size
      · simp only [hlt, ite_true, Option.getD_some] at hv
        exact ⟨block, hblock, hafter v hv⟩
      · simp [hlt] at hv
  · simp only [hi, ite_false]
    exact hb i v

theorem livenessWorklist_belowP (f : XFunction) (pending : List Nat) (queued : IndexSet)
    (L : Liveness) (hinv : LiveInv f L) (L' : Liveness) (hb : BelowP L (LiveB f) (LiveA f))
    (hr : livenessWorklist f pending queued L hinv = .ok L') : BelowP L' (LiveB f) (LiveA f) := by
  fun_induction livenessWorklist f pending queued L hinv generalizing L'
  case case1 => cases hr; exact hb
  case case2 => cases hr
  all_goals
    rename_i ih
    exact ih L' (belowP_update f hb _ _ (by assumption)) hr

/-- **Computed liveness is inductive liveness.** -/
theorem analyzeLiveness_live {f : XFunction} {L : Liveness} (hr : analyzeLiveness f = .ok L) :
    BelowP L (LiveB f) (LiveA f) := by
  unfold analyzeLiveness at hr
  refine livenessWorklist_belowP f _ _ _ _ L (fun i v => ⟨fun hv => ?_, fun hv => ?_⟩) hr
  all_goals
    exfalso
    have hempty : (Array.replicate f.blocks.size ({} : IndexSet))[i]?.getD {} = {} := by
      rw [Array.getElem?_replicate]; split <;> rfl
    simp only [hempty] at hv
    exact absurd hv (by simp)

end CompCert4Lean.Allocator.Complete.LiveLeast
