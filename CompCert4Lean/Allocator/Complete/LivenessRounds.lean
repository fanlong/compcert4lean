import CompCert4Lean.Allocator.Complete.BudgetAnnotation

/-!
# Liveness through the spill rounds (completeness plan §5.3)

Dead-code elimination and spilling keep each block's source, successors and
predecessors (`SameCFG`), so `PredWF` holds in every round once it holds for
`buildXTL`'s output (checked by `predWFProblems`). Every round recomputes
liveness with `analyzeLiveness`, so the final round's liveness, which
`BudgetAnnotation` reads, is a post-fixpoint (`roundsTrace_liveness`,
`trace_liveness`).
-/

namespace CompCert4Lean.Allocator.Complete.LivenessSound

/-- The control-flow fields of a block. -/
def blockShape (b : XBlock) : Backend.RTL.node × List Nat × List Nat := (b.source, b.successors, b.predecessors)

/-- Two block arrays with the same control-flow graph. -/
def SameCFG (a b : Array XBlock) : Prop := ∀ i : Nat, (a[i]?).map blockShape = (b[i]?).map blockShape

theorem SameCFG.trans {a b c : Array XBlock} (h1 : SameCFG a b) (h2 : SameCFG b c) : SameCFG a c :=
  fun i => (h1 i).trans (h2 i)

theorem SameCFG.set (a : Array XBlock) (k : Nat) (b : XBlock) (hk : (a[k]?).map blockShape = some (blockShape b)) :
    SameCFG (a.setIfInBounds k b) a := by
  intro i
  rw [Array.getElem?_setIfInBounds]
  by_cases h : k = i
  · subst h
    by_cases hlt : k < a.size
    · simp only [hlt, if_true, Option.map_some]; exact hk.symm
    · simp [hlt]
  · simp [h]

theorem predWF_of_sameCFG {f g : XFunction} (h : SameCFG g.blocks f.blocks) (hf : PredWF f) :
    PredWF g := by
  intro j b hb s hs bs hbs
  have hj := h j; rw [hb] at hj
  cases hfj : f.blocks[j]? with
  | none => rw [hfj] at hj; cases hj
  | some fb =>
      rw [hfj] at hj
      have hjs := Option.some.inj hj
      have hs' : s ∈ fb.successors := by
        have := congrArg (fun x => x.2.1) hjs; simp only [blockShape] at this; rw [← this]; exact hs
      have hss := h s; rw [hbs] at hss
      cases hfs : f.blocks[s]? with
      | none => rw [hfs] at hss; cases hss
      | some fbs =>
          rw [hfs] at hss
          have := congrArg (fun x => x.2.2) (Option.some.inj hss)
          simp only [blockShape] at this
          rw [this]
          exact hf j fb hfj s hs' fbs hfs

theorem sameCFG_eliminateDeadCode (f : XFunction) (L : Liveness) :
    SameCFG (eliminateDeadCode f L).1.blocks f.blocks := by
  intro i
  rw [eliminateDeadCode_blocks]
  cases f.blocks[i]? <;> rfl

theorem filterMap_attach_eq {α β : Type} (l : List α) (g : α → Option β)
    (G : {x // x ∈ l} → Option β) (hG : ∀ x, G x = g x.1) : l.attach.filterMap G = l.filterMap g := by
  have : G = g ∘ Subtype.val := funext hG
  rw [this, ← List.filterMap_map, List.attach_map_subtype_val]

theorem sameCFG_spillTraversal (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) (r : Array XBlock × SpillState × IndexSet)
    (hb : SameCFG blocks original.blocks)
    (h : spillTraversal original spilled maxAge pending visited blocks state = .ok r) :
    SameCFG r.1 original.blocks := by
  fun_induction spillTraversal original spilled maxAge pending visited blocks state generalizing r
  · cases h; exact hb
  · rename_i ih; exact ih r hb h
  · cases h
  case case4 visited blocks st0 index eqs pend hv block hblock st ih =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hrun
      obtain ⟨_, st'⟩ := p
      dsimp only at h
      have ih' := ih st' r
      dsimp only at ih'
      rw [filterMap_attach_eq block.successors (fun successor =>
          match original.blocks[successor]? with
          | some next => if (next.predecessors.length == 1) = true then some (successor, st'.equations) else none
          | none => none) _ (fun x => by
            rcases x with ⟨x, _⟩; simp only [dite_eq_ite]; cases original.blocks[x]? <;> rfl)] at ih'
      exact ih' ((SameCFG.set _ _ _ (by
        have := hb index; rw [hblock] at this; rw [this]; rfl)).trans hb) h

theorem sameCFG_insertSpills (original : XFunction) (spilled : IndexSet) (round : Nat)
    (g : XFunction) (n : Nat) (h : insertSpills original spilled round = .ok (g, n)) :
    SameCFG g.blocks original.blocks := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    cases h
    exact sameCFG_spillTraversal _ _ _ _ _ _ _ _ (fun _ => rfl) hr

open BudgetAnnotation in
/-- Liveness stays a post-fixpoint through every spill round. -/
theorem roundsTrace_liveness (cfg : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (hpred : PredWF original) :
    ∀ (round : Nat) (spilled : IndexSet) (g : XFunction) (L : Liveness) (c : Coloring)
      (t : Backend.LTL.function),
      roundsTrace cfg context original round spilled = .ok (g, L, c, t) →
      SameCFG g.blocks original.blocks ∧ PostFixpoint g L
  | round, spilled, g, L, c, t, h => by
      rw [roundsTrace] at h
      simp only [bind, Except.bind] at h
      split at h <;> split at h
      all_goals first | (cases h; done) | skip
      all_goals
        rename_i r hr
        have hcfg : SameCFG r.1.blocks original.blocks := by
          first
            | (cases hr; exact fun _ => rfl)
            | exact sameCFG_insertSpills _ _ _ _ _ hr
        have hpf : PredWF r.1 := predWF_of_sameCFG hcfg hpred
        split at h
        · cases h
        rename_i liveness hlive
        split at h
        · cases h
        split at h
        · cases h
        split at h
        · split at h
          · cases h
          cases h
          exact ⟨hcfg, analyzeLiveness_post _ hpf _ hlive⟩
        · split at h
          · split at h
            · cases h
            · rename_i hthrow; cases hthrow
          · split at h
            · exact roundsTrace_liveness cfg context original hpred _ _ g L c t h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

open BudgetAnnotation in
/-- The final round's liveness, which the annotation reads, is a post-fixpoint,
given that `buildXTL` mirrors successors in predecessors. -/
theorem trace_liveness (cfg : Config.CompilerConfig) (context : AllocationContext)
    (source : Backend.RTL.function) (t : Trace) (ht : allocateTrace cfg context source = .ok t)
    (hpred : PredWF t.initial) :
    PostFixpoint t.initial t.initialLiveness ∧ PostFixpoint t.function t.liveness ∧
      SameCFG t.function.blocks t.initial.blocks := by
  unfold allocateTrace at ht
  simp only [bind, Except.bind] at ht
  split at ht
  all_goals first | (cases ht; done) | skip
  split at ht
  all_goals first | (cases ht; done) | skip
  iterate 2 (split at ht; · cases ht)
  rename_i initial _
  split at ht; · cases ht
  rename_i L0 hL0
  split at ht; · cases ht
  rename_i res hres
  cases ht
  have hpred0 : PredWF (eliminateDeadCode initial L0).1 :=
    predWF_of_sameCFG (sameCFG_eliminateDeadCode _ _) hpred
  obtain ⟨hcfg, hpost⟩ := roundsTrace_liveness cfg context _ hpred0 0 ∅ res.1 res.2.1 res.2.2.1
    res.2.2.2 hres
  exact ⟨analyzeLiveness_post _ hpred _ hL0, hpost,
    hcfg.trans (sameCFG_eliminateDeadCode _ _)⟩

end CompCert4Lean.Allocator.Complete.LivenessSound
