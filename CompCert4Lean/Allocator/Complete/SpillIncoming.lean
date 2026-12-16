import CompCert4Lean.Allocator.Complete.SpillTraversal
import CompCert4Lean.Allocator.Complete.IncomingProof
import CompCert4Lean.Allocator.Complete.XTLFixed

set_option autoImplicit false

/-!
# A block's incoming equations are its predecessor's end equations

`spillTraversal` starts each block either from no equations or from the equations its unique
predecessor ended with. `insertSpills_incoming` records, for every block of a spill round's
result, the run `(s0, s1)` of `spillStep` that rewrote it (`Ran`), and states that `s0`'s
equations are `[]` or exactly the end equations of the recorded run of a predecessor `p`, the
block's only one. `SpillTraversal.insertSpills_runs` cannot express this, since its invariant
only sees the holds.
-/

namespace CompCert4Lean.Allocator.Complete.SpillIncoming

open CompCert4Lean.Allocator.Complete LivenessSound

/-- Block `j` of `blocks` is the run `r` of `spillStep` over the original block, with
at least the original variables at its start, and its end variables a prefix of `V`. -/
def RunIn (O : XFunction) (spilled : IndexSet) (maxAge : Nat) (blocks : Array XBlock)
    (V : Array Variable) (j : Nat) (r : SpillState × SpillState) : Prop :=
  ∃ b0 b, O.blocks[j]? = some b0 ∧ blocks[j]? = some b ∧ r.1.code = #[] ∧
    (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))).run r.1 = .ok ((), r.2) ∧
    b.instructions = r.2.code.toList ∧ O.variables.size ≤ r.1.variables.size ∧
    r.2.variables.size ≤ V.size ∧ r.1.variables.size ≤ r.2.variables.size ∧
    ∀ i < r.2.variables.size, V[i]? = r.2.variables[i]?

/-- Block `j`'s rewriting is the run `(s0, s1)`, whose end variables are a prefix of `F`'s. -/
def Ran (O F : XFunction) (spilled : IndexSet) (maxAge j : Nat) (r : SpillState × SpillState) :
    Prop :=
  ∃ b0 b, O.blocks[j]? = some b0 ∧ F.blocks[j]? = some b ∧ r.1.code = #[] ∧
    (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))).run r.1 = .ok ((), r.2) ∧
    b.instructions = r.2.code.toList ∧ O.variables.size ≤ r.1.variables.size ∧
    r.2.variables.size ≤ F.variables.size ∧ r.1.variables.size ≤ r.2.variables.size ∧
    ∀ i < r.2.variables.size, F.variables[i]? = r.2.variables[i]?

theorem ran_of_runIn {O F : XFunction} {spilled : IndexSet} {maxAge j : Nat}
    {r : SpillState × SpillState} (h : RunIn O spilled maxAge F.blocks F.variables j r) :
    Ran O F spilled maxAge j r := h

/-! ## Runs only add variables -/

theorem run_size_le (spilled : IndexSet) (maxAge : Nat) (b : Bool) (L : List XInstruction)
    (s0 s1 : SpillState) (h : (L.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    s0.variables.size ≤ s1.variables.size := by
  have hpr : IncomingProof.PR (fun _ => True) s0.variables.size (IncomingProof.VarsG fun _ => True)
      (L.forM (spillStep spilled maxAge b)) (fun _ => True) :=
    IncomingProof.pr_forM_mem L fun x _ => IncomingProof.pr_spillStep b <|
      IncomingProof.pr_spill_good (fun _ _ => trivial) spilled maxAge x (fun _ _ => trivial)
  exact (hpr s0 ⟨Nat.le_refl _, fun _ _ => trivial, fun _ _ _ _ => trivial⟩ () s1 h).1.1

/-- A run keeps its start variables as a prefix of its end variables. -/
theorem run_ext (spilled : IndexSet) (maxAge : Nat) (b : Bool) (L : List XInstruction)
    (s0 s1 : SpillState) (h : (L.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    XTLFixed.Ext s0.variables s1.variables := by
  have hp := XTLFixed.pres_forM (I := XTLFixed.SInv s0.variables) (spillStep spilled maxAge b)
    (fun x => XTLFixed.pres_spillStep (fun _ h => h)
      (XTLFixed.pres_spillInstruction s0.variables spilled maxAge x)) L
  unfold XTLFixed.Pres at hp
  exact hp s0 (XTLFixed.Ext.refl _) () s1 h

/-! ## The traversal -/

/-- The incoming equations `E` of block `j`: empty, or the end equations of the recorded run of
a visited predecessor, `j`'s only one. -/
def Link (O : XFunction) (visited : IndexSet) (rec : Nat → SpillState × SpillState) (j : Nat)
    (E : List Equation) : Prop :=
  E = [] ∨ (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
    visited.contains p = true ∧ E = (rec p).2.equations)

theorem link_mono {O : XFunction} {visited : IndexSet} {rec rec' : Nat → SpillState × SpillState}
    {j : Nat} {E : List Equation} (index : Nat)
    (hrec : ∀ p, visited.contains p = true → rec' p = rec p) (h : Link O visited rec j E) :
    Link O (visited.insert index) rec' j E := by
  rcases h with h | ⟨hs, p, bp, hbp, hj, hp, hE⟩
  · exact .inl h
  · exact .inr ⟨hs, p, bp, hbp, hj, by simp [hp], by rw [hrec p hp]; exact hE⟩

variable {O : XFunction} {spilled : IndexSet} {maxAge : Nat}

theorem runIn_mono {blocks blocks' : Array XBlock} {V V' : Array Variable} {j : Nat}
    {r : SpillState × SpillState}
    (hb : blocks'[j]? = blocks[j]?) (hV : XTLFixed.Ext V V') (h : RunIn O spilled maxAge blocks V j r) :
    RunIn O spilled maxAge blocks' V' j r := by
  obtain ⟨b0, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨b0, b, h1, hb.trans h2, h3, h4, h5, h6, Nat.le_trans h7 hV.1, h8,
    fun i hi => (hV.2.1 i (Nat.lt_of_lt_of_le hi h7)).trans (h9 i hi)⟩

/-- `spillTraversal_incoming` with an invariant `P` of incoming equations, true of `[]` and
carried by each block's run. -/
theorem spillTraversal_incomingP (P : List Equation → Prop) (hpred : PredWF O)
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations →
      (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run s0 = .ok ((), s1) →
      P s1.equations) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (rec : Nat → SpillState × SpillState) (blocks' : Array XBlock)
      (state' : SpillState) (visited' : IndexSet),
      blocks.size = O.blocks.size → O.variables.size ≤ state.variables.size →
      (∀ j, visited.contains j = true →
        RunIn O spilled maxAge blocks state.variables j (rec j) ∧
        Link O visited rec j (rec j).1.equations ∧ P (rec j).1.equations) →
      (∀ e ∈ pending, Link O visited rec e.1 e.2 ∧ P e.2) →
      spillTraversal O spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      ∃ rec' : Nat → SpillState × SpillState,
        blocks'.size = O.blocks.size ∧
        (∀ j, visited.contains j = true → visited'.contains j = true) ∧
        (∀ e ∈ pending, visited'.contains e.1 = true) ∧
        (∀ j, visited'.contains j = true →
          RunIn O spilled maxAge blocks' state'.variables j (rec' j) ∧
          Link O visited' rec' j (rec' j).1.equations ∧ P (rec' j).1.equations)
  | [], visited, blocks, state, rec, blocks', state', visited', hsize, _, hdone, _, h => by
      rw [spillTraversal] at h
      cases h
      exact ⟨rec, hsize, fun _ h => h, by simp, hdone⟩
  | (index, equations) :: pending, visited, blocks, state, rec, blocks', state', visited',
      hsize, hgrow, hdone, hpend, h => by
      rw [spillTraversal] at h
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte] at h
        obtain ⟨rec', h1, h2, h3, h4⟩ := spillTraversal_incomingP P hpred hP pending visited blocks
          state rec blocks' state' visited' hsize hgrow hdone
          (fun e he => hpend e (by simp [he])) h
        refine ⟨rec', h1, h2, ?_, h4⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact h2 _ hvisited
        · exact h3 e he
      · simp only [hvisited, Bool.false_eq_true, ↓reduceDIte] at h
        split at h
        · cases h
        rename_i block hblock
        obtain ⟨⟨u, s1⟩, hr, h⟩ := Colorability.except_bind_ok h
        cases u
        have hnew : visited.contains index = false := Bool.eq_false_iff.mpr hvisited
        let s0 : SpillState := { state with equations, code := #[] }
        let newb : XBlock := { block with instructions := s1.code.toList }
        let rec1 : Nat → SpillState × SpillState := fun k => if k = index then (s0, s1) else rec k
        have hrec : ∀ p, visited.contains p = true → rec1 p = rec p := by
          intro p hp
          have : p ≠ index := by rintro rfl; rw [hnew] at hp; cases hp
          simp [rec1, this]
        have hs01 : s0.variables.size ≤ s1.variables.size :=
          run_size_le spilled maxAge _ _ s0 s1 hr
        have he01 : XTLFixed.Ext s0.variables s1.variables := run_ext spilled maxAge _ _ s0 s1 hr
        have hP0 : P equations := (hpend (index, equations) (by simp)).2
        have hP1 : P s1.equations := hP index block hblock s0 s1 hgrow rfl hP0 hr
        have hlt : index < blocks.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.1 hblock).1
        have hdone' : ∀ j, (visited.insert index).contains j = true →
            RunIn O spilled maxAge (blocks.set! index newb) s1.variables j (rec1 j) ∧
            Link O (visited.insert index) rec1 j (rec1 j).1.equations ∧ P (rec1 j).1.equations := by
          intro j hj
          by_cases hji : j = index
          · subst hji
            have hr1 : rec1 j = (s0, s1) := by simp [rec1]
            rw [hr1]
            refine ⟨⟨block, newb, hblock, ?_, rfl, hr, rfl, hgrow, Nat.le_refl _, hs01, fun _ _ => rfl⟩,
              link_mono j hrec (hpend (j, equations) (by simp)).1, hP0⟩
            simp [Array.set!_eq_setIfInBounds, hlt]
          · have hjv : visited.contains j = true := by
              simpa [Measures.contains_insert, Ne.symm hji] using hj
            obtain ⟨hrun, hlink, hPj⟩ := hdone j hjv
            rw [hrec j hjv]
            refine ⟨runIn_mono ?_ he01 hrun, link_mono index hrec hlink, hPj⟩
            simp [Array.set!_eq_setIfInBounds, Ne.symm hji]
        have hpend' : ∀ e ∈ (block.successors.filterMap fun successor =>
              match O.blocks[successor]? with
              | some next => if next.predecessors.length == 1 then some (successor, s1.equations)
                  else none
              | none => none) ++ pending,
            Link O (visited.insert index) rec1 e.1 e.2 ∧ P e.2 := by
          intro e he
          rcases List.mem_append.1 he with he | he
          · obtain ⟨successor, hsucc, hs⟩ := List.mem_filterMap.1 he
            split at hs
            · rename_i nb hnb
              split at hs
              · rename_i hone
                cases hs
                refine ⟨.inr ⟨?_, index, block, hblock, hsucc, by simp,
                  by simp [rec1]⟩, hP1⟩
                unfold SpillTraversal.Single; simp [hnb, hone]
              · cases hs
            · cases hs
          · have := hpend e (by simp [he])
            exact ⟨link_mono index hrec this.1, this.2⟩
        obtain ⟨rec', h1, h2, h3, h4⟩ := spillTraversal_incomingP P hpred hP _ (visited.insert index)
          (blocks.set! index newb) s1 rec1 blocks' state' visited' (by simp [hsize])
          (Nat.le_trans hgrow hs01) hdone' hpend' h
        refine ⟨rec', h1, fun j hj => h2 j (by simp [hj]), ?_, h4⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact h2 _ (by simp)
        · exact h3 e (List.mem_append_right _ he)
termination_by pending visited => (Measures.unvisited visited O.blocks.size, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp ‹O.blocks[index]? = some _›).1
    · exact Bool.eq_false_iff.mpr ‹_›

theorem spillTraversal_incoming (hpred : PredWF O) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (rec : Nat → SpillState × SpillState) (blocks' : Array XBlock)
      (state' : SpillState) (visited' : IndexSet),
      blocks.size = O.blocks.size → O.variables.size ≤ state.variables.size →
      (∀ j, visited.contains j = true →
        RunIn O spilled maxAge blocks state.variables j (rec j) ∧
        Link O visited rec j (rec j).1.equations) →
      (∀ e ∈ pending, Link O visited rec e.1 e.2) →
      spillTraversal O spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      ∃ rec' : Nat → SpillState × SpillState,
        blocks'.size = O.blocks.size ∧
        (∀ j, visited.contains j = true → visited'.contains j = true) ∧
        (∀ e ∈ pending, visited'.contains e.1 = true) ∧
        (∀ j, visited'.contains j = true →
          RunIn O spilled maxAge blocks' state'.variables j (rec' j) ∧
          Link O visited' rec' j (rec' j).1.equations) := by
  intro pending visited blocks state rec blocks' state' visited' hsize hgrow hdone hpend h
  obtain ⟨rec', h1, h2, h3, h4⟩ := spillTraversal_incomingP (fun _ => True) hpred
    (fun _ _ _ _ _ _ _ _ _ => trivial) pending visited blocks state rec blocks' state' visited'
    hsize hgrow (fun j hj => ⟨(hdone j hj).1, (hdone j hj).2, trivial⟩)
    (fun e he => ⟨hpend e he, trivial⟩) h
  exact ⟨rec', h1, h2, h3, fun j hj => ⟨(h4 j hj).1, (h4 j hj).2.1⟩⟩

/-- `insertSpills_incoming` with an invariant `P` of incoming equations, for every block index
of the original. -/
theorem insertSpills_incomingP {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (P : List Equation → Prop) (hP0 : P [])
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations →
      (block.instructions.forM (spillStep spilled (SpillTraversal.roundAge round)
        (touchesOutside block))).run s0 = .ok ((), s1) → P s1.equations)
    (hpred : PredWF O) (h : insertSpills O spilled round = .ok (F, n)) :
    ∃ rec : Nat → SpillState × SpillState, F.blocks.size = O.blocks.size ∧
      ∀ j, j < O.blocks.size →
        Ran O F spilled (SpillTraversal.roundAge round) j (rec j) ∧
        ((rec j).1.equations = [] ∨
          (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
            (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations)) ∧
        P (rec j).1.equations := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  obtain ⟨rec, hsz, -, hall, hdone⟩ := spillTraversal_incomingP (spilled := spilled)
    (maxAge := SpillTraversal.roundAge round) P hpred hP
    (((O.entry :: (List.range O.blocks.size).filter fun index =>
        (O.blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) ++
        List.range O.blocks.size).map fun index => ((index, []) : Nat × List Equation))
    {} O.blocks { variables := O.variables } (fun _ => ({ variables := O.variables },
      { variables := O.variables })) blocks st visited rfl (Nat.le_refl _)
    (fun j hj => absurd hj (by simp)) (fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact ⟨.inl rfl, hP0⟩) (by simpa [SpillTraversal.roundAge] using h1)
  refine ⟨rec, hsz, fun j hj => ?_⟩
  have hv := hall (j, []) (List.mem_map.2 ⟨j, List.mem_append_right _ (List.mem_range.2 hj), rfl⟩)
  obtain ⟨hrun, hlink, hPj⟩ := hdone j hv
  refine ⟨ran_of_runIn hrun, ?_, hPj⟩
  rcases hlink with hl | ⟨hs, p, bp, hbp, hjp, hp, hE⟩
  · exact .inl hl
  · obtain ⟨_, b', _, hb', _⟩ := (hdone p hp).1
    exact .inr ⟨hs, p, bp, hbp, hjp, ⟨b', hb'⟩, hE⟩

/-- **A block's incoming equations are `[]` or its unique predecessor's end equations.** Every
block of a spill round's result is the recorded run `rec j` of `spillStep` over its
original block, and that run starts from no equations or from exactly the equations the recorded
run of a predecessor `p` (its only one) ended with. -/
theorem insertSpills_incoming {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (hpred : PredWF O) (h : insertSpills O spilled round = .ok (F, n)) :
    ∃ rec : Nat → SpillState × SpillState, ∀ j b, F.blocks[j]? = some b →
      Ran O F spilled (SpillTraversal.roundAge round) j (rec j) ∧
      ((rec j).1.equations = [] ∨
        (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
          (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations)) := by
  obtain ⟨rec, hsz, hall⟩ := insertSpills_incomingP (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ => trivial) hpred h
  refine ⟨rec, fun j b hb => ?_⟩
  have hj : j < O.blocks.size := by
    rw [← hsz]; exact (Array.getElem?_eq_some_iff.1 hb).1
  exact ⟨(hall j hj).1, (hall j hj).2.1⟩

end CompCert4Lean.Allocator.Complete.SpillIncoming
