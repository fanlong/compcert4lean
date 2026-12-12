import CompCert4Lean.Allocator.SpillIncoming
import CompCert4Lean.Allocator.CoreFactsProof
import CompCert4Lean.Allocator.LiveLeast
import CompCert4Lean.Allocator.SpillLiveness

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# `CoreFactsProof.LiveDest`: kept destinations are live in the final round

Plan:
1. `liveB_post`: the inductive liveness `LiveLeast.LiveB` is below every post-fixpoint.
2. Round 0 (`gap`): what is live in the initial function at a non-entry block is live in its
   dead-code-eliminated form `D`. The only instruction elimination shrinks is a parallel move,
   and outside the entry block every parallel move feeds a call that reads its destinations.
3. Spill rounds (`transfer`): what is `LiveB` in `D` is live in the final function `F`, if
   unspilled, or for a spilled value, the value or a temporary of one of its equations is.
   Equations reach a block only from its unique predecessor (`insertSpills_incomingN`).
4. The core: a spilled destination is renamed to a temporary the next instruction spills
   (which reads it); an unspilled one is live by 2 and 3.
-/

namespace CompCert4Lean.Allocator.LiveDestProof

open CompCert4Lean.Allocator LivenessSound SpillIncoming

/-! ## Incoming equations with a size-aware invariant -/

variable {O : XFunction} {spilled : IndexSet} {maxAge : Nat}

/-- `spillTraversal_incoming` with an invariant `P` of incoming equations, true of `[]` and
carried by each block's run. -/
theorem spillTraversal_incomingN (P : List Equation → Nat → Prop)
    (hmono : ∀ E n m, P E n → n ≤ m → P E m) (hpred : PredWF O)
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations s0.variables.size →
      (block.instructions.forM (spillInstruction spilled maxAge)).run s0 = .ok ((), s1) →
      P s1.equations s1.variables.size) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (rec : Nat → SpillState × SpillState) (blocks' : Array XBlock)
      (state' : SpillState) (visited' : IndexSet),
      blocks.size = O.blocks.size → O.variables.size ≤ state.variables.size →
      (∀ j, visited.contains j = true →
        RunIn O spilled maxAge blocks state.variables.size j (rec j) ∧
        Link O visited rec j (rec j).1.equations ∧ P (rec j).1.equations (rec j).1.variables.size) →
      (∀ e ∈ pending, Link O visited rec e.1 e.2 ∧ P e.2 state.variables.size) →
      spillTraversal O spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      ∃ rec' : Nat → SpillState × SpillState,
        blocks'.size = O.blocks.size ∧
        (∀ j, visited.contains j = true → visited'.contains j = true) ∧
        (∀ e ∈ pending, visited'.contains e.1 = true) ∧
        (∀ j, visited'.contains j = true →
          RunIn O spilled maxAge blocks' state'.variables.size j (rec' j) ∧
          Link O visited' rec' j (rec' j).1.equations ∧ P (rec' j).1.equations (rec' j).1.variables.size)
  | [], visited, blocks, state, rec, blocks', state', visited', hsize, _, hdone, _, h => by
      rw [spillTraversal] at h
      cases h
      exact ⟨rec, hsize, fun _ h => h, by simp, hdone⟩
  | (index, equations) :: pending, visited, blocks, state, rec, blocks', state', visited',
      hsize, hgrow, hdone, hpend, h => by
      rw [spillTraversal] at h
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte] at h
        obtain ⟨rec', h1, h2, h3, h4⟩ := spillTraversal_incomingN P hmono hpred hP pending visited blocks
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
          run_size_le spilled maxAge _ s0 s1 hr
        have hP0 : P equations state.variables.size := (hpend (index, equations) (by simp)).2
        have hP1 : P s1.equations s1.variables.size := hP index block hblock s0 s1 hgrow rfl hP0 hr
        have hlt : index < blocks.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.1 hblock).1
        have hdone' : ∀ j, (visited.insert index).contains j = true →
            RunIn O spilled maxAge (blocks.set! index newb) s1.variables.size j (rec1 j) ∧
            Link O (visited.insert index) rec1 j (rec1 j).1.equations ∧
              P (rec1 j).1.equations (rec1 j).1.variables.size := by
          intro j hj
          by_cases hji : j = index
          · subst hji
            have hr1 : rec1 j = (s0, s1) := by simp [rec1]
            rw [hr1]
            refine ⟨⟨block, newb, hblock, ?_, rfl, hr, rfl, hgrow, Nat.le_refl _, hs01⟩,
              link_mono j hrec (hpend (j, equations) (by simp)).1, hP0⟩
            simp [Array.set!_eq_setIfInBounds, hlt]
          · have hjv : visited.contains j = true := by
              simpa [Measures.contains_insert, Ne.symm hji] using hj
            obtain ⟨hrun, hlink, hPj⟩ := hdone j hjv
            rw [hrec j hjv]
            refine ⟨runIn_mono ?_ hs01 hrun, link_mono index hrec hlink, hPj⟩
            simp [Array.set!_eq_setIfInBounds, Ne.symm hji]
        have hpend' : ∀ e ∈ (block.successors.filterMap fun successor =>
              match O.blocks[successor]? with
              | some next => if next.predecessors.length == 1 then some (successor, s1.equations)
                  else none
              | none => none) ++ pending,
            Link O (visited.insert index) rec1 e.1 e.2 ∧ P e.2 s1.variables.size := by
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
            exact ⟨link_mono index hrec this.1, hmono _ _ _ this.2 hs01⟩
        obtain ⟨rec', h1, h2, h3, h4⟩ := spillTraversal_incomingN P hmono hpred hP _ (visited.insert index)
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


/-- `insertSpills_incoming` with an invariant `P` of incoming equations, for every block index
of the original. -/
theorem insertSpills_incomingN {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (P : List Equation → Nat → Prop) (hmono : ∀ E n m, P E n → n ≤ m → P E m)
    (hP0 : ∀ n, P [] n)
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations s0.variables.size →
      (block.instructions.forM (spillInstruction spilled (SpillTraversal.roundAge round))).run s0 =
        .ok ((), s1) → P s1.equations s1.variables.size)
    (hpred : PredWF O) (h : insertSpills O spilled round = .ok (F, n)) :
    ∃ rec : Nat → SpillState × SpillState, F.blocks.size = O.blocks.size ∧
      ∀ j, j < O.blocks.size →
        Ran O F spilled (SpillTraversal.roundAge round) j (rec j) ∧
        ((rec j).1.equations = [] ∨
          (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
            (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations)) ∧
        P (rec j).1.equations (rec j).1.variables.size := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  obtain ⟨rec, hsz, -, hall, hdone⟩ := spillTraversal_incomingN (spilled := spilled)
    (maxAge := SpillTraversal.roundAge round) P hmono hpred hP
    (((O.entry :: (List.range O.blocks.size).filter fun index =>
        (O.blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) ++
        List.range O.blocks.size).map fun index => ((index, []) : Nat × List Equation))
    {} O.blocks { variables := O.variables } (fun _ => ({ variables := O.variables },
      { variables := O.variables })) blocks st visited rfl (Nat.le_refl _)
    (fun j hj => absurd hj (by simp)) (fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact ⟨.inl rfl, hP0 _⟩) (by simpa [SpillTraversal.roundAge] using h1)
  refine ⟨rec, hsz, fun j hj => ?_⟩
  have hv := hall (j, []) (List.mem_map.2 ⟨j, List.mem_append_right _ (List.mem_range.2 hj), rfl⟩)
  obtain ⟨hrun, hlink, hPj⟩ := hdone j hv
  refine ⟨ran_of_runIn hrun, ?_, hPj⟩
  rcases hlink with hl | ⟨hs, p, bp, hbp, hjp, hp, hE⟩
  · exact .inl hl
  · obtain ⟨_, b', _, hb', _⟩ := (hdone p hp).1
    exact .inr ⟨hs, p, bp, hbp, hjp, ⟨b', hb'⟩, hE⟩


/-! ## Inductive liveness is below every post-fixpoint -/

open LiveLeast in
theorem liveB_post {f : XFunction} {L : Liveness} (hpf : PostFixpoint f L) {i v : Nat}
    (h : LiveB f i v) : v ∈ L.before[i]?.getD {} := by
  induction h with
  | step i b hb S succ hsucc _ v hv ih =>
      have hS : Sub S (L.after[i]?.getD {}) := fun w hw =>
        (hpf i b hb).1 (succ w) (hsucc w hw) w (ih w hw)
      exact (hpf i b hb).2 v (foldr_liveBefore_mono f b.instructions hS v hv)

open LiveLeast in
/-- Inductive liveness only names variables some instruction uses. -/
theorem liveB_lt {f : XFunction} (hwf : XWellFormed f) {i v : Nat} (h : LiveB f i v) :
    v < f.variables.size := by
  induction h with
  | step i b hb S succ hsucc _ v hv ih =>
      have hmem : b ∈ f.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
      have key : ∀ (xs : List XInstruction), (∀ x ∈ xs, InstrWF f.variables.size x) →
          ∀ v ∈ xs.foldr (liveBefore f) S, v < f.variables.size := by
        intro xs
        induction xs with
        | nil => exact fun _ v hv => ih v hv
        | cons x xs ihx =>
            intro hx v hv
            rcases liveBefore_contains f x _ v (contains_iff.2 hv) with h | h
            · exact ihx (fun y hy => hx y (List.mem_cons_of_mem _ hy)) v (contains_iff.1 h)
            · exact (hx x List.mem_cons_self).1 v (TraceConflicts.uses_instrVars h)
      exact key b.instructions ((hwf.2 b hmem).2) v hv

/-! ## Liveness through rewritten code -/

/-- `v` is live in `L`, or `v` is spilled and an equation's temporary for it is. -/
def Good (sp : IndexSet) (E : List Equation) (L : IndexSet) (v : Nat) : Prop :=
  v ∈ L ∨ (sp.contains v = true ∧ ∃ e ∈ E, e.value = v ∧ e.temporary ∈ L)

theorem Good.mono {sp : IndexSet} {E E' : List Equation} {L L' : IndexSet} {v : Nat}
    (hE : ∀ e ∈ E, ∃ e' ∈ E', e'.value = e.value ∧ e'.temporary = e.temporary) (hL : Sub L L')
    (h : Good sp E L v) : Good sp E' L' v := by
  rcases h with h | ⟨hs, e, he, hv, ht⟩
  · exact .inl (hL v h)
  · obtain ⟨e', he', h1, h2⟩ := hE e he
    exact .inr ⟨hs, e', he', h1.trans hv, h2 ▸ hL _ ht⟩

/-- The live set before code `c`. -/
abbrev LB (g : XFunction) (c : List XInstruction) (L : IndexSet) : IndexSet := c.foldr (liveBefore g) L

theorem lb_append (g : XFunction) (c d : List XInstruction) (L : IndexSet) :
    LB g (c ++ d) L = LB g c (LB g d L) := List.foldr_append

/-- An instruction keeps what it does not kill. -/
theorem liveBefore_keep (g : XFunction) (y : XInstruction) {L : IndexSet} {w : Nat} (hw : w ∈ L)
    (hk : ¬ SpillLiveness.LKill y w) : w ∈ liveBefore g y L := by
  cases y with
  | move s d | reload s d | spill s d =>
      simp only [SpillLiveness.LKill] at hk
      simp only [liveBefore]
      split
      · exact mem_insert'.2 (.inr (mem_erase'.2 ⟨hk, hw⟩))
      · exact hw
  | op _ args d | load _ _ args d =>
      simp only [SpillLiveness.LKill] at hk
      simp only [liveBefore]
      split
      · exact (mem_addUses _ _ _).2 (.inl (mem_erase'.2 ⟨hk, hw⟩))
      · exact hw
  | parmove ss ds _ _ =>
      simp only [SpillLiveness.LKill] at hk
      exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hw, hk⟩))
  | store _ _ args s => exact (mem_addUses _ _ _).2 (.inl (mem_insert'.2 (.inr hw)))
  | call _ tgt args rs =>
      simp only [SpillLiveness.LKill] at hk
      exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hw, hk⟩))
  | tailcall | ret => exact absurd trivial hk
  | builtin ef args res =>
      simp only [SpillLiveness.LKill] at hk
      cases ef <;> simp only [liveBefore] <;>
        first
        | exact (mem_setRemove _ _ _).2 ⟨hw, hk⟩
        | exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hw, hk⟩))
  | branch | cond | jumptable =>
      simp only [liveBefore]
      first
      | exact hw
      | exact (mem_addUses _ _ _).2 (.inl hw)
      | exact mem_insert'.2 (.inr hw)

theorem lb_keep (g : XFunction) : ∀ (c : List XInstruction) {L : IndexSet} {w : Nat}, w ∈ L →
    (∀ y ∈ c, ¬ SpillLiveness.LKill y w) → w ∈ LB g c L
  | [], _, _, hw, _ => hw
  | y :: c, _, _, hw, hk => liveBefore_keep g y (lb_keep g c hw fun z hz => hk z (List.mem_cons_of_mem _ hz))
      (hk y List.mem_cons_self)

theorem lb_mono (g : XFunction) (c : List XInstruction) {L L' : IndexSet} (h : Sub L L') :
    Sub (LB g c L) (LB g c L') := foldr_liveBefore_mono g c h

/-! ## Trimming keeps equations -/

theorem mem_trim : ∀ (n a : Nat) (E : List Equation), ∀ e ∈ trimEquations n a E,
    ∃ e' ∈ E, e'.value = e.value ∧ e'.temporary = e.temporary
  | 0, _, _, e, he => by simp [trimEquations] at he
  | _ + 1, _, [], e, he => by simp [trimEquations] at he
  | n + 1, a, x :: E, e, he => by
      simp only [trimEquations] at he
      split at he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨x, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨e', h1, h2⟩ := mem_trim n a E e he
          exact ⟨e', List.mem_cons_of_mem _ h1, h2⟩
      · cases he

end CompCert4Lean.Allocator.LiveDestProof
