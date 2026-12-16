import CompCert4Lean.Allocator.Complete.AnnotationEdges
import CompCert4Lean.Allocator.Complete.ColorabilityProof

set_option autoImplicit false

/-!
# The spill traversal and a holds traversal of its result, together

`spillTraversal` visits the blocks of the original function, threading reload equations into
single-predecessor successors. `BudgetAnnotation.holdsTraversal`, run on the *rewritten* blocks
with any instruction step and block-end step, visits the same blocks in the same order and threads
its holds the same way. `insertSpills_runs`: for a block-level invariant `I` between the equations a block starts
with and the holds it starts with (true of no equations, and carried by each block's rewriting
from its start to its end), every rewritten block is the run of `spillStep` over its
original instructions from equations that are empty or satisfy `I` against the holds traversal's
start of that block. `S` is any invariant of the spill state the runs keep, and `R` any reflexive,
transitive relation each run and each block's reset advance along; every block's run ends
`R`-related to the final state, whose variables are the result's.
-/

namespace CompCert4Lean.Allocator.Complete.SpillTraversal

open CompCert4Lean.Allocator.Complete BudgetAnnotation AnnotationEdges LivenessSound

variable (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
  (step : Holds → XInstruction → Holds) (close : XBlock → Holds → Holds)
  (I : Nat → List Equation → Holds → Array Variable → Prop) (S : SpillState → Prop)
  (R : SpillState → SpillState → Prop)

/-- Block `j` has one predecessor (in `original`). -/
def Single (j : Nat) : Prop :=
  (original.blocks[j]?.map (·.predecessors.length == 1)).getD false = true

/-- The rewritten blocks have the original blocks' size, successors and predecessors. -/
def Skeleton (blocks : Array XBlock) : Prop :=
  blocks.size = original.blocks.size ∧ ∀ (j : Nat) (b : XBlock), blocks[j]? = some b → ∃ b0 : XBlock,
    original.blocks[j]? = some b0 ∧ b.successors = b0.successors ∧ b.predecessors = b0.predecessors

/-- The incoming equations of a block, against its start holds and a variable table: empty, or
satisfying `I` and passed on by a visited predecessor. -/
def Incoming (visited : IndexSet) (start : Array Holds) (j : Nat) (E : List Equation)
    (vs : Array Variable) : Prop :=
  E = [] ∨ (I j E (start[j]?.getD {}) vs ∧ Single original j ∧
    ∃ p bp, original.blocks[p]? = some bp ∧ j ∈ bp.successors ∧ visited.contains p = true)

/-- Block `j` of `blocks` is the rewriting of the original block from incoming equations, ending
in a state `R`-related to `fin`. -/
def Done (visited : IndexSet) (blocks : Array XBlock) (start : Array Holds) (j : Nat)
    (fin : SpillState) : Prop :=
  ∃ (b0 b : XBlock) (E : List Equation) (s0 s1 : SpillState), original.blocks[j]? = some b0 ∧ blocks[j]? = some b ∧ S s0 ∧
    s0.code = #[] ∧ s0.equations = E ∧
    (b0.instructions.forM (spillStep spilled maxAge (touchesOutside b0))).run s0 = .ok ((), s1) ∧
    b.instructions = s1.code.toList ∧ Incoming original I visited start j E s0.variables ∧ R s1 fin

variable {original spilled maxAge step close I S R}

theorem incoming_vars {visited : IndexSet} {start : Array Holds} {j : Nat} {E : List Equation}
    {vs vs' : Array Variable} (hI : ∀ H, I j E H vs → I j E H vs')
    (h : Incoming original I visited start j E vs) : Incoming original I visited start j E vs' :=
  h.imp_right fun h => ⟨hI _ h.1, h.2⟩

theorem incoming_mono {visited : IndexSet} {start start' : Array Holds} {j : Nat} {E : List Equation}
    {vs : Array Variable}
    (hpred : PredWF original) {index : Nat} {block : XBlock}
    (hblock : original.blocks[index]? = some block) (hnew : visited.contains index = false)
    (out : Holds) (hsize : start.size = original.blocks.size)
    (hst : start' = pushSingles original.blocks out block.successors start)
    (h : Incoming original I visited start j E vs) :
    Incoming original I (visited.insert index) start' j E vs := by
  rcases h with h | ⟨hI, hs, p, bp, hbp, hj, hp⟩
  · exact .inl h
  refine .inr ⟨?_, hs, p, bp, hbp, hj, by simp [Measures.contains_insert, hp]⟩
  have hget := (pushSingles_get original.blocks out block.successors start).2 j
  rw [← hst] at hget
  rw [hget]
  have : ¬ (j ∈ block.successors ∧
      (original.blocks[j]?.map (·.predecessors.length == 1)).getD false = true ∧ j < start.size) := by
    rintro ⟨hj', _, _⟩
    unfold Single at hs
    cases hb : original.blocks[j]? with
    | none => rw [hb] at hs; simp at hs
    | some bj =>
        rw [hb] at hs
        simp at hs
        have h1 := hpred p bp hbp j hj bj hb
        have h2 := hpred index block hblock j hj' bj hb
        obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 hs
        rw [hq] at h1 h2
        simp at h1 h2
        subst h1; subst h2
        rw [hp] at hnew; cases hnew
  rw [if_neg this]; exact hI

theorem skeleton_set {blocks : Array XBlock} (hs : Skeleton original blocks) {index : Nat}
    {block : XBlock} (hblock : original.blocks[index]? = some block) (code : List XInstruction) :
    Skeleton original (blocks.set! index { block with instructions := code }) := by
  refine ⟨by simp [hs.1], fun j b hb => ?_⟩
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hb
  by_cases hj : index = j
  · subst hj
    by_cases hlt : index < blocks.size
    · simp only [hlt, ite_true, Option.some.injEq] at hb
      subst hb; exact ⟨block, hblock, rfl, rfl⟩
    · simp [hlt] at hb
  · simp only [hj, ite_false] at hb
    exact hs.2 j b hb

theorem filter_eq_filterMap' {α β : Type} (p : α → Bool) (g : α → Option (α × β))
    (h : ∀ x, (g x).map Prod.fst = if p x then some x else none) :
    ∀ l : List α, l.filter p = (l.filterMap g).map Prod.fst
  | [] => rfl
  | x :: l => by
      have hx := h x
      have ih := filter_eq_filterMap' p g h l
      cases hg : g x <;> cases hp : p x <;> simp_all [List.filter_cons, List.filterMap_cons]

/-- The coupled traversal. -/
theorem spillTraversal_runs (hpred : PredWF original) (hI0 : ∀ j H vs, I j [] H vs)
    (hS : ∀ (s : SpillState) (E : List Equation), S s → S { s with equations := E, code := #[] })
    (hRrefl : ∀ s, R s s) (hRtrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    (hR0 : ∀ (s : SpillState) (E : List Equation), R s { s with equations := E, code := #[] })
    (hImono : ∀ (j : Nat) (s s' : SpillState) (E : List Equation) (H : Holds), R s s' →
      I j E H s.variables → I j E H s'.variables)
    (hrun : ∀ (index : Nat) (block : XBlock), original.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState) (H : Holds),
      S s0 → s0.code = #[] → I index s0.equations H s0.variables →
      (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run s0 = Except.ok ((), s1) →
      S s1 ∧ R s0 s1 ∧ ∀ j ∈ block.successors, Single original j → I j s1.equations
        (close { block with instructions := s1.code.toList } (s1.code.toList.foldl step H))
        s1.variables) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (start finish : Array Holds) (blocks' : Array XBlock)
      (state' : SpillState) (visited' : IndexSet),
      S state → Skeleton original blocks → start.size = original.blocks.size →
      (∀ j, visited.contains j = true →
        Done original spilled maxAge I S R visited blocks start j state) →
      (∀ e ∈ pending, Incoming original I visited start e.1 e.2 state.variables) →
      spillTraversal original spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      Skeleton original blocks' ∧
      (∀ j, visited.contains j = true → blocks'[j]? = blocks[j]?) ∧
      (∀ j, visited.contains j = true → visited'.contains j = true) ∧
      (∀ e ∈ pending, visited'.contains e.1 = true) ∧
      (∀ j, visited'.contains j = true → Done original spilled maxAge I S R visited' blocks'
        (holdsTraversal blocks' step close (pending.map Prod.fst) visited start finish).1 j state') ∧
      S state'
  | [], visited, blocks, state, start, finish, blocks', state', visited', hSs, hsk, _, hdone, _, h => by
      rw [spillTraversal] at h
      cases h
      exact ⟨hsk, fun _ _ => rfl, fun _ h => h, by simp, fun j hj => by
        simpa [holdsTraversal] using hdone j hj, hSs⟩
  | (index, equations) :: pending, visited, blocks, state, start, finish, blocks', state', visited',
      hSs, hsk, hsize, hdone, hpend, h => by
      rw [spillTraversal] at h
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte] at h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spillTraversal_runs hpred hI0 hS hRrefl hRtrans hR0 hImono hrun pending visited blocks
          state start finish blocks' state' visited' hSs hsk hsize hdone
          (fun e he => hpend e (by simp [he])) h
        refine ⟨h1, h2, h3, ?_, ?_, h6⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact h3 _ hvisited
          · exact h4 e he
        · intro j hj
          have := h5 j hj
          simpa [holdsTraversal, hvisited] using this
      · simp only [hvisited, Bool.false_eq_true, ↓reduceDIte] at h
        split at h
        · cases h
        rename_i block hblock
        obtain ⟨⟨u, s1⟩, hr, h⟩ := Colorability.except_bind_ok h
        cases u
        have hnew : visited.contains index = false := Bool.eq_false_iff.mpr hvisited
        let s0 : SpillState := { state with equations, code := #[] }
        have hS0 : S s0 := hS state equations hSs
        have hinc := hpend (index, equations) (by simp)
        have hI : I index equations (start[index]?.getD {}) s0.variables := by
          rcases hinc with h | h
          · subst h; exact hI0 _ _ _
          · exact h.1
        obtain ⟨hS1, hR1, hI1⟩ := hrun index block hblock s0 s1 _ hS0 rfl hI hr
        let newb : XBlock := { block with instructions := s1.code.toList }
        let out := close newb (s1.code.toList.foldl step (start[index]?.getD {}))
        let start' := pushSingles original.blocks out block.successors start
        have hsize' : start'.size = original.blocks.size :=
          ((pushSingles_get original.blocks out block.successors start).1).trans hsize
        have hdone' : ∀ j, (visited.insert index).contains j = true →
            Done original spilled maxAge I S R (visited.insert index) (blocks.set! index newb) start' j
              s1 := by
          intro j hj
          by_cases hji : j = index
          · subst hji
            refine ⟨block, newb, equations, s0, s1, hblock, ?_, hS0, rfl, rfl, hr, rfl,
              incoming_mono hpred hblock hnew out hsize rfl hinc, hRrefl s1⟩
            simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
            have : j < blocks.size := by rw [hsk.1]; exact (Array.getElem?_eq_some_iff.1 hblock).1
            simp [this]
          · have hjv : visited.contains j = true := by
              simpa [Measures.contains_insert, Ne.symm hji] using hj
            obtain ⟨b0, b, E, t0, t1, hb0, hb, ht0, htc, hte, htr, hti, hinc', hRt⟩ := hdone j hjv
            refine ⟨b0, b, E, t0, t1, hb0, ?_, ht0, htc, hte, htr, hti,
              incoming_mono hpred hblock hnew out hsize rfl hinc',
              hRtrans _ _ _ (hRtrans _ _ _ hRt (hR0 state equations)) hR1⟩
            simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm hji,
              ite_false]
            exact hb
        have hpend' : ∀ e ∈ (block.successors.filterMap fun successor =>
              match original.blocks[successor]? with
              | some next => if next.predecessors.length == 1 then some (successor, s1.equations)
                  else none
              | none => none) ++ pending,
            Incoming original I (visited.insert index) start' e.1 e.2 s1.variables := by
          intro e he
          rcases List.mem_append.1 he with he | he
          · obtain ⟨successor, hsucc, hs⟩ := List.mem_filterMap.1 he
            split at hs
            · rename_i nb hnb
              split at hs
              · rename_i hone
                cases hs
                refine .inr ⟨?_, ?_, index, block, hblock, hsucc, by simp [Measures.contains_insert]⟩
                · have hget := (pushSingles_get original.blocks out block.successors start).2 successor
                  have hlt : successor < start.size := by
                    rw [hsize]; exact (Array.getElem?_eq_some_iff.1 hnb).1
                  have hsg : (original.blocks[successor]?.map (·.predecessors.length == 1)).getD false
                      = true := by simp [hnb, hone]
                  show I successor s1.equations (start'[successor]?.getD {}) s1.variables
                  rw [hget, if_pos ⟨hsucc, hsg, hlt⟩]
                  exact hI1 successor hsucc (by unfold Single; simp [hnb, hone])
                · unfold Single; simp [hnb, hone]
              · cases hs
            · cases hs
          · exact incoming_vars (fun H => hImono e.1 state s1 e.2 H
              (hRtrans _ _ _ (hR0 state equations) hR1))
              (incoming_mono hpred hblock hnew out hsize rfl (hpend e (by simp [he])))
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spillTraversal_runs hpred hI0 hS hRrefl hRtrans hR0 hImono hrun _ (visited.insert index)
          (blocks.set! index newb) s1 start' (finish.set! index out) blocks' state' visited' hS1
          (skeleton_set hsk hblock _) hsize' hdone' hpend' h
        refine ⟨h1, fun j hj => ?_, fun j hj => h3 j (by simp [Measures.contains_insert, hj]), ?_, ?_,
          h6⟩
        · rw [h2 j (by simp [Measures.contains_insert, hj])]
          have hji : j ≠ index := by rintro rfl; exact hvisited hj
          simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Ne.symm hji]
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact h3 _ (by simp [Measures.contains_insert])
          · exact h4 e (List.mem_append_right _ he)
        · intro j hj
          have hb' : blocks'[index]? = some newb := by
            rw [h2 index (by simp [Measures.contains_insert])]
            simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
            have : index < blocks.size := by rw [hsk.1]; exact (Array.getElem?_eq_some_iff.1 hblock).1
            simp [this]
          have hsingle : singleSuccessors blocks' newb =
              (block.successors.filterMap fun successor =>
                match original.blocks[successor]? with
                | some next => if next.predecessors.length == 1 then some (successor, s1.equations)
                    else none
                | none => none).map Prod.fst := by
            unfold singleSuccessors
            show block.successors.filter _ = _
            refine filter_eq_filterMap' _ _ (fun successor => ?_) _
            have hsk' := h1
            cases hn : original.blocks[successor]? with
            | none =>
                have : blocks'[successor]? = none := by
                  cases hb : blocks'[successor]? with
                  | none => rfl
                  | some b =>
                      obtain ⟨b0, hb0, _⟩ := hsk'.2 successor b hb
                      rw [hn] at hb0; cases hb0
                simp [this]
            | some nb =>
                cases hb : blocks'[successor]? with
                | none =>
                    have : successor < blocks'.size := by
                      rw [hsk'.1]; exact (Array.getElem?_eq_some_iff.1 hn).1
                    rw [Array.getElem?_eq_getElem this] at hb; cases hb
                | some b =>
                    obtain ⟨b0, hb0, _, hp⟩ := hsk'.2 successor b hb
                    rw [hn] at hb0; cases hb0
                    by_cases hone : nb.predecessors.length = 1 <;> simp [hp, hone]
          have := h5 j hj
          have hunfold : holdsTraversal blocks' step close (index :: pending.map Prod.fst) visited start finish
              = holdsTraversal blocks' step close (singleSuccessors blocks' newb ++ pending.map Prod.fst)
                  (visited.insert index) (pushSingles blocks' (blockHolds step close newb (start[index]?.getD {}))
                    newb.successors start)
                  (finish.set! index (blockHolds step close newb (start[index]?.getD {}))) := by
            rw [holdsTraversal]
            simp only [hvisited, Bool.false_eq_true, ↓reduceDIte]
            split
            · next hn => rw [hb'] at hn; cases hn
            · next b hb =>
              rw [hb'] at hb; cases hb; rfl
          have hpush : pushSingles blocks' out block.successors start =
              pushSingles original.blocks out block.successors start := by
            unfold pushSingles
            congr 1
            funext st successor
            have e : (blocks'[successor]?.map (·.predecessors.length == 1)).getD false =
                (original.blocks[successor]?.map (·.predecessors.length == 1)).getD false := by
              cases hb : blocks'[successor]? with
              | none =>
                  cases hn : original.blocks[successor]? with
                  | none => rfl
                  | some _ =>
                      have : successor < blocks'.size := by
                        rw [h1.1]; exact (Array.getElem?_eq_some_iff.1 hn).1
                      rw [Array.getElem?_eq_getElem this] at hb; cases hb
              | some b =>
                  obtain ⟨b0, hb0, _, hp⟩ := h1.2 successor b hb
                  simp [hb0, hp]
            rw [e]
          rw [List.map_cons, hunfold, hsingle]
          rw [List.map_append] at this
          show Done original spilled maxAge I S R visited' blocks'
            (holdsTraversal blocks' step close _ (visited.insert index)
              (pushSingles blocks' out block.successors start) (finish.set! index out)).1 j state'
          rw [hpush]
          exact this
termination_by pending visited => (Measures.unvisited visited original.blocks.size, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp ‹original.blocks[index]? = some _›).1
    · exact Bool.eq_false_iff.mpr ‹_›

/-- The age bound `insertSpills` uses in round `round`. -/
def roundAge (round : Nat) : Nat := if round <= 10 then 3 else if round <= 20 then 1 else 0

/-- **Every block of a spill round is a rewriting from equations the holds traversal agrees
with** (block-indexed invariant: `I j` is what block `j`'s incoming equations satisfy, and each
block's run must give it for each single-predecessor successor). The holds traversal is the one `holdsAtBlocks` runs, with any step, on the rewritten
function. -/
theorem insertSpills_runsIx {spilled : IndexSet} {step : Holds → XInstruction → Holds}
    {close : XBlock → Holds → Holds}
    {I : Nat → List Equation → Holds → Array Variable → Prop} {S : SpillState → Prop}
    {R : SpillState → SpillState → Prop} (round : Nat)
    (hpred : PredWF original) (hI0 : ∀ j H vs, I j [] H vs)
    (hS : ∀ (s : SpillState) (E : List Equation), S s → S { s with equations := E, code := #[] })
    (hRrefl : ∀ s, R s s) (hRtrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    (hR0 : ∀ (s : SpillState) (E : List Equation), R s { s with equations := E, code := #[] })
    (hImono : ∀ (j : Nat) (s s' : SpillState) (E : List Equation) (H : Holds), R s s' →
      I j E H s.variables → I j E H s'.variables)
    (hrun : ∀ (index : Nat) (block : XBlock), original.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState) (H : Holds), S s0 → s0.code = #[] → I index s0.equations H s0.variables →
      (block.instructions.forM (spillStep spilled (roundAge round) (touchesOutside block))).run s0 =
        Except.ok ((), s1) →
      S s1 ∧ R s0 s1 ∧ ∀ j ∈ block.successors, Single original j → I j s1.equations
        (close { block with instructions := s1.code.toList } (s1.code.toList.foldl step H))
        s1.variables)
    (hinit : S { variables := original.variables })
    {g : XFunction} {n : Nat} (h : insertSpills original spilled round = .ok (g, n)) :
    ∃ fin : SpillState, g.variables = fin.variables ∧ S fin ∧
    ∀ (j : Nat) (b : XBlock), g.blocks[j]? = some b →
      ∃ visited, Done original spilled (roundAge round) I S R visited g.blocks
        (holdsTraversal g.blocks step close (g.entry :: (List.range g.blocks.size).filter (fun index =>
            (g.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false) ++
          List.range g.blocks.size) {}
          (Array.replicate g.blocks.size {}) (Array.replicate g.blocks.size {})).1 j fin := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  have hsk0 : Skeleton original original.blocks :=
    ⟨rfl, fun j b hb => ⟨b, hb, rfl, rfl⟩⟩
  obtain ⟨hsk, -, -, hall, hdone, hfin⟩ := spillTraversal_runs hpred hI0 hS hRrefl hRtrans hR0 hImono hrun
    (((original.entry :: (List.range original.blocks.size).filter fun index =>
        (original.blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) ++
        List.range original.blocks.size).map fun index => ((index, []) : Nat × List Equation))
    {} original.blocks
    { variables := original.variables } (Array.replicate original.blocks.size {})
    (Array.replicate original.blocks.size {}) blocks st visited hinit hsk0 (by simp)
    (fun j hj => absurd hj (by simp)) (fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact .inl rfl) (by simpa [roundAge] using h1)
  refine ⟨st, rfl, hfin, ?_⟩
  intro j b hb
  have hsz : blocks.size = original.blocks.size := hsk.1
  have hj : j < original.blocks.size := by
    rw [← hsz]; exact (Array.getElem?_eq_some_iff.1 hb).1
  have hv := hall (j, []) (List.mem_map.2 ⟨j, List.mem_append_right _ (List.mem_range.2 hj), rfl⟩)
  refine ⟨visited, ?_⟩
  have hfilt : (List.range blocks.size).filter (fun index =>
      (blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) =
      (List.range original.blocks.size).filter (fun index =>
      (original.blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) := by
    rw [hsz]
    apply List.filter_congr
    intro x _
    cases hb : blocks[x]? with
    | none =>
        cases ho : original.blocks[x]? with
        | none => rfl
        | some _ =>
            have : x < blocks.size := by rw [hsz]; exact (Array.getElem?_eq_some_iff.1 ho).1
            rw [Array.getElem?_eq_getElem this] at hb; cases hb
    | some b' =>
        obtain ⟨b0, hb0, _, hp⟩ := hsk.2 x b' hb
        simp [hb0, hp]
  have := hdone j hv
  simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, List.map_id'] at this
  show Done original spilled (roundAge round) I S R visited blocks
    (holdsTraversal blocks step close (original.entry :: (List.range blocks.size).filter (fun index =>
      (blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) ++
      List.range blocks.size) {} (Array.replicate blocks.size {}) (Array.replicate blocks.size {})).1 j
    st
  rw [hfilt, hsz]
  exact this

/-- **Every block of a spill round is a rewriting from equations the holds traversal agrees
with.** The holds traversal is the one `holdsAtBlocks` runs, with any step, on the rewritten
function. -/
theorem insertSpills_runs {spilled : IndexSet} {step : Holds → XInstruction → Holds}
    {close : XBlock → Holds → Holds}
    {I : List Equation → Holds → Array Variable → Prop} {S : SpillState → Prop}
    {R : SpillState → SpillState → Prop} (round : Nat)
    (hpred : PredWF original) (hI0 : ∀ H vs, I [] H vs)
    (hS : ∀ (s : SpillState) (E : List Equation), S s → S { s with equations := E, code := #[] })
    (hRrefl : ∀ s, R s s) (hRtrans : ∀ s1 s2 s3, R s1 s2 → R s2 s3 → R s1 s3)
    (hR0 : ∀ (s : SpillState) (E : List Equation), R s { s with equations := E, code := #[] })
    (hImono : ∀ (s s' : SpillState) (E : List Equation) (H : Holds), R s s' →
      I E H s.variables → I E H s'.variables)
    (hrun : ∀ (index : Nat) (block : XBlock), original.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState) (H : Holds), S s0 → s0.code = #[] → I s0.equations H s0.variables →
      (block.instructions.forM (spillStep spilled (roundAge round) (touchesOutside block))).run s0 =
        Except.ok ((), s1) →
      S s1 ∧ R s0 s1 ∧ I s1.equations
        (close { block with instructions := s1.code.toList } (s1.code.toList.foldl step H))
        s1.variables)
    (hinit : S { variables := original.variables })
    {g : XFunction} {n : Nat} (h : insertSpills original spilled round = .ok (g, n)) :
    ∃ fin : SpillState, g.variables = fin.variables ∧ S fin ∧
    ∀ (j : Nat) (b : XBlock), g.blocks[j]? = some b →
      ∃ visited, Done original spilled (roundAge round) (fun _ => I) S R visited g.blocks
        (holdsTraversal g.blocks step close (g.entry :: (List.range g.blocks.size).filter (fun index =>
            (g.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false) ++
          List.range g.blocks.size) {}
          (Array.replicate g.blocks.size {}) (Array.replicate g.blocks.size {})).1 j fin :=
  insertSpills_runsIx (I := fun _ => I) round hpred (fun _ => hI0) hS hRrefl hRtrans hR0
    (fun _ => hImono) (fun index block hblock s0 s1 H hS0 hc hI hr =>
      let ⟨a, b, c⟩ := hrun index block hblock s0 s1 H hS0 hc hI hr
      ⟨a, b, fun _ _ _ => c⟩) hinit h

end CompCert4Lean.Allocator.Complete.SpillTraversal
