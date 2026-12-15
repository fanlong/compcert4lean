import CompCert4Lean.Allocator.Complete.SpillIncoming

set_option autoImplicit false

/-!
# The order in which a spill round rewrites its blocks

`insertSpills_ordered` refines `SpillIncoming.insertSpills_incomingP` with the visit order
`ord` of `spillTraversal`. Blocks visited earlier end with no more variables than later ones
start with, so the variables each block's run creates form disjoint, ordered intervals. A
block that starts from its predecessor's end equations was visited after it.
-/

namespace CompCert4Lean.Allocator.Complete.SpillOrder

open CompCert4Lean.Allocator.Complete LivenessSound SpillIncoming

/-- Incoming equations `E` of block `j`: empty, or the end equations of a visited predecessor
`p` (`j`'s only one) whose visit number is below `B`. -/
def LinkO (O : XFunction) (visited : IndexSet) (rec : Nat → SpillState × SpillState)
    (ord : Nat → Nat) (B j : Nat) (E : List Equation) : Prop :=
  E = [] ∨ (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
    visited.contains p = true ∧ ord p < B ∧ E = (rec p).2.equations)

theorem linkO_mono {O : XFunction} {visited : IndexSet} {rec rec' : Nat → SpillState × SpillState}
    {ord ord' : Nat → Nat} {B B' j : Nat} {E : List Equation} (index : Nat)
    (hrec : ∀ p, visited.contains p = true → rec' p = rec p)
    (hord : ∀ p, visited.contains p = true → ord' p = ord p) (hB : B ≤ B')
    (h : LinkO O visited rec ord B j E) : LinkO O (visited.insert index) rec' ord' B' j E := by
  rcases h with h | ⟨hs, p, bp, hbp, hj, hp, hlt, hE⟩
  · exact .inl h
  · exact .inr ⟨hs, p, bp, hbp, hj, by simp [hp], by rw [hord p hp]; omega,
      by rw [hrec p hp]; exact hE⟩

variable {O : XFunction} {spilled : IndexSet} {maxAge : Nat}

/-- The traversal invariant for visited blocks. -/
def Done (O : XFunction) (spilled : IndexSet) (maxAge : Nat) (P : List Equation → Prop)
    (visited : IndexSet) (blocks : Array XBlock) (state : SpillState)
    (rec : Nat → SpillState × SpillState) (ord : Nat → Nat) (N : Nat) : Prop :=
  (∀ j, visited.contains j = true →
    RunIn O spilled maxAge blocks state.variables j (rec j) ∧
    LinkO O visited rec ord (ord j) j (rec j).1.equations ∧ P (rec j).1.equations ∧ ord j < N) ∧
  (∀ j k, visited.contains j = true → visited.contains k = true → ord j < ord k →
    (rec j).2.variables.size ≤ (rec k).1.variables.size) ∧
  (∀ j k, visited.contains j = true → visited.contains k = true → ord j = ord k → j = k)

theorem spillTraversal_ordered (P : List Equation → Prop)
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations →
      (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run s0 = .ok ((), s1) →
      P s1.equations) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (rec : Nat → SpillState × SpillState) (ord : Nat → Nat) (N : Nat)
      (blocks' : Array XBlock) (state' : SpillState) (visited' : IndexSet),
      blocks.size = O.blocks.size → O.variables.size ≤ state.variables.size →
      Done O spilled maxAge P visited blocks state rec ord N →
      (∀ e ∈ pending, LinkO O visited rec ord N e.1 e.2 ∧ P e.2) →
      spillTraversal O spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      ∃ (rec' : Nat → SpillState × SpillState) (ord' : Nat → Nat) (N' : Nat),
        blocks'.size = O.blocks.size ∧
        (∀ j, visited.contains j = true → visited'.contains j = true) ∧
        (∀ e ∈ pending, visited'.contains e.1 = true) ∧
        Done O spilled maxAge P visited' blocks' state' rec' ord' N'
  | [], visited, blocks, state, rec, ord, N, blocks', state', visited', hsize, _, hdone, _, h => by
      rw [spillTraversal] at h
      cases h
      exact ⟨rec, ord, N, hsize, fun _ h => h, by simp, hdone⟩
  | (index, equations) :: pending, visited, blocks, state, rec, ord, N, blocks', state', visited',
      hsize, hgrow, hdone, hpend, h => by
      rw [spillTraversal] at h
      by_cases hvisited : visited.contains index
      · simp only [hvisited, ↓reduceDIte] at h
        obtain ⟨rec', ord', N', h1, h2, h3, h4⟩ := spillTraversal_ordered P hP pending visited blocks
          state rec ord N blocks' state' visited' hsize hgrow hdone
          (fun e he => hpend e (by simp [he])) h
        refine ⟨rec', ord', N', h1, h2, ?_, h4⟩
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
        let ord1 : Nat → Nat := fun k => if k = index then N else ord k
        have hne : ∀ p, visited.contains p = true → p ≠ index := by
          rintro p hp rfl; rw [hnew] at hp; cases hp
        have hrec : ∀ p, visited.contains p = true → rec1 p = rec p := by
          intro p hp; simp [rec1, hne p hp]
        have hord : ∀ p, visited.contains p = true → ord1 p = ord p := by
          intro p hp; simp [ord1, hne p hp]
        have hs01 : s0.variables.size ≤ s1.variables.size :=
          run_size_le spilled maxAge _ _ s0 s1 hr
        have he01 : XTLFixed.Ext s0.variables s1.variables := run_ext spilled maxAge _ _ s0 s1 hr
        have hP0 : P equations := (hpend (index, equations) (by simp)).2
        have hP1 : P s1.equations := hP index block hblock s0 s1 hgrow rfl hP0 hr
        have hlt : index < blocks.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.1 hblock).1
        have hmem : ∀ j, (visited.insert index).contains j = true → j = index ∨ visited.contains j = true := by
          intro j hj
          by_cases hji : j = index
          · exact .inl hji
          · exact .inr (by simpa [Measures.contains_insert, Ne.symm hji] using hj)
        obtain ⟨hd1, hd2, hd3⟩ := hdone
        have hdone' : Done O spilled maxAge P (visited.insert index) (blocks.set! index newb) s1 rec1
            ord1 (N + 1) := by
          refine ⟨fun j hj => ?_, fun j k hj hk hjk => ?_, fun j k hj hk hjk => ?_⟩
          · rcases hmem j hj with rfl | hjv
            · have hr1 : rec1 j = (s0, s1) := by simp [rec1]
              have ho1 : ord1 j = N := by simp [ord1]
              rw [hr1, ho1]
              refine ⟨⟨block, newb, hblock, ?_, rfl, hr, rfl, hgrow, Nat.le_refl _, hs01, fun _ _ => rfl⟩,
                linkO_mono j hrec hord (Nat.le_refl _) (hpend (j, equations) (by simp)).1, hP0,
                Nat.lt_succ_self _⟩
              simp [Array.set!_eq_setIfInBounds, hlt]
            · obtain ⟨hrun, hlink, hPj, hoj⟩ := hd1 j hjv
              rw [hrec j hjv, hord j hjv]
              refine ⟨runIn_mono ?_ he01 hrun, linkO_mono index hrec hord (Nat.le_refl _) hlink, hPj,
                Nat.lt_succ_of_lt hoj⟩
              simp [Array.set!_eq_setIfInBounds, Ne.symm (hne j hjv)]
          · rcases hmem j hj with rfl | hjv <;> rcases hmem k hk with rfl | hkv
            · simp [ord1] at hjk
            · simp only [ord1, ↓reduceIte, hne k hkv] at hjk
              exact absurd (hd1 k hkv).2.2.2 (by omega)
            · rw [hrec j hjv]
              have : rec1 k = (s0, s1) := by simp [rec1]
              rw [this]
              obtain ⟨_, _, _, _, _, _, _, _, h7, _⟩ := (hd1 j hjv).1
              exact h7
            · rw [hrec j hjv, hrec k hkv]
              rw [hord j hjv, hord k hkv] at hjk
              exact hd2 j k hjv hkv hjk
          · rcases hmem j hj with rfl | hjv <;> rcases hmem k hk with rfl | hkv
            · rfl
            · simp only [ord1, ↓reduceIte, hne k hkv] at hjk
              exact absurd (hd1 k hkv).2.2.2 (by omega)
            · simp only [ord1, ↓reduceIte, hne j hjv] at hjk
              exact absurd (hd1 j hjv).2.2.2 (by omega)
            · rw [hord j hjv, hord k hkv] at hjk
              exact hd3 j k hjv hkv hjk
        have hpend' : ∀ e ∈ (block.successors.filterMap fun successor =>
              match O.blocks[successor]? with
              | some next => if next.predecessors.length == 1 then some (successor, s1.equations)
                  else none
              | none => none) ++ pending,
            LinkO O (visited.insert index) rec1 ord1 (N + 1) e.1 e.2 ∧ P e.2 := by
          intro e he
          rcases List.mem_append.1 he with he | he
          · obtain ⟨successor, hsucc, hs⟩ := List.mem_filterMap.1 he
            split at hs
            · rename_i nb hnb
              split at hs
              · rename_i hone
                cases hs
                refine ⟨.inr ⟨?_, index, block, hblock, hsucc, by simp,
                  by simp [ord1], by simp [rec1]⟩, hP1⟩
                unfold SpillTraversal.Single; simp [hnb, hone]
              · cases hs
            · cases hs
          · have := hpend e (by simp [he])
            exact ⟨linkO_mono index hrec hord (Nat.le_succ _) this.1, this.2⟩
        obtain ⟨rec', ord', N', h1, h2, h3, h4⟩ := spillTraversal_ordered P hP _ (visited.insert index)
          (blocks.set! index newb) s1 rec1 ord1 (N + 1) blocks' state' visited' (by simp [hsize])
          (Nat.le_trans hgrow hs01) hdone' hpend' h
        refine ⟨rec', ord', N', h1, fun j hj => h2 j (by simp [hj]), ?_, h4⟩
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

/-- **The visit order of a spill round.** `insertSpills_incomingP`, with a visit order `ord` on
the blocks: injective, a block starting from its predecessor's end equations comes after it, and
a block visited earlier ends with no more variables than a later one starts with. -/
theorem insertSpills_ordered {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (P : List Equation → Prop) (hP0 : P [])
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations →
      (block.instructions.forM (spillStep spilled (SpillTraversal.roundAge round) (touchesOutside block))).run s0 =
        .ok ((), s1) → P s1.equations)
    (h : insertSpills O spilled round = .ok (F, n)) :
    ∃ (rec : Nat → SpillState × SpillState) (ord : Nat → Nat), F.blocks.size = O.blocks.size ∧
      (∀ j, j < O.blocks.size →
        Ran O F spilled (SpillTraversal.roundAge round) j (rec j) ∧
        ((rec j).1.equations = [] ∨
          (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
            ord p < ord j ∧ (rec j).1.equations = (rec p).2.equations)) ∧
        P (rec j).1.equations) ∧
      (∀ j k, j < O.blocks.size → k < O.blocks.size → ord j < ord k →
        (rec j).2.variables.size ≤ (rec k).1.variables.size) ∧
      (∀ j k, j < O.blocks.size → k < O.blocks.size → ord j = ord k → j = k) := by
  unfold insertSpills at h
  obtain ⟨⟨blocks, st, visited⟩, h1, h2⟩ := Colorability.except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  obtain ⟨rec, ord, N, hsz, -, hall, hd1, hd2, hd3⟩ := spillTraversal_ordered (spilled := spilled)
    (maxAge := SpillTraversal.roundAge round) P hP
    (((O.entry :: (List.range O.blocks.size).filter fun index =>
        (O.blocks[index]?.map (fun block : XBlock => block.predecessors.length != 1)).getD false) ++
        List.range O.blocks.size).map fun index => ((index, []) : Nat × List Equation))
    {} O.blocks { variables := O.variables } (fun _ => ({ variables := O.variables },
      { variables := O.variables })) (fun _ => 0) 0 blocks st visited rfl (Nat.le_refl _)
    ⟨fun j hj => absurd hj (by simp), fun j _ hj => absurd hj (by simp),
      fun j _ hj => absurd hj (by simp)⟩ (fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
      exact ⟨.inl rfl, hP0⟩) (by simpa [SpillTraversal.roundAge] using h1)
  have hv : ∀ j, j < O.blocks.size → visited.contains j = true := fun j hj =>
    hall (j, []) (List.mem_map.2 ⟨j, List.mem_append_right _ (List.mem_range.2 hj), rfl⟩)
  refine ⟨rec, ord, hsz, fun j hj => ?_, fun j k hj hk => hd2 j k (hv j hj) (hv k hk),
    fun j k hj hk => hd3 j k (hv j hj) (hv k hk)⟩
  obtain ⟨hrun, hlink, hPj, -⟩ := hd1 j (hv j hj)
  refine ⟨ran_of_runIn hrun, ?_, hPj⟩
  rcases hlink with hl | ⟨hs, p, bp, hbp, hjp, -, hlt, hE⟩
  · exact .inl hl
  · exact .inr ⟨hs, p, bp, hbp, hjp, hlt, hE⟩

end CompCert4Lean.Allocator.Complete.SpillOrder
