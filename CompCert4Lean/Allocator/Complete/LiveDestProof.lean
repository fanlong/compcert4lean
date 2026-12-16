import CompCert4Lean.Allocator.Complete.SpillIncoming
import CompCert4Lean.Allocator.Complete.CoreFactsProof
import CompCert4Lean.Allocator.Complete.LiveLeast
import CompCert4Lean.Allocator.Complete.SpillLiveness
import CompCert4Lean.Allocator.Complete.KeyFinishLive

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

namespace CompCert4Lean.Allocator.Complete.LiveDestProof

open CompCert4Lean.Allocator.Complete LivenessSound SpillIncoming
open CompCert4Lean.Common.AST CompCert4Lean.Backend

/-! ## Incoming equations with a size-aware invariant -/

variable {O : XFunction} {spilled : IndexSet} {maxAge : Nat}

/-- `spillTraversal_incoming` with an invariant `P` of incoming equations, true of `[]` and
carried by each block's run. -/
theorem spillTraversal_incomingN (P : List Equation → Nat → Prop)
    (hmono : ∀ E n m, P E n → n ≤ m → P E m) (hpred : PredWF O)
    (hP : ∀ (index : Nat) (block : XBlock), O.blocks[index]? = some block →
      ∀ (s0 s1 : SpillState), O.variables.size ≤ s0.variables.size → s0.code = #[] →
      P s0.equations s0.variables.size →
      (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run s0 =
        .ok ((), s1) →
      P s1.equations s1.variables.size) :
    ∀ (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
      (state : SpillState) (rec : Nat → SpillState × SpillState) (blocks' : Array XBlock)
      (state' : SpillState) (visited' : IndexSet),
      blocks.size = O.blocks.size → O.variables.size ≤ state.variables.size →
      (∀ j, visited.contains j = true →
        RunIn O spilled maxAge blocks state.variables j (rec j) ∧
        Link O visited rec j (rec j).1.equations ∧ P (rec j).1.equations (rec j).1.variables.size) →
      (∀ e ∈ pending, Link O visited rec e.1 e.2 ∧ P e.2 state.variables.size) →
      spillTraversal O spilled maxAge pending visited blocks state = .ok (blocks', state', visited') →
      ∃ rec' : Nat → SpillState × SpillState,
        blocks'.size = O.blocks.size ∧
        (∀ j, visited.contains j = true → visited'.contains j = true) ∧
        (∀ e ∈ pending, visited'.contains e.1 = true) ∧
        (∀ j, visited'.contains j = true →
          RunIn O spilled maxAge blocks' state'.variables j (rec' j) ∧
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
          run_size_le spilled maxAge _ _ s0 s1 hr
        have he01 : XTLFixed.Ext s0.variables s1.variables := run_ext spilled maxAge _ _ s0 s1 hr
        have hP0 : P equations state.variables.size := (hpend (index, equations) (by simp)).2
        have hP1 : P s1.equations s1.variables.size := hP index block hblock s0 s1 hgrow rfl hP0 hr
        have hlt : index < blocks.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.1 hblock).1
        have hdone' : ∀ j, (visited.insert index).contains j = true →
            RunIn O spilled maxAge (blocks.set! index newb) s1.variables j (rec1 j) ∧
            Link O (visited.insert index) rec1 j (rec1 j).1.equations ∧
              P (rec1 j).1.equations (rec1 j).1.variables.size := by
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
      (block.instructions.forM (spillStep spilled (SpillTraversal.roundAge round)
        (touchesOutside block))).run s0 =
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

/-! ## Reloads -/

open CompCert4Lean.Allocator.Complete.ShapeWebsProof (Run Run.bind Run.pure Run.mono Run.modify Run.get
  Run.throw run_reloadValue ReloadR run_spillTemporary run_emitSpill run_killValue
  run_rememberValue run_trim run_forM_emit run_saveValue)

/-- Every equation's temporary is a variable and its value is spilled. -/
def Inv (sp : IndexSet) (s : SpillState) : Prop :=
  ∀ e ∈ s.equations, e.temporary < s.variables.size ∧ sp.contains e.value = true

/-- `R` only reloads into temporaries in `[n, m)`. -/
def Fresh (n m : Nat) (R : List XInstruction) : Prop :=
  ∀ y ∈ R, ∃ a u, y = .reload a u ∧ n ≤ u ∧ u < m

theorem fresh_nil (n m : Nat) : Fresh n m [] := fun _ h => nomatch h

theorem fresh_keep {g : XFunction} {n m : Nat} {R : List XInstruction} (h : Fresh n m R)
    {L : IndexSet} {w : Nat} (hw : w ∈ L) (hn : w < n) : w ∈ LB g R L :=
  lb_keep g R hw fun y hy => by
    obtain ⟨a, u, rfl, h1, -⟩ := h y hy
    simp only [SpillLiveness.LKill]; omega

/-- Equation `e` after reloads `R` is an earlier equation, or a new one whose value `R` reads
whenever its temporary is live after `R`. -/
def EqBack (g : XFunction) (n : Nat) (s : SpillState) (R : List XInstruction) (e : Equation) :
    Prop :=
  (∃ e0 ∈ s.equations, e0.value = e.value ∧ e0.temporary = e.temporary) ∨
    (s.variables.size ≤ e.temporary ∧ e.value < n ∧ ∀ L, e.temporary ∈ L → e.value ∈ LB g R L)

/-- What reloading `args` (values below `n`) from `s` to `s1` gives. -/
def RLR (sp : IndexSet) (g : XFunction) (n : Nat) (args : List Nat) (s : SpillState)
    (args' : List Nat) (s1 : SpillState) : Prop :=
  Inv sp s → (∀ a ∈ args, a < n) → n ≤ s.variables.size →
    Inv sp s1 ∧ s.variables.size ≤ s1.variables.size ∧
    ∃ R, s1.code.toList = s.code.toList ++ R ∧ Fresh s.variables.size s1.variables.size R ∧
      (∀ e ∈ s1.equations, EqBack g n s R e) ∧
      (∀ a' ∈ args', a' < n ∨ (∃ e ∈ s.equations, e.temporary = a') ∨
        (s.variables.size ≤ a' ∧ a' < s1.variables.size)) ∧
      (∀ L, (∀ a' ∈ args', a' ∈ L) → ∀ a ∈ args, Good sp s.equations (LB g R L) a)

theorem lb_reload (g : XFunction) {v u : Nat} {L : IndexSet} (hL : u ∈ L) :
    v ∈ LB g [.reload v u] L := by
  simp only [LB, List.foldr_cons, List.foldr_nil, liveBefore, contains_iff.2 hL, Bool.true_or,
    ↓reduceIte]
  exact mem_insert'.2 (.inl rfl)

theorem rl_one (sp : IndexSet) (g : XFunction) (n v : Nat) :
    Run (reloadValue sp v) (fun s u s1 => RLR sp g n [v] s [u] s1) := by
  intro s u s1 h hI hv hn
  have hv : v < n := hv v List.mem_cons_self
  rcases OperandChainsProof.run_reload h with ⟨rfl, rfl⟩ | ⟨e, hm, h1, rfl, hc, he, hvs⟩ |
    ⟨info, rfl, hvs, hc, he⟩
  · refine ⟨hI, Nat.le_refl _, [], by simp, fresh_nil _ _, fun e h' => .inl ⟨e, h', rfl, rfl⟩,
      fun a' ha' => ?_, fun L hL a ha => ?_⟩
    · simp only [List.mem_singleton] at ha'; subst ha'; exact .inl hv
    · simp only [List.mem_singleton] at ha; subst ha
      exact .inl (hL a List.mem_cons_self)
  · refine ⟨fun e' h' => by rw [hvs]; exact hI e' (he ▸ h'), by rw [hvs]; exact Nat.le_refl _, [],
      by simp [hc],
      fresh_nil _ _, fun e' h' => .inl ⟨e', he ▸ h', rfl, rfl⟩, fun a' ha' => ?_, fun L hL a ha => ?_⟩
    · simp only [List.mem_singleton] at ha'; subst ha'
      exact .inr (.inl ⟨e, hm, rfl⟩)
    · simp only [List.mem_singleton] at ha; subst ha
      exact .inr ⟨h1 ▸ (hI e hm).2, e, hm, h1, hL _ List.mem_cons_self⟩
  · have hspv : sp.contains v = true := by
      cases hc' : sp.contains v
      · exfalso
        unfold reloadValue at h
        simp only [hc', Bool.not_false, ↓reduceIte] at h
        obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure h
        have := congrArg Array.size hc
        simp at this
      · rfl
    have hsz : s1.variables.size = s.variables.size + 1 := by rw [hvs]; simp
    refine ⟨fun e h' => ?_, by omega, [.reload v s.variables.size], by simp [hc],
      fun y hy => ⟨v, s.variables.size, List.mem_singleton.1 hy, Nat.le_refl _, by omega⟩,
      fun e h' => ?_, fun a' ha' => ?_, fun L hL a ha => ?_⟩
    · rw [he] at h'
      rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨by simp; omega, hspv⟩
      · exact ⟨by have := (hI e h').1; omega, (hI e h').2⟩
    · rw [he] at h'
      rcases List.mem_cons.1 h' with rfl | h'
      · exact .inr ⟨Nat.le_refl _, hv, fun L hL => lb_reload g hL⟩
      · exact .inl ⟨e, h', rfl, rfl⟩
    · simp only [List.mem_singleton] at ha'; subst ha'
      exact .inr (.inr ⟨Nat.le_refl _, by omega⟩)
    · simp only [List.mem_singleton] at ha; subst ha
      exact .inl (lb_reload g (hL _ List.mem_cons_self))

/-- Reloads keep what was `Good` of values below the start size. -/
theorem rl_back {sp : IndexSet} {g : XFunction} {n : Nat} {s s1 : SpillState} {R : List XInstruction}
    (hI : Inv sp s) (hf : Fresh s.variables.size s1.variables.size R)
    (he : ∀ e ∈ s1.equations, EqBack g n s R e) {L : IndexSet} {w : Nat}
    (hw : w < s.variables.size) (h : Good sp s1.equations L w) : Good sp s.equations (LB g R L) w := by
  rcases h with h | ⟨hs, e, hm, hv, ht⟩
  · exact .inl (fresh_keep hf h hw)
  · rcases he e hm with ⟨e0, h0, h1, h2⟩ | ⟨-, -, hb⟩
    · exact .inr ⟨hs, e0, h0, h1.trans hv, fresh_keep hf (h2 ▸ ht) (h2 ▸ (hI e0 h0).1)⟩
    · exact .inl (hv ▸ hb L ht)

theorem fresh_append {n m k : Nat} {R1 R2 : List XInstruction} (h1 : Fresh n m R1) (h2 : Fresh m k R2)
    (hnm : n ≤ m) (hmk : m ≤ k) : Fresh n k (R1 ++ R2) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨a, u, rfl, h, h'⟩ := h1 y hy; exact ⟨a, u, rfl, h, by omega⟩
  · obtain ⟨a, u, rfl, h, h'⟩ := h2 y hy; exact ⟨a, u, rfl, by omega, h'⟩

theorem rl_mapM (sp : IndexSet) (g : XFunction) (n : Nat) :
    ∀ args : List Nat, Run (args.mapM (reloadValue sp)) (fun s args' s1 => RLR sp g n args s args' s1)
  | [] => (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ => by
      subst h1 h2
      intro hI _ _
      exact ⟨hI, Nat.le_refl _, [], by simp, fresh_nil _ _, fun e h => .inl ⟨e, h, rfl, rfl⟩,
        by simp, by simp⟩
  | a :: l => by
      simp only [List.mapM_cons]
      refine (Run.bind (rl_one sp g n a) fun u => Run.bind (rl_mapM sp g n l)
        fun _ => Run.pure _).mono fun s _ s' ⟨u, s1, h1, us, s2, h2, h3⟩ => ?_
      obtain ⟨rfl, rfl⟩ := h3
      intro hI hargs hn
      obtain ⟨hI1, hs1, R1, hc1, hf1, he1, ho1, hu1⟩ :=
        h1 hI (fun x hx => hargs x (by simp at hx; simp [hx])) hn
      obtain ⟨hI2, hs2, R2, hc2, hf2, he2, ho2, hu2⟩ :=
        h2 hI1 (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) (by omega)
      refine ⟨hI2, by omega, R1 ++ R2, by rw [hc2, hc1, List.append_assoc],
        fresh_append hf1 hf2 hs1 hs2, fun e he => ?_, fun a' ha' => ?_, fun L hL x hx => ?_⟩
      · rcases he2 e he with ⟨e1, h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
        · rcases he1 e1 h1' with ⟨e0, h0, h4, h5⟩ | ⟨h4, h5, h6⟩
          · exact .inl ⟨e0, h0, h4.trans h2', h5.trans h3'⟩
          · refine .inr ⟨h3' ▸ h4, h2' ▸ h5, fun L hL => ?_⟩
            rw [lb_append, ← h2']
            exact h6 _ (fresh_keep hf2 (h3' ▸ hL) (hI1 e1 h1').1)
        · refine .inr ⟨by omega, h2', fun L hL => ?_⟩
          rw [lb_append]
          exact fresh_keep hf1 (h3' L hL) (by omega)
      · rcases List.mem_cons.1 ha' with rfl | ha'
        · rcases ho1 a' List.mem_cons_self with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨h.1, by omega⟩)
        · rcases ho2 a' ha' with h | ⟨e, hm, rfl⟩ | h
          · exact .inl h
          · rcases he1 e hm with ⟨e0, h0, -, h5⟩ | ⟨h4, -, -⟩
            · exact .inr (.inl ⟨e0, h0, h5⟩)
            · exact .inr (.inr ⟨h4, by have := (hI1 e hm).1; omega⟩)
          · exact .inr (.inr ⟨by omega, h.2⟩)
      · rw [lb_append]
        rcases List.mem_cons.1 hx with rfl | hx
        · refine hu1 _ (fun a' ha' => ?_) x List.mem_cons_self
          simp only [List.mem_singleton] at ha'; subst ha'
          have hL' := hL a' List.mem_cons_self
          refine fresh_keep hf2 hL' ?_
          rcases ho1 a' List.mem_cons_self with h | ⟨e, hm, rfl⟩ | h
          · omega
          · have := (hI e hm).1; omega
          · exact h.2
        · exact rl_back hI hf1 he1 (Nat.lt_of_lt_of_le (hargs x (List.mem_cons_of_mem _ hx)) hn)
            (hu2 _ (fun a' ha' => hL a' (List.mem_cons_of_mem _ ha')) x hx)

/-- Reloads compose. -/
theorem rlr_append {sp : IndexSet} {g : XFunction} {n : Nat} {A B A' B' : List Nat}
    {s s1 s2 : SpillState} (h1 : RLR sp g n A s A' s1) (h2 : RLR sp g n B s1 B' s2) :
    RLR sp g n (A ++ B) s (A' ++ B') s2 := by
  intro hI hargs hn
  obtain ⟨hI1, hs1, R1, hc1, hf1, he1, ho1, hu1⟩ :=
    h1 hI (fun x hx => hargs x (List.mem_append_left _ hx)) hn
  obtain ⟨hI2, hs2, R2, hc2, hf2, he2, ho2, hu2⟩ :=
    h2 hI1 (fun x hx => hargs x (List.mem_append_right _ hx)) (by omega)
  refine ⟨hI2, by omega, R1 ++ R2, by rw [hc2, hc1, List.append_assoc],
    fresh_append hf1 hf2 hs1 hs2, fun e he => ?_, fun a' ha' => ?_, fun L hL x hx => ?_⟩
  · rcases he2 e he with ⟨e1, h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
    · rcases he1 e1 h1' with ⟨e0, h0, h4, h5⟩ | ⟨h4, h5, h6⟩
      · exact .inl ⟨e0, h0, h4.trans h2', h5.trans h3'⟩
      · refine .inr ⟨h3' ▸ h4, h2' ▸ h5, fun L hL => ?_⟩
        rw [lb_append, ← h2']
        exact h6 _ (fresh_keep hf2 (h3' ▸ hL) (hI1 e1 h1').1)
    · refine .inr ⟨by omega, h2', fun L hL => ?_⟩
      rw [lb_append]
      exact fresh_keep hf1 (h3' L hL) (by omega)
  · rcases List.mem_append.1 ha' with ha' | ha'
    · rcases ho1 a' ha' with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨h.1, by omega⟩)
    · rcases ho2 a' ha' with h | ⟨e, hm, rfl⟩ | h
      · exact .inl h
      · rcases he1 e hm with ⟨e0, h0, -, h5⟩ | ⟨h4, -, -⟩
        · exact .inr (.inl ⟨e0, h0, h5⟩)
        · exact .inr (.inr ⟨h4, by have := (hI1 e hm).1; omega⟩)
      · exact .inr (.inr ⟨by omega, h.2⟩)
  · rw [lb_append]
    rcases List.mem_append.1 hx with hx | hx
    · refine hu1 _ (fun a' ha' => ?_) x hx
      have hL' := hL a' (List.mem_append_left _ ha')
      refine fresh_keep hf2 hL' ?_
      rcases ho1 a' ha' with h | ⟨e, hm, rfl⟩ | h
      · omega
      · have := (hI e hm).1; omega
      · exact h.2
    · exact rl_back hI hf1 he1 (Nat.lt_of_lt_of_le (hargs x (List.mem_append_right _ hx)) hn)
        (hu2 _ (fun a' ha' => hL a' (List.mem_append_right _ ha')) x hx)

theorem rlr_nil (sp : IndexSet) (g : XFunction) (n : Nat) (s : SpillState) : RLR sp g n [] s [] s :=
  fun hI _ _ => ⟨hI, Nat.le_refl _, [], by simp, fresh_nil _ _, fun e h => .inl ⟨e, h, rfl, rfl⟩,
    by simp, by simp⟩

theorem rl_builtin (sp : IndexSet) (g : XFunction) (n : Nat) :
    ∀ a : builtin_arg Nat, Run (reloadBuiltin sp a) (fun s a' s1 =>
      RLR sp g n (params_of_builtin_arg a) s (params_of_builtin_arg a') s1)
  | .BA v => by
      unfold reloadBuiltin
      exact (Run.bind (rl_one sp g n v) fun _ => Run.pure _).mono
        fun s _ s' ⟨_, s1, h1, h2, h3⟩ => by subst h2 h3; exact h1
  | .BA_splitlong h l => by
      unfold reloadBuiltin
      exact (Run.bind (rl_builtin sp g n h) fun _ => Run.bind (rl_builtin sp g n l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3, h4⟩ => by
          subst h3 h4; exact rlr_append h1 h2
  | .BA_addptr h l => by
      unfold reloadBuiltin
      exact (Run.bind (rl_builtin sp g n h) fun _ => Run.bind (rl_builtin sp g n l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3, h4⟩ => by
          subst h3 h4; exact rlr_append h1 h2
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ | .BA_loadstack _ _ | .BA_addrstack _
  | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => by
      unfold reloadBuiltin
      exact (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ => by subst h1 h2; exact rlr_nil sp g n _

theorem rl_builtins (sp : IndexSet) (g : XFunction) (n : Nat) :
    ∀ l : List (builtin_arg Nat), Run (l.mapM (reloadBuiltin sp)) (fun s l' s1 =>
      RLR sp g n (params_of_builtin_args l) s (params_of_builtin_args l') s1)
  | [] => (Run.pure _).mono fun s _ s' ⟨h1, h2⟩ => by subst h1 h2; exact rlr_nil sp g n _
  | a :: l => by
      simp only [List.mapM_cons]
      exact (Run.bind (rl_builtin sp g n a) fun _ => Run.bind (rl_builtins sp g n l)
        fun _ => Run.pure _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3, h4⟩ => by
          subst h3 h4
          simp only [params_of_builtin_args, List.foldr_cons]
          exact rlr_append h1 h2

/-! ## Saving results -/

theorem mem_kill {v : Nat} {E : List Equation} {e : Equation} :
    e ∈ killEquation v E ↔ e ∈ E ∧ e.value ≠ v ∧ e.temporary ≠ v := by
  simp [killEquation, List.mem_filter]

theorem sv (sp : IndexSet) (v : Nat) : Run (saveValue sp v) (fun s p s1 =>
    (sp.contains v = false ∧ p = (v, []) ∧
      s1 = { s with equations := killEquation v s.equations }) ∨
    (sp.contains v = true ∧ p = (s.variables.size, [.spill s.variables.size v]) ∧
      s1.code = s.code ∧ s1.variables.size = s.variables.size + 1 ∧
      s1.equations = { value := v, temporary := s.variables.size } :: killEquation v s.equations)) := by
  intro s p s1 h
  unfold saveValue at h
  obtain ⟨_, s2, h1, h⟩ := OperandChainsProof.run_bind h
  have := OperandChainsProof.run_kill h1; subst this
  cases hc : sp.contains v
  · simp only [hc, Bool.not_false, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := OperandChainsProof.run_pure h
    exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨T, s3, h3, h⟩ := OperandChainsProof.run_bind h
    obtain ⟨info, rfl, rfl⟩ := OperandChainsProof.run_spillTemporary h3
    obtain ⟨_, s4, h4, h⟩ := OperandChainsProof.run_bind h
    have := OperandChainsProof.run_remember h4; subst this
    obtain ⟨rfl, rfl⟩ := OperandChainsProof.run_pure h
    exact .inr ⟨rfl, rfl, rfl, by simp, rfl⟩

/-- What saving a builtin result does. -/
def SBR (sp : IndexSet) (r : builtin_res Nat) (s : SpillState) (p : builtin_res Nat × List XInstruction)
    (s1 : SpillState) : Prop :=
  Inv sp s → Inv sp s1 ∧ s1.code = s.code ∧ s.variables.size ≤ s1.variables.size ∧
    (∀ e ∈ s1.equations, (e ∈ s.equations ∧ e.value ∉ params_of_builtin_res r ∧
      e.temporary ∉ params_of_builtin_res r) ∨ e.value ∈ params_of_builtin_res r) ∧
    (∀ x ∈ params_of_builtin_res p.1, x ∈ params_of_builtin_res r ∨ s.variables.size ≤ x) ∧
    (∀ y ∈ p.2, ∃ t v, y = .spill t v ∧ v ∈ params_of_builtin_res r)

theorem sb (sp : IndexSet) : ∀ r : builtin_res Nat, Run (saveBuiltin sp r) (fun s p s1 => SBR sp r s p s1)
  | .BR v => by
      unfold saveBuiltin
      refine (Run.bind (sv sp v) fun _ => Run.pure _).mono fun s p s' ⟨q, s1, h1, hp, h2⟩ => ?_
      subst hp h2
      intro hI
      rcases h1 with ⟨hc, rfl, rfl⟩ | ⟨hc, rfl, hcode, hsz, he⟩
      · refine ⟨fun e he => hI e (mem_kill.1 he).1, rfl, Nat.le_refl _, fun e he => ?_, ?_, by simp⟩
        · obtain ⟨h1, h2, h3⟩ := mem_kill.1 he
          exact .inl ⟨h1, by simpa [params_of_builtin_res] using h2,
            by simpa [params_of_builtin_res] using h3⟩
        · intro x hx; exact .inl hx
      · refine ⟨fun e he' => ?_, hcode, by omega, fun e he' => ?_, ?_, ?_⟩
        · rw [he] at he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨by simp; omega, hc⟩
          · exact ⟨by have := (hI e (mem_kill.1 he').1).1; omega, (hI e (mem_kill.1 he').1).2⟩
        · rw [he] at he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact .inr (by simp [params_of_builtin_res])
          · obtain ⟨h1, h2, h3⟩ := mem_kill.1 he'
            exact .inl ⟨h1, by simpa [params_of_builtin_res] using h2,
              by simpa [params_of_builtin_res] using h3⟩
        · intro x hx; simp [params_of_builtin_res] at hx; exact .inr (by omega)
        · intro y hy; simp at hy; exact ⟨_, v, hy, by simp [params_of_builtin_res]⟩
  | .BR_none => by
      unfold saveBuiltin
      exact (Run.pure _).mono fun s p s' ⟨hp, h⟩ => by
        subst hp h
        exact fun hI => ⟨hI, rfl, Nat.le_refl _, fun e he => .inl ⟨he, by simp [params_of_builtin_res],
          by simp [params_of_builtin_res]⟩, by simp [params_of_builtin_res], by simp⟩
  | .BR_splitlong hi lo => by
      unfold saveBuiltin
      refine (Run.bind (sb sp hi) fun _ => Run.bind (sb sp lo) fun _ =>
        Run.pure _).mono fun s p s' ⟨_, s1, h1, _, s2, h2, hp, h3⟩ => ?_
      subst hp h3
      intro hI
      obtain ⟨hI1, hc1, hs1, he1, hr1, ha1⟩ := h1 hI
      obtain ⟨hI2, hc2, hs2, he2, hr2, ha2⟩ := h2 hI1
      refine ⟨hI2, hc2.trans hc1, by omega, fun e he => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · simp only [params_of_builtin_res, List.mem_append, not_or]
        rcases he2 e he with ⟨he, h3, h4⟩ | h
        · rcases he1 e he with ⟨he, h5, h6⟩ | h
          · exact .inl ⟨he, ⟨h5, h3⟩, ⟨h6, h4⟩⟩
          · exact .inr (.inl h)
        · exact .inr (.inr h)
      · simp only [params_of_builtin_res, List.mem_append] at hx ⊢
        rcases hx with hx | hx
        · rcases hr1 x hx with h | h
          · exact .inl (.inl h)
          · exact .inr h
        · rcases hr2 x hx with h | h
          · exact .inl (.inr h)
          · exact .inr (by omega)
      · simp only [List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨t, v, rfl, hv⟩ := ha1 y hy
          exact ⟨t, v, rfl, by simp [params_of_builtin_res, hv]⟩
        · obtain ⟨t, v, rfl, hv⟩ := ha2 y hy
          exact ⟨t, v, rfl, by simp [params_of_builtin_res, hv]⟩

theorem kills : ∀ ds : List Nat, Run (ds.forM killValue) (fun s _ s1 => s1.code = s.code ∧
    s1.variables = s.variables ∧ ∀ e ∈ s1.equations, e ∈ s.equations ∧ e.value ∉ ds ∧
      e.temporary ∉ ds)
  | [] => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by
      subst h; exact ⟨rfl, rfl, fun e he => ⟨he, by simp, by simp⟩⟩
  | d :: ds => by
      unfold List.forM
      refine (Run.bind (run_killValue d) fun _ => kills ds).mono fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
      subst h1
      obtain ⟨hc, hv, he⟩ := h2
      refine ⟨hc, hv, fun e hm => ?_⟩
      obtain ⟨hm, h1, h2⟩ := he e hm
      obtain ⟨hm', h3, h4⟩ := mem_kill.1 hm
      exact ⟨hm', by simp [*], by simp [*]⟩

/-- `Good` through code that kills neither `w` nor the live temporaries of its equations. -/
theorem good_keep {sp : IndexSet} {g : XFunction} {E E' : List Equation} {L : IndexSet} {w : Nat}
    (c : List XInstruction) (hw : ∀ y ∈ c, ¬ SpillLiveness.LKill y w)
    (he : ∀ e ∈ E', e.value = w → e.temporary ∈ L →
      ∃ e0 ∈ E, e0.value = w ∧ e0.temporary = e.temporary ∧
        ∀ y ∈ c, ¬ SpillLiveness.LKill y e.temporary)
    (h : Good sp E' L w) : Good sp E (LB g c L) w := by
  rcases h with h | ⟨hs, e, hm, hv, ht⟩
  · exact .inl (lb_keep g c h hw)
  · obtain ⟨e0, h0, h1, h2, h3⟩ := he e hm hv ht
    exact .inr ⟨hs, e0, h0, h1, h2 ▸ lb_keep g c ht h3⟩

/-! ## One instruction -/

/-- An operation or a load. -/
def OpLoad : XInstruction → Prop
  | .op .. | .load .. => True
  | _ => False

/-- Where an operation or load sits in the rewriting `c` of `y`: `y` is one too, and the
operation is either `y` with its unspilled destination, at the end, or `y` into a temporary
that the spill right after reads. -/
def OpShape (sp : IndexSet) (y : XInstruction) (c : List XInstruction) : Prop :=
  ∀ pre z post, c = pre ++ z :: post → OpLoad z → ∃ dy dz, KeyFinish.coreDest y = some dy ∧
    OpLoad y ∧ KeyFinish.coreDest z = some dz ∧
    ((sp.contains dy = false ∧ dz = dy ∧ post = []) ∨ post = [.spill dz dy])

theorem opShape_none {sp : IndexSet} {y : XInstruction} {c : List XInstruction}
    (h : ∀ z ∈ c, ¬ OpLoad z) : OpShape sp y c :=
  fun pre z post hc hz => absurd hz (h z (by rw [hc]; simp))

theorem opShape_mid {P T pre post : List XInstruction} {x z : XInstruction}
    (hP : ∀ z ∈ P, ¬ OpLoad z) (hT : ∀ z ∈ T, ¬ OpLoad z) (h : P ++ x :: T = pre ++ z :: post)
    (hz : OpLoad z) : z = x ∧ post = T := by
  induction P generalizing pre with
  | nil =>
      cases pre with
      | nil => simp at h; exact ⟨h.1.symm, h.2.symm⟩
      | cons y pre =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          exact absurd hz (hT z (by rw [h.2]; simp))
  | cons y P ih =>
      cases pre with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact absurd hz (h.1 ▸ hP y List.mem_cons_self)
      | cons y' pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)) h.2

theorem fresh_noOp {n m : Nat} {R : List XInstruction} (h : Fresh n m R) : ∀ z ∈ R, ¬ OpLoad z := by
  intro z hz
  obtain ⟨a, u, rfl, -⟩ := h z hz
  exact id

/-- The rewritten code of `x` keeps what `x` reads live. -/
def ILc (sp : IndexSet) (D g : XFunction) (N : Nat) (x : XInstruction) (s s' : SpillState) : Prop :=
  Inv sp s → N ≤ s.variables.size →
    Inv sp s' ∧ s.variables.size ≤ s'.variables.size ∧ ∃ c, s'.code.toList = s.code.toList ++ c ∧
      OpShape sp x c ∧
      ∀ (L A : IndexSet), (∀ w ∈ A, w < N) → (∀ w ∈ A, Good sp s'.equations L w) →
        ∀ w ∈ liveBefore D x A, Good sp s.equations (LB g c L) w

theorem il_trim {sp : IndexSet} {D g : XFunction} {N age : Nat} {x : XInstruction} {m : SpillM Unit}
    (h : Run m (fun s _ s' => ILc sp D g N x s s')) :
    Run (modify (fun state : SpillState => { state with equations := trimEquations 3 age state.equations })
      >>= fun _ => m) (fun s _ s' => ILc sp D g N x s s') := by
  refine (Run.bind (run_trim age) fun _ => h).mono fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
  subst h1
  intro hI hN
  have hI1 : Inv sp { s with equations := trimEquations 3 age s.equations } := fun e he => by
    obtain ⟨e', h1, h2, h3⟩ := mem_trim 3 age _ e he
    exact ⟨h3 ▸ (hI e' h1).1, h2 ▸ (hI e' h1).2⟩
  obtain ⟨hI', hs, c, hc, hsh, hg⟩ := h2 hI1 hN
  exact ⟨hI', hs, c, hc, hsh, fun L A hA hG w hw =>
    Good.mono (mem_trim 3 age _) (Sub.refl _) (hg L A hA hG w hw)⟩

theorem lb_one (g : XFunction) (y : XInstruction) (L : IndexSet) : LB g [y] L = liveBefore g y L := rfl

theorem lb_spill (g : XFunction) {u d : Nat} {L : IndexSet} : u ∈ LB g [.spill u d] L := by
  simp only [LB, List.foldr_cons, List.foldr_nil, liveBefore, Bool.or_true, ↓reduceIte]
  exact mem_insert'.2 (.inl rfl)

theorem lb_move_src (g : XFunction) {a d : Nat} {L : IndexSet}
    (hc : (L.contains d || fixedStack g a) = true) : a ∈ LB g [.move a d] L := by
  simp only [LB, List.foldr_cons, List.foldr_nil, liveBefore, hc, ↓reduceIte]
  exact mem_insert'.2 (.inl rfl)

theorem lb_move_mem (g : XFunction) {a d : Nat} {L : IndexSet} (h : d ∈ L) :
    a ∈ LB g [.move a d] L := lb_move_src g (by simp only [contains_iff.2 h, Bool.true_or])

theorem mem_lb_move {f : XFunction} {a d w : Nat} {A : IndexSet} (h : w ∈ liveBefore f (.move a d) A) :
    ((A.contains d || fixedStack f a) = true ∧ w = a) ∨ (w ∈ A ∧ w ≠ d) := by
  simp only [liveBefore] at h
  split at h
  · rename_i hc
    rcases mem_insert'.1 h with rfl | h
    · exact .inl ⟨hc, rfl⟩
    · exact .inr ⟨(mem_erase'.1 h).2, (mem_erase'.1 h).1⟩
  · rename_i hc
    refine .inr ⟨h, fun hd => hc ?_⟩
    subst hd; simp [contains_iff.2 h]

theorem mem_lb_def {A : IndexSet} {args : List Nat} {r w : Nat}
    (h : w ∈ (if A.contains r then addUses args (A.erase r) else A)) :
    (r ∈ A ∧ w ∈ args) ∨ (w ∈ A ∧ w ≠ r) := by
  split at h
  · rename_i hc
    rcases (mem_addUses _ _ _).1 h with h | h
    · exact .inr ⟨(mem_erase'.1 h).2, (mem_erase'.1 h).1⟩
    · exact .inl ⟨contains_iff.1 hc, h⟩
  · rename_i hc
    refine .inr ⟨h, fun hd => hc ?_⟩
    subst hd; exact contains_iff.2 h

theorem lb_def_uses {L : IndexSet} {args : List Nat} {r w : Nat} (hr : r ∈ L) (hw : w ∈ args) :
    w ∈ (if L.contains r then addUses args (L.erase r) else L) := by
  rw [if_pos (contains_iff.2 hr)]
  exact (mem_addUses _ _ _).2 (.inr hw)

/-- An output of reloads is a variable after them. -/
theorem out_lt {sp : IndexSet} {n : Nat} {s s1 : SpillState} (hI : Inv sp s)
    (hn : n ≤ s.variables.size) (hs : s.variables.size ≤ s1.variables.size) {a' : Nat}
    (h : a' < n ∨ (∃ e ∈ s.equations, e.temporary = a') ∨
      (s.variables.size ≤ a' ∧ a' < s1.variables.size)) : a' < s1.variables.size := by
  rcases h with h | ⟨e, hm, rfl⟩ | h
  · omega
  · have := (hI e hm).1; omega
  · exact h.2

theorem good_nil {sp : IndexSet} {L : IndexSet} {w : Nat} (h : Good sp [] L w) : w ∈ L := by
  rcases h with h | ⟨-, e, he, -⟩
  · exact h
  · cases he

theorem good_killed {sp : IndexSet} {E : List Equation} {L : IndexSet} {r : Nat}
    (h : Good sp (killEquation r E) L r) : r ∈ L := by
  rcases h with h | ⟨-, e, he, hv, -⟩
  · exact h
  · exact absurd hv (mem_kill.1 he).2.1

theorem il_move (sp : IndexSet) (D g : XFunction) (N age a d : Nat) (ha : a < N)
    (hfs : fixedStack g a = fixedStack D a) :
    Run (spillInstruction sp age (.move a d)) (fun s _ s' => ILc sp D g N (.move a d) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  split
  · rename_i hfo
    have hspd : sp.contains d = false := by simp at hfo; simpa using hfo.2
    refine (Run.bind (Run.modify _) fun _ => Run.bind (run_emitSpill _) fun _ =>
      Run.modify _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3⟩ => ?_
    subst h1 h2 h3
    intro hI hN
    refine ⟨fun e he => by simp at he, Nat.le_refl _, [.move a d], by simp,
      opShape_none (by simp [OpLoad]), fun L A hA hG w hw => .inl ?_⟩
    rcases mem_lb_move hw with ⟨hc, rfl⟩ | ⟨hw, hne⟩
    · apply lb_move_src
      simp only [Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc
      · exact .inl (contains_iff.2 (good_nil (hG d (contains_iff.1 hc))))
      · exact .inr (hfs ▸ hc)
    · exact lb_keep g _ (good_nil (hG w hw)) (by simp [SpillLiveness.LKill, hne])
  · split
    · rename_i hfo hboth
      have hsd : sp.contains d = true := by simp at hboth; exact hboth.2
      refine (Run.bind (rl_one sp g N a) fun u => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_killValue d) fun _ => run_rememberValue d u).mono
        fun s _ s' ⟨u, s1, h1, _, s2, h2, _, s3, h3, h4⟩ => ?_
      subst h2 h3 h4
      intro hI hN
      obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ := h1 hI (by simpa using ha) hN
      have hu : u < s1.variables.size := out_lt hI hN hs1 (ho1 u List.mem_cons_self)
      refine ⟨fun e he => ?_, hs1, R ++ [.spill u d], by simp [hc1],
        opShape_none fun z hz => ?_, fun L A hA hG w hw => ?_⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨hu, hsd⟩
        · exact hI1 e (mem_kill.1 he).1
      · rcases List.mem_append.1 hz with hz | hz
        · exact fresh_noOp hf1 z hz
        · simp at hz; subst hz; exact id
      · rw [lb_append]
        rcases mem_lb_move hw with ⟨-, rfl⟩ | ⟨hw, hne⟩
        · exact hu1 _ (fun a' ha' => by simp at ha'; subst ha'; exact lb_spill g) w
            List.mem_cons_self
        · refine rl_back hI hf1 he1 (by have := hA w hw; omega) ?_
          refine good_keep [.spill u d] (by simp [SpillLiveness.LKill, hne])
            (fun e he hv ht => ?_) (hG w hw)
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact absurd hv.symm hne
          · obtain ⟨hm, -, htd⟩ := mem_kill.1 he
            exact ⟨e, hm, hv, rfl, by simp [SpillLiveness.LKill, htd]⟩
    · refine (Run.bind (run_emitSpill _) fun _ => run_killValue d).mono
        fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
      subst h1 h2
      intro hI hN
      refine ⟨fun e he => hI e (mem_kill.1 he).1, Nat.le_refl _, [.move a d], by simp,
        opShape_none (by simp [OpLoad]), fun L A hA hG w hw => ?_⟩
      rcases mem_lb_move hw with ⟨hc, rfl⟩ | ⟨hw, hne⟩
      · refine .inl (lb_move_src g ?_)
        simp only [Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (contains_iff.2 (good_killed (hG d (contains_iff.1 hc))))
        · exact .inr (hfs ▸ hc)
      · refine good_keep [.move a d] (by simp [SpillLiveness.LKill, hne])
          (fun e he hv ht => ?_) (hG w hw)
        obtain ⟨hm, -, htd⟩ := mem_kill.1 he
        exact ⟨e, hm, hv, rfl, by simp [SpillLiveness.LKill, htd]⟩

/-- The general operation or load: reload the arguments, save the result. -/
theorem il_gen (sp : IndexSet) (D g : XFunction) (N : Nat) (mk : List Nat → Nat → XInstruction)
    (hmk : ∀ (f : XFunction) as r L, liveBefore f (mk as r) L =
      if L.contains r then addUses as (L.erase r) else L)
    (hk : ∀ as r x, SpillLiveness.LKill (mk as r) x ↔ x = r)
    (hol : ∀ as r, OpLoad (mk as r) ∧ KeyFinish.coreDest (mk as r) = some r)
    (args : List Nat) (r : Nat) (hargs : ∀ a ∈ args, a < N) (hr : r < N) :
    Run (do
        let args' ← args.mapM (reloadValue sp)
        let p ← saveValue sp r
        emitSpill (mk args' p.1)
        p.2.forM emitSpill) (fun s _ s' => ILc sp D g N (mk args r) s s') := by
  refine (Run.bind (rl_mapM sp g N args) fun args' => Run.bind (sv sp r) fun p =>
    Run.bind (run_emitSpill _) fun _ => run_forM_emit p.2).mono
    fun s _ s' ⟨args', s1, h1, p, s2, h2, _, s3, h3, h4⟩ => ?_
  subst h3 h4
  intro hI hN
  obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ := h1 hI hargs hN
  rcases h2 with ⟨hsp, rfl, rfl⟩ | ⟨hsp, rfl, hc2, hsz2, he2⟩
  · refine ⟨fun e he => hI1 e (mem_kill.1 he).1, hs1, R ++ [mk args' r], by simp [hc1], ?_,
      fun L A hA hG w hw => ?_⟩
    · intro pre z post hc hz
      obtain ⟨rfl, rfl⟩ := opShape_mid (P := R) (T := []) (fresh_noOp hf1) (by simp) (by simpa using hc) hz
      exact ⟨r, r, (hol args r).2, (hol args r).1, (hol args' r).2, .inl ⟨hsp, rfl, rfl⟩⟩
    rw [hmk] at hw
    rw [lb_append]
    rcases mem_lb_def hw with ⟨hrA, hw⟩ | ⟨hw, hne⟩
    · have hrL := good_killed (hG r hrA)
      exact hu1 _ (fun a' ha' => by rw [lb_one, hmk]; exact lb_def_uses hrL ha') w hw
    · refine rl_back hI hf1 he1 (by have := hA w hw; omega) ?_
      refine good_keep [mk args' r] (by simp [hk, hne]) (fun e he hv ht => ?_) (hG w hw)
      obtain ⟨hm, -, htd⟩ := mem_kill.1 he
      exact ⟨e, hm, hv, rfl, by simp [hk, htd]⟩
  · refine ⟨fun e he => ?_, by simp; omega, R ++ [mk args' s1.variables.size,
      .spill s1.variables.size r], by simp [hc1, hc2], ?_, fun L A hA hG w hw => ?_⟩
    · simp only [he2, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨by simp; omega, hsp⟩
      · exact ⟨by simp; have := (hI1 e (mem_kill.1 he).1).1; omega, (hI1 e (mem_kill.1 he).1).2⟩
    · intro pre z post hc hz
      obtain ⟨rfl, rfl⟩ := opShape_mid (P := R) (T := [.spill s1.variables.size r]) (fresh_noOp hf1)
        (by simp [OpLoad]) (by simpa using hc) hz
      exact ⟨r, _, (hol args r).2, (hol args r).1, (hol args' _).2, .inr rfl⟩
    have hL2 : ∀ a' ∈ args', a' ∈ LB g [mk args' s1.variables.size, .spill s1.variables.size r] L :=
      fun a' ha' => by
        show a' ∈ liveBefore g _ (LB g [.spill s1.variables.size r] L)
        rw [hmk]; exact lb_def_uses (lb_spill g) ha'
    rw [hmk] at hw
    rw [lb_append]
    rcases mem_lb_def hw with ⟨-, hw⟩ | ⟨hw, hne⟩
    · exact hu1 _ hL2 w hw
    · have hwN := hA w hw
      refine rl_back hI hf1 he1 (by omega) ?_
      refine good_keep _ (fun y hy => ?_) (fun e he hv ht => ?_) (hG w hw)
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl
        · rw [hk]; omega
        · simp [SpillLiveness.LKill, hne]
      · simp only [he2, List.mem_cons] at he
        rcases he with rfl | he
        · exact absurd hv.symm hne
        · obtain ⟨hm, -, htd⟩ := mem_kill.1 he
          have := (hI1 e hm).1
          refine ⟨e, hm, hv, rfl, fun y hy => ?_⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl
          · rw [hk]; omega
          · simp [SpillLiveness.LKill, htd]

theorem lb_op_uses (g : XFunction) {op : X86.Op.operation} {args : List Nat} {r w : Nat} {L : IndexSet}
    (hr : r ∈ L) (hw : w ∈ args) : w ∈ LB g [.op op args r] L := lb_def_uses hr hw

/-- Over `move first r` with its equation `first = r`. -/
theorem step_move {sp : IndexSet} {g : XFunction} {E : List Equation} {X : IndexSet} {first r w : Nat}
    (h : Good sp ({ value := first, temporary := r } :: killEquation r E) X w) (hne : w ≠ r) :
    Good sp E (LB g [.move first r] X) w := by
  rcases h with h | ⟨hs, e, he, hv, ht⟩
  · exact .inl (lb_keep g _ h (by simp [SpillLiveness.LKill, hne]))
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · subst hv
      exact .inl (lb_move_src g (by simp [contains_iff.2 ht]))
    · obtain ⟨hm, -, htd⟩ := mem_kill.1 he
      exact .inr ⟨hs, e, hm, hv, lb_keep g _ ht (by simp [SpillLiveness.LKill, htd])⟩

/-- Over `reload first t` with its equation `first = t`, `t` fresh. -/
theorem step_reload {sp : IndexSet} {g : XFunction} {E : List Equation} {X : IndexSet} {first t w : Nat}
    (h : Good sp ({ value := first, temporary := t } :: E) X w) (hne : w ≠ t)
    (hE : ∀ e ∈ E, e.temporary ≠ t) : Good sp E (LB g [.reload first t] X) w := by
  rcases h with h | ⟨hs, e, he, hv, ht⟩
  · exact .inl (lb_keep g _ h (by simp [SpillLiveness.LKill, hne]))
  · simp only [List.mem_cons] at he
    rcases he with rfl | he
    · subst hv
      exact .inl (lb_reload g ht)
    · exact .inr ⟨hs, e, he, hv, lb_keep g _ ht (by simp [SpillLiveness.LKill, hE e he])⟩

theorem il_op (sp : IndexSet) (D g : XFunction) (N age : Nat) (op : X86.Op.operation)
    (args : List Nat) (r : Nat) (hargs : ∀ a ∈ args, a < N) (hr : r < N)
    (hsh : ∀ first rest, args = first :: rest → twoAddress op = true → first = r ∨ r ∉ rest) :
    Run (spillInstruction sp age (.op op args r)) (fun s _ s' => ILc sp D g N (.op op args r) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  have hol : ∀ as r, OpLoad (XInstruction.op op as r) ∧ KeyFinish.coreDest (.op op as r) = some r :=
    fun _ _ => ⟨trivial, rfl⟩
  split
  · rename_i _ first rest htwo
    have hf : first < N := hargs first List.mem_cons_self
    have hrest : ∀ a ∈ rest, a < N := fun a ha => hargs a (List.mem_cons_of_mem _ ha)
    split
    · -- neither spilled
      rename_i hsr hsf
      refine (Run.bind (rl_mapM sp g N rest) fun rest' => Run.bind (run_emitSpill _) fun _ =>
        run_killValue r).mono fun s _ s' ⟨rest', s1, h1, _, s2, h2, h3⟩ => ?_
      subst h2 h3
      intro hI hN
      obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ := h1 hI hrest hN
      refine ⟨fun e he => hI1 e (mem_kill.1 he).1, hs1, R ++ [.op op (first :: rest') r],
        by simp [hc1], ?_, fun L A hA hG w hw => ?_⟩
      · intro pre z post hc hz
        obtain ⟨rfl, rfl⟩ := opShape_mid (P := R) (T := []) (fresh_noOp hf1) (by simp)
          (by simpa using hc) hz
        exact ⟨r, r, rfl, trivial, rfl, .inl ⟨hsr, rfl, rfl⟩⟩
      simp only [liveBefore] at hw
      rw [lb_append]
      rcases mem_lb_def hw with ⟨hrA, hw⟩ | ⟨hw, hne⟩
      · have hrL := good_killed (hG r hrA)
        rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl (fresh_keep hf1 (lb_op_uses g hrL List.mem_cons_self) (by omega))
        · exact hu1 _ (fun a' ha' => lb_op_uses g hrL (List.mem_cons_of_mem _ ha')) w hw
      · refine rl_back hI hf1 he1 (by have := hA w hw; omega) ?_
        refine good_keep _ (by simp [SpillLiveness.LKill, hne]) (fun e he hv ht => ?_) (hG w hw)
        obtain ⟨hm, -, htd⟩ := mem_kill.1 he
        exact ⟨e, hm, hv, rfl, by simp [SpillLiveness.LKill, htd]⟩
    · -- result spilled, first not
      rename_i hsr hsf
      refine (Run.bind (run_spillTemporary r) fun t => Run.bind (rl_mapM sp g N rest) fun rest' =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_killValue r) fun _ =>
        run_rememberValue r t).mono
        fun s _ s' ⟨t, s0, ⟨ht, x0, h0⟩, rest', s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5,
          h6⟩ => ?_
      subst h2 h3 h4 h5 h6 ht
      intro hI hN
      have hs0 : s0.variables.size = s.variables.size + 1 ∧ s0.equations = s.equations ∧
          s0.code = s.code := by subst h0; simp
      have hs0v := hs0.1
      have hI0 : Inv sp s0 := fun e he => by
        rw [hs0.2.1] at he; have := hI e he; exact ⟨by omega, this.2⟩
      obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ := h1 hI0 hrest (by omega)
      refine ⟨fun e he => ?_, by simp; omega, R ++ [.move first s.variables.size,
        .op op (s.variables.size :: rest') s.variables.size, .spill s.variables.size r],
        by simp [hc1, hs0.2.2], ?_, fun L A hA hG w hw => ?_⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨by simp; omega, hsr⟩
        · exact hI1 e (mem_kill.1 he).1
      · intro pre z post hc hz
        obtain ⟨rfl, rfl⟩ := opShape_mid (P := R ++ [.move first s.variables.size])
          (T := [.spill s.variables.size r])
          (fun z hz => by
            rcases List.mem_append.1 hz with hz | hz
            · exact fresh_noOp hf1 z hz
            · simp at hz; subst hz; exact id)
          (by simp [OpLoad]) (by simpa using hc) hz
        exact ⟨r, _, rfl, trivial, rfl, .inr rfl⟩
      have hL5 : s.variables.size ∈ LB g [.op op (s.variables.size :: rest') s.variables.size,
          .spill s.variables.size r] L ∧ ∀ a' ∈ rest', a' ∈ LB g [.op op (s.variables.size :: rest')
            s.variables.size, .spill s.variables.size r] L := by
        refine ⟨lb_def_uses (lb_spill g) List.mem_cons_self, fun a' ha' => ?_⟩
        exact lb_def_uses (lb_spill g) (List.mem_cons_of_mem _ ha')
      have hrest' : ∀ a' ∈ rest', a' ≠ s.variables.size := by
        intro a' ha'
        rcases ho1 a' ha' with h | ⟨e, hm, rfl⟩ | h
        · omega
        · rw [hs0.2.1] at hm; have := (hI e hm).1; omega
        · omega
      have hL3 : first ∈ LB g [.move first s.variables.size, .op op (s.variables.size :: rest')
            s.variables.size, .spill s.variables.size r] L ∧
          ∀ a' ∈ rest', a' ∈ LB g [.move first s.variables.size, .op op (s.variables.size :: rest')
            s.variables.size, .spill s.variables.size r] L := by
        refine ⟨lb_move_mem g hL5.1, fun a' ha' => ?_⟩
        exact liveBefore_keep g _ (hL5.2 a' ha') (by simp [SpillLiveness.LKill, hrest' a' ha'])
      simp only [liveBefore] at hw
      rw [lb_append, ← hs0.2.1]
      rcases mem_lb_def hw with ⟨-, hw⟩ | ⟨hw, hne⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl (fresh_keep hf1 hL3.1 (by omega))
        · exact hu1 _ hL3.2 w hw
      · have hwN := hA w hw
        refine rl_back hI0 hf1 he1 (by omega) ?_
        refine good_keep _ (fun y hy => ?_) (fun e he hv ht => ?_) (hG w hw)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp [SpillLiveness.LKill] <;> omega
        · simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact absurd hv.symm hne
          · obtain ⟨hm, -, htd⟩ := mem_kill.1 he
            have htt : e.temporary ≠ s.variables.size := by
              rcases he1 e hm with ⟨e0, h0, -, h2⟩ | ⟨h1, -, -⟩
              · rw [hs0.2.1] at h0; have := (hI e0 h0).1; omega
              · omega
            refine ⟨e, hm, hv, rfl, fun y hy => ?_⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> simp [SpillLiveness.LKill] <;> omega
    · -- first spilled, result not
      rename_i hsr hsf
      have hrr : r ∉ rest := by
        rcases hsh first rest rfl htwo with h | h
        · subst h; simp_all
        · exact h
      refine (Run.bind (run_killValue r) fun _ => Run.bind (run_rememberValue first r) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (rl_mapM sp g N rest) fun rest' =>
        Run.bind (run_emitSpill _) fun _ => run_killValue r).mono
        fun s _ s' ⟨_, s0, h0, _, s1, h1, _, s2, h2, rest', s3, h3, _, s4, h4, h5⟩ => ?_
      subst h0 h1 h2 h4 h5
      intro hI hN
      have hI2 : Inv sp { s with
          equations := ({ value := first, temporary := r } :: killEquation r s.equations : List Equation)
          code := s.code.push (.move first r) } := by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨by simp; omega, hsf⟩
        · exact hI e (mem_kill.1 he).1
      obtain ⟨hI3, hs3, R, hc3, hf3, he3, ho3, hu3⟩ := h3 hI2 hrest hN
      refine ⟨fun e he => hI3 e (mem_kill.1 he).1, hs3, .move first r :: R ++
        [.op op (r :: rest') r], by simp [hc3], ?_, fun L A hA hG w hw => ?_⟩
      · intro pre z post hc hz
        obtain ⟨rfl, rfl⟩ := opShape_mid (P := .move first r :: R) (T := [])
          (fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            · exact id
            · exact fresh_noOp hf3 z hz)
          (by simp) (by simpa using hc) hz
        exact ⟨r, r, rfl, trivial, rfl, .inl ⟨hsr, rfl, rfl⟩⟩
      have hcode : (XInstruction.move first r :: R ++ [.op op (r :: rest') r]) =
          [.move first r] ++ (R ++ [.op op (r :: rest') r]) := rfl
      rw [hcode, lb_append, lb_append]
      simp only [liveBefore] at hw
      rcases mem_lb_def hw with ⟨hrA, hw⟩ | ⟨hw, hne⟩
      · have hrL := good_killed (hG r hrA)
        rcases List.mem_cons.1 hw with rfl | hw
        · have : r < s.variables.size := by omega
          exact .inl (lb_move_mem g (fresh_keep hf3 (lb_op_uses g hrL List.mem_cons_self) this))
        · exact step_move (hu3 _ (fun a' ha' => lb_op_uses g hrL (List.mem_cons_of_mem _ ha')) w hw)
            (fun h => hrr (h ▸ hw))
      · refine step_move (rl_back hI2 hf3 he3 (by simp; have := hA w hw; omega) ?_) hne
        refine good_keep _ (by simp [SpillLiveness.LKill, hne]) (fun e he hv ht => ?_) (hG w hw)
        obtain ⟨hm, -, htd⟩ := mem_kill.1 he
        exact ⟨e, hm, hv, rfl, by simp [SpillLiveness.LKill, htd]⟩
    · -- both spilled
      rename_i hsr hsf
      refine (Run.bind (run_spillTemporary r) fun t => Run.bind (run_rememberValue first t) fun _ =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (rl_mapM sp g N rest) fun rest' =>
        Run.bind (run_emitSpill _) fun _ => Run.bind (run_emitSpill _) fun _ =>
        Run.bind (run_killValue r) fun _ => Run.bind (run_killValue t) fun _ =>
        run_rememberValue r t).mono
        fun s _ s' ⟨t, s0, ⟨ht, x0, h0⟩, _, s1, h1, _, s2, h2, rest', s3, h3, _, s4, h4, _, s5, h5,
          _, s6, h6, _, s7, h7, h8⟩ => ?_
      subst h1 h2 h4 h5 h6 h7 h8 ht
      intro hI hN
      have hs0 : s0.variables.size = s.variables.size + 1 ∧ s0.equations = s.equations ∧
          s0.code = s.code := by subst h0; simp
      have hs0v := hs0.1
      have hI2 : Inv sp { s0 with
          equations := ({ value := first, temporary := s.variables.size } :: s0.equations : List Equation)
          code := s0.code.push (.reload first s.variables.size) } := by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨by simp; omega, hsf⟩
        · rw [hs0.2.1] at he; exact ⟨by have := (hI e he).1; simp; omega, (hI e he).2⟩
      obtain ⟨hI3, hs3, R, hc3, hf3, he3, ho3, hu3⟩ := h3 hI2 hrest (by simp; omega)
      have hs3' : s0.variables.size ≤ s3.variables.size := hs3
      have hEt : ∀ e ∈ s0.equations, e.temporary ≠ s.variables.size := fun e he => by
        rw [hs0.2.1] at he; have := (hI e he).1; omega
      refine ⟨fun e he => ?_, by simp; omega, .reload first s.variables.size :: R ++
        [.op op (s.variables.size :: rest') s.variables.size, .spill s.variables.size r],
        by simp [hc3, hs0.2.2], ?_, fun L A hA hG w hw => ?_⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨by simp; omega, hsr⟩
        · obtain ⟨he, -, -⟩ := mem_kill.1 he
          exact hI3 e (mem_kill.1 he).1
      · intro pre z post hc hz
        obtain ⟨rfl, rfl⟩ := opShape_mid (P := .reload first s.variables.size :: R)
          (T := [.spill s.variables.size r])
          (fun z hz => by
            rcases List.mem_cons.1 hz with rfl | hz
            · exact id
            · exact fresh_noOp hf3 z hz)
          (by simp [OpLoad]) (by simpa using hc) hz
        exact ⟨r, _, rfl, trivial, rfl, .inr rfl⟩
      have hL5 : s.variables.size ∈ LB g [.op op (s.variables.size :: rest') s.variables.size,
          .spill s.variables.size r] L ∧ ∀ a' ∈ rest', a' ∈ LB g [.op op (s.variables.size :: rest')
            s.variables.size, .spill s.variables.size r] L := by
        refine ⟨lb_def_uses (lb_spill g) List.mem_cons_self, fun a' ha' => ?_⟩
        exact lb_def_uses (lb_spill g) (List.mem_cons_of_mem _ ha')
      have hcode : (XInstruction.reload first s.variables.size :: R ++
          [.op op (s.variables.size :: rest') s.variables.size, .spill s.variables.size r]) =
          [.reload first s.variables.size] ++ (R ++ [.op op (s.variables.size :: rest')
            s.variables.size, .spill s.variables.size r]) := rfl
      rw [hcode, lb_append, lb_append, ← hs0.2.1]
      simp only [liveBefore] at hw
      rcases mem_lb_def hw with ⟨-, hw⟩ | ⟨hw, hne⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl (lb_reload g (fresh_keep hf3 hL5.1 (by simp; omega)))
        · exact step_reload (hu3 _ hL5.2 w hw) (by have := hargs w (List.mem_cons_of_mem _ hw); omega)
            hEt
      · have hwN := hA w hw
        refine step_reload (rl_back hI2 hf3 he3 (by simp; omega) ?_) (by omega) hEt
        refine good_keep _ (fun y hy => ?_) (fun e he hv ht => ?_) (hG w hw)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl <;> simp [SpillLiveness.LKill] <;> omega
        · simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact absurd hv.symm hne
          · obtain ⟨he, -, htt⟩ := mem_kill.1 he
            obtain ⟨hm, -, htd⟩ := mem_kill.1 he
            refine ⟨e, hm, hv, rfl, fun y hy => ?_⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
            rcases hy with rfl | rfl <;> simp [SpillLiveness.LKill] <;> omega
  · exact il_gen sp D g N (fun as r => .op op as r) (fun _ _ _ _ => rfl) (fun _ _ _ => Iff.rfl) hol
      _ r hargs hr

theorem noOp_append {P T : List XInstruction} (hP : ∀ z ∈ P, ¬ OpLoad z) (hT : ∀ z ∈ T, ¬ OpLoad z) :
    ∀ z ∈ P ++ T, ¬ OpLoad z := fun z hz => by
  rcases List.mem_append.1 hz with hz | hz
  · exact hP z hz
  · exact hT z hz

theorem il_load (sp : IndexSet) (D g : XFunction) (N age : Nat) (chunk : memory_chunk)
    (addr : X86.Op.addressing) (args : List Nat) (r : Nat) (hargs : ∀ a ∈ args, a < N) (hr : r < N) :
    Run (spillInstruction sp age (.load chunk addr args r))
      (fun s _ s' => ILc sp D g N (.load chunk addr args r) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  exact il_gen sp D g N (fun as r => .load chunk addr as r) (fun _ _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
    (fun _ _ => ⟨trivial, rfl⟩) args r hargs hr

theorem il_store (sp : IndexSet) (D g : XFunction) (N age : Nat) (chunk : memory_chunk)
    (addr : X86.Op.addressing) (args : List Nat) (src : Nat) (hargs : ∀ a ∈ args, a < N)
    (hs : src < N) :
    Run (spillInstruction sp age (.store chunk addr args src))
      (fun s _ s' => ILc sp D g N (.store chunk addr args src) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (Run.bind (rl_mapM sp g N args) fun args' => Run.bind (rl_one sp g N src) fun u =>
    run_emitSpill _).mono fun s _ s' ⟨args', s1, h1, u, s2, h2, h3⟩ => ?_
  subst h3
  intro hI hN
  obtain ⟨hI1, hs1, R1, hc1, hf1, he1, ho1, hu1⟩ := h1 hI hargs hN
  obtain ⟨hI2, hs2, R2, hc2, hf2, he2, ho2, hu2⟩ := h2 hI1 (by simpa using hs) (by omega)
  refine ⟨hI2, by simp; omega, R1 ++ R2 ++ [.store chunk addr args' u], by simp [hc1, hc2],
    opShape_none (noOp_append (T := [.store chunk addr args' u])
      (noOp_append (fresh_noOp hf1) (fresh_noOp hf2)) (by simp [OpLoad])),
    fun L A hA hG w hw => ?_⟩
  rw [lb_append, lb_append]
  have hL6 : ∀ a' ∈ args', a' ∈ LB g R2 (LB g [.store chunk addr args' u] L) := fun a' ha' =>
    fresh_keep hf2 ((mem_addUses _ _ _).2 (.inr ha')) (out_lt hI hN hs1 (ho1 a' ha'))
  simp only [liveBefore, mem_addUses, mem_insert'] at hw
  rcases hw with (rfl | hw) | hw
  · exact rl_back hI hf1 he1 (by omega) (hu2 _ (fun a' ha' => by
      simp at ha'; subst ha'; exact (mem_addUses _ _ _).2 (.inl (mem_insert'.2 (.inl rfl)))) w
      List.mem_cons_self)
  · refine rl_back hI hf1 he1 (by have := hA w hw; omega) (rl_back hI1 hf2 he2
      (by have := hA w hw; omega) ?_)
    exact Good.mono (fun e he => ⟨e, he, rfl, rfl⟩)
      (fun x hx => (mem_addUses _ _ _).2 (.inl (mem_insert'.2 (.inr hx)))) (hG w hw)
  · exact hu1 _ hL6 w hw

theorem il_cond (sp : IndexSet) (D g : XFunction) (N age : Nat) (cond : X86.Op.condition)
    (args : List Nat) (n1 n2 : Backend.RTL.node) (hargs : ∀ a ∈ args, a < N) :
    Run (spillInstruction sp age (.cond cond args n1 n2))
      (fun s _ s' => ILc sp D g N (.cond cond args n1 n2) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (Run.bind (rl_mapM sp g N args) fun args' => run_emitSpill _).mono
    fun s _ s' ⟨args', s1, h1, h2⟩ => ?_
  subst h2
  intro hI hN
  obtain ⟨hI1, hs1, R1, hc1, hf1, he1, ho1, hu1⟩ := h1 hI hargs hN
  refine ⟨hI1, by simp; omega, R1 ++ [.cond cond args' n1 n2], by simp [hc1],
    opShape_none (noOp_append (T := [.cond cond args' n1 n2]) (fresh_noOp hf1) (by simp [OpLoad])),
    fun L A hA hG w hw => ?_⟩
  rw [lb_append]
  simp only [liveBefore, mem_addUses] at hw
  rcases hw with hw | hw
  · refine rl_back hI hf1 he1 (by have := hA w hw; omega) ?_
    exact Good.mono (fun e he => ⟨e, he, rfl, rfl⟩) (fun x hx => (mem_addUses _ _ _).2 (.inl hx))
      (hG w hw)
  · exact hu1 _ (fun a' ha' => (mem_addUses _ _ _).2 (.inr ha')) w hw

theorem il_jumptable (sp : IndexSet) (D g : XFunction) (N age : Nat) (a : Nat)
    (tbl : List Backend.RTL.node) (ha : a < N) :
    Run (spillInstruction sp age (.jumptable a tbl))
      (fun s _ s' => ILc sp D g N (.jumptable a tbl) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (Run.bind (rl_one sp g N a) fun u => run_emitSpill _).mono
    fun s _ s' ⟨u, s1, h1, h2⟩ => ?_
  subst h2
  intro hI hN
  obtain ⟨hI1, hs1, R1, hc1, hf1, he1, ho1, hu1⟩ := h1 hI (by simpa using ha) hN
  refine ⟨hI1, by simp; omega, R1 ++ [.jumptable u tbl], by simp [hc1],
    opShape_none (noOp_append (T := [.jumptable u tbl]) (fresh_noOp hf1) (by simp [OpLoad])),
    fun L A hA hG w hw => ?_⟩
  rw [lb_append]
  simp only [liveBefore, mem_insert'] at hw
  rcases hw with rfl | hw
  · exact hu1 _ (fun a' ha' => by simp at ha'; subst ha'; exact mem_insert'.2 (.inl rfl)) w
      List.mem_cons_self
  · refine rl_back hI hf1 he1 (by have := hA w hw; omega) ?_
    exact Good.mono (fun e he => ⟨e, he, rfl, rfl⟩) (fun x hx => mem_insert'.2 (.inr hx)) (hG w hw)

theorem il_branch (sp : IndexSet) (D g : XFunction) (N age : Nat) (n : Backend.RTL.node) :
    Run (spillInstruction sp age (.branch n)) (fun s _ s' => ILc sp D g N (.branch n) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (run_emitSpill _).mono fun s _ s' h => ?_
  subst h
  intro hI hN
  exact ⟨hI, Nat.le_refl _, [.branch n], by simp, opShape_none (by simp [OpLoad]),
    fun L A hA hG w hw => hG w hw⟩

theorem il_ret (sp : IndexSet) (D g : XFunction) (N age : Nat) (args : List Nat) :
    Run (spillInstruction sp age (.ret args)) (fun s _ s' => ILc sp D g N (.ret args) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (Run.bind (run_emitSpill _) fun _ => Run.modify _).mono fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
  subst h1 h2
  intro hI hN
  refine ⟨fun e he => by simp at he, Nat.le_refl _, [.ret args], by simp, opShape_none (by simp [OpLoad]),
    fun L A hA hG w hw => .inl ?_⟩
  simp only [liveBefore, mem_setOfList] at hw
  simpa [LB, liveBefore, mem_setOfList] using hw

theorem il_parmove (sp : IndexSet) (D g : XFunction) (N age : Nat) (ss ds : List Nat) (it ft : Nat) :
    Run (spillInstruction sp age (.parmove ss ds it ft))
      (fun s _ s' => ILc sp D g N (.parmove ss ds it ft) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  dsimp only
  refine (Run.bind (run_emitSpill _) fun _ => kills ds).mono fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
  subst h1
  obtain ⟨hc, hv, he⟩ := h2
  intro hI hN
  refine ⟨fun e h => by rw [hv]; exact hI e (he e h).1, by rw [hv]; exact Nat.le_refl _,
    [.parmove ss ds it ft],
    by simp [hc], opShape_none (by simp [OpLoad]), fun L A hA hG w hw => ?_⟩
  simp only [liveBefore, mem_addUses, mem_setRemove] at hw
  rcases hw with ⟨hw, hnd⟩ | hw
  · refine good_keep [.parmove ss ds it ft] (by simp [SpillLiveness.LKill, hnd])
      (fun e h hv ht => ?_) (hG w hw)
    obtain ⟨h1, -, h3⟩ := he e h
    exact ⟨e, h1, hv, rfl, by simp [SpillLiveness.LKill, h3]⟩
  · exact .inl ((mem_addUses _ _ _).2 (.inr hw))

theorem rl_target (sp : IndexSet) (g : XFunction) (n v : Nat) :
    Run (Sum.inl <$> reloadValue sp v : SpillM (Sum Nat ident))
      (fun s t s1 => ∃ u, t = .inl u ∧ RLR sp g n [v] s [u] s1) := by
  rw [← bind_pure_comp]
  exact (Run.bind (rl_one sp g n v) fun _ => Run.pure _).mono
    fun s _ s' ⟨u, s1, h1, h2, h3⟩ => by subst h3; exact ⟨u, h2, h1⟩

theorem inv_nil (sp : IndexSet) (s : SpillState) : Inv sp { s with equations := [] } :=
  fun e he => by simp at he

theorem il_call (sp : IndexSet) (D g : XFunction) (N age : Nat) (sg : signature)
    (tgt : Sum Nat ident) (args rs : List Nat) (htg : ∀ v ∈ targetUses tgt, v < N)
    (hargs : ∀ a ∈ args, a < N) :
    Run (spillInstruction sp age (.call sg tgt args rs))
      (fun s _ s' => ILc sp D g N (.call sg tgt args rs) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  cases tgt with
  | inl v =>
      dsimp only
      have hv : v < N := htg v (by simp [targetUses])
      refine (Run.bind (Run.modify _) fun _ => Run.bind (rl_target sp g N v) fun t =>
        Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
        fun s _ s' ⟨_, s0, h0, t, s1, ⟨u, ht, h1⟩, _, s2, h2, h3⟩ => ?_
      subst h0 h2 h3 ht
      intro hI hN
      obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ :=
        h1 (inv_nil sp s) (by simpa using hv) (by simpa using hN)
      simp only at hs1 hc1 hf1
      refine ⟨inv_nil sp _, by simpa using hs1, R ++ [.call sg (.inl u) args rs], by simp [hc1],
        opShape_none (noOp_append (T := [.call sg (.inl u) args rs]) (fresh_noOp hf1)
          (by simp [OpLoad])), fun L A hA hG w hw => .inl ?_⟩
      rw [lb_append]
      simp only [liveBefore, targetUses, mem_addUses, mem_setRemove, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with ⟨hw, hnr⟩ | hw | rfl
      · exact fresh_keep hf1 ((mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2
          ⟨good_nil (hG w hw), hnr⟩))) (by have := hA w hw; omega)
      · exact fresh_keep hf1 ((mem_addUses _ _ _).2 (.inr (List.mem_append_left _ hw)))
          (by have := hargs w hw; omega)
      · exact good_nil (hu1 _ (fun a' ha' => by
          simp at ha'; subst ha'
          exact (mem_addUses _ _ _).2 (.inr (by simp [targetUses]))) w List.mem_cons_self)
  | inr sym =>
      dsimp only
      refine (Run.bind (Run.modify _) fun _ => Run.bind (Run.pure _) fun t =>
        Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
        fun s _ s' ⟨_, s0, h0, t, s1, ⟨ht, h1⟩, _, s2, h2, h3⟩ => ?_
      subst h0 h1 h2 h3 ht
      intro hI hN
      refine ⟨inv_nil sp _, by simp, [.call sg (.inr sym) args rs], by simp,
        opShape_none (by simp [OpLoad]), fun L A hA hG w hw => .inl ?_⟩
      simp only [liveBefore, targetUses, mem_addUses, mem_setRemove, List.mem_append,
        List.not_mem_nil, or_false] at hw
      rcases hw with ⟨hw, hnr⟩ | hw
      · exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨good_nil (hG w hw), hnr⟩))
      · exact (mem_addUses _ _ _).2 (.inr (List.mem_append_left _ hw))

theorem il_tailcall (sp : IndexSet) (D g : XFunction) (N age : Nat) (sg : signature)
    (tgt : Sum Nat ident) (args : List Nat) (htg : ∀ v ∈ targetUses tgt, v < N)
    (hargs : ∀ a ∈ args, a < N) :
    Run (spillInstruction sp age (.tailcall sg tgt args))
      (fun s _ s' => ILc sp D g N (.tailcall sg tgt args) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  cases tgt with
  | inl v =>
      dsimp only
      have hv : v < N := htg v (by simp [targetUses])
      refine (Run.bind (Run.modify _) fun _ => Run.bind (rl_target sp g N v) fun t =>
        Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
        fun s _ s' ⟨_, s0, h0, t, s1, ⟨u, ht, h1⟩, _, s2, h2, h3⟩ => ?_
      subst h0 h2 h3 ht
      intro hI hN
      obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ :=
        h1 (inv_nil sp s) (by simpa using hv) (by simpa using hN)
      simp only at hs1 hc1 hf1
      refine ⟨inv_nil sp _, by simpa using hs1, R ++ [.tailcall sg (.inl u) args], by simp [hc1],
        opShape_none (noOp_append (T := [.tailcall sg (.inl u) args]) (fresh_noOp hf1)
          (by simp [OpLoad])), fun L A hA hG w hw => .inl ?_⟩
      rw [lb_append]
      simp only [liveBefore, targetUses, mem_setOfList, List.mem_append,
        List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact fresh_keep hf1 ((mem_setOfList _ _).2 (List.mem_append_left _ hw))
          (by have := hargs w hw; omega)
      · exact good_nil (hu1 _ (fun a' ha' => by
          simp at ha'; subst ha'
          exact (mem_setOfList _ _).2 (by simp [targetUses])) w List.mem_cons_self)
  | inr sym =>
      dsimp only
      refine (Run.bind (Run.modify _) fun _ => Run.bind (Run.pure _) fun t =>
        Run.bind (run_emitSpill _) fun _ => Run.modify _).mono
        fun s _ s' ⟨_, s0, h0, t, s1, ⟨ht, h1⟩, _, s2, h2, h3⟩ => ?_
      subst h0 h1 h2 h3 ht
      intro hI hN
      refine ⟨inv_nil sp _, by simp, [.tailcall sg (.inr sym) args], by simp,
        opShape_none (by simp [OpLoad]), fun L A hA hG w hw => .inl ?_⟩
      simpa [LB, liveBefore, targetUses, mem_setOfList] using hw

/-! ### Builtins -/

theorem mem_lb_builtin {f : XFunction} {ef : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat} {A : IndexSet} {w : Nat} (h : w ∈ liveBefore f (.builtin ef args res) A) :
    (w ∈ A ∧ w ∉ params_of_builtin_res res) ∨
      (w ∈ params_of_builtin_args args ∧ ∀ k t ty, ef ≠ .EF_debug k t ty) := by
  cases ef <;> simp only [liveBefore, mem_addUses, mem_setRemove] at h <;>
    first
    | exact .inl h
    | (rcases h with h | h
       · exact .inl h
       · exact .inr ⟨h, fun _ _ _ => nofun⟩)

theorem lb_builtin_keep (g : XFunction) {ef : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat} {X : IndexSet} {w : Nat} (hw : w ∈ X)
    (hn : w ∉ params_of_builtin_res res) : w ∈ liveBefore g (.builtin ef args res) X :=
  liveBefore_keep g _ hw (by simpa [SpillLiveness.LKill] using hn)

theorem lb_builtin_use (g : XFunction) {ef : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat} {X : IndexSet} {w : Nat} (hef : ∀ k t ty, ef ≠ .EF_debug k t ty)
    (hw : w ∈ params_of_builtin_args args) : w ∈ liveBefore g (.builtin ef args res) X := by
  cases ef <;> simp only [liveBefore, mem_addUses] <;> first
    | exact .inr hw
    | exact absurd rfl (hef _ _ _)

theorem lb_spills (g : XFunction) {P : List Nat} {after : List XInstruction}
    (ha : ∀ y ∈ after, ∃ t v, y = .spill t v ∧ v ∈ P) {X : IndexSet} {w : Nat} (hw : w ∈ X)
    (hn : w ∉ P) : w ∈ LB g after X :=
  lb_keep g after hw fun y hy => by
    obtain ⟨t, v, rfl, hv⟩ := ha y hy
    simp only [SpillLiveness.LKill]
    rintro rfl; exact hn hv

theorem spills_noOp {P : List Nat} {after : List XInstruction}
    (ha : ∀ y ∈ after, ∃ t v, y = .spill t v ∧ v ∈ P) : ∀ z ∈ after, ¬ OpLoad z := fun z hz => by
  obtain ⟨t, v, rfl, -⟩ := ha z hz
  exact id

/-- Annotations and debug information: no reloads, only the result is saved. -/
theorem il_bsave (sp : IndexSet) (D g : XFunction) (N : Nat) (ef : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (hres : ∀ v ∈ params_of_builtin_res res, v < N) :
    Run (do
        let p ← saveBuiltin sp res
        emitSpill (.builtin ef args p.1)
        p.2.forM emitSpill) (fun s _ s' => ILc sp D g N (.builtin ef args res) s s') := by
  refine (Run.bind (sb sp res) fun p => Run.bind (run_emitSpill _) fun _ => run_forM_emit p.2).mono
    fun s _ s' ⟨p, s1, h1, _, s2, h2, h3⟩ => ?_
  subst h2 h3
  intro hI hN
  obtain ⟨hI1, hc1, hs1, he1, hr1, ha1⟩ := h1 hI
  refine ⟨hI1, by simpa using hs1, .builtin ef args p.1 :: p.2, by simp [hc1],
    opShape_none fun z hz => ?_, fun L A hA hG w hw => ?_⟩
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact id
    · exact spills_noOp ha1 z hz
  have hres' : ∀ x, x < s.variables.size → x ∉ params_of_builtin_res res →
      x ∉ params_of_builtin_res p.1 := fun x hx hn hp => by
    rcases hr1 x hp with h | h
    · exact hn h
    · omega
  rcases mem_lb_builtin hw with ⟨hw, hn⟩ | ⟨hw, hef⟩
  · have hwN := hA w hw
    refine good_keep (.builtin ef args p.1 :: p.2) (fun y hy => ?_) (fun e he hv ht => ?_) (hG w hw)
    · rcases List.mem_cons.1 hy with rfl | hy
      · simpa [SpillLiveness.LKill] using hres' w (by omega) hn
      · obtain ⟨t, v, rfl, hv⟩ := ha1 y hy
        simp only [SpillLiveness.LKill]; rintro rfl; exact hn hv
    · rcases he1 e he with ⟨hm, hnv, hnt⟩ | hv'
      · refine ⟨e, hm, hv, rfl, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa [SpillLiveness.LKill] using hres' _ (hI e hm).1 hnt
        · obtain ⟨t, v, rfl, hv⟩ := ha1 y hy
          simp only [SpillLiveness.LKill]; rintro rfl; exact hnt hv
      · exact absurd (hv ▸ hv') hn
  · exact .inl (lb_builtin_use g hef hw)

/-- Killing equations first keeps `ILc`: fewer equations, same code and variables. -/
theorem il_kills {sp : IndexSet} {D g : XFunction} {N : Nat} {x : XInstruction} (ds : List Nat)
    {m : SpillM Unit} (h : Run m (fun s _ s' => ILc sp D g N x s s')) :
    Run (do ds.forM killValue; m) (fun s _ s' => ILc sp D g N x s s') := by
  refine (Run.bind (kills ds) fun _ => h).mono fun s _ s' ⟨_, s0, h0, h1⟩ => ?_
  obtain ⟨hc, hv, he⟩ := h0
  intro hI hN
  have hI0 : Inv sp s0 := fun e hm => by
    rw [hv]; exact hI e (he e hm).1
  obtain ⟨hI', hs', c, hcode, hsh, hg⟩ := h1 hI0 (by rw [hv]; exact hN)
  refine ⟨hI', by rw [← hv]; exact hs', c, by rw [hcode, hc], hsh, fun L A hA hG w hw => ?_⟩
  exact Good.mono (fun e hm => ⟨e, (he e hm).1, rfl, rfl⟩) (Sub.refl _) (hg L A hA hG w hw)

theorem bgen_core {sp : IndexSet} {D g : XFunction} {N : Nat} {ef : external_function}
    (hef : ∀ k t ty, ef ≠ .EF_debug k t ty) {args : List (builtin_arg Nat)} {res : builtin_res Nat}
    (hargs : ∀ v ∈ params_of_builtin_args args, v < N)
    {s s0 s1 s2 s' : SpillState} {args' : List (builtin_arg Nat)}
    {p : builtin_res Nat × List XInstruction} (hI : Inv sp s) (hN : N ≤ s.variables.size)
    (hI0 : Inv sp s0) (hv0 : s0.variables = s.variables) (hc0 : s0.code = s.code)
    (he0 : s0.equations = s.equations ∨ s0.equations = [])
    (h1 : RLR sp g N (params_of_builtin_args args) s0 (params_of_builtin_args args') s1)
    (h2 : SBR sp res s1 p s2) (hv5 : s'.variables = s2.variables)
    (hc5 : s'.code = (s2.code.push (.builtin ef args' p.1)) ++ p.2.toArray)
    (he5 : s'.equations = s2.equations ∨ s'.equations = []) :
    ILc sp D g N (.builtin ef args res) s s' := by
  intro _ _
  obtain ⟨hI1, hs1, R, hc1, hf1, he1, ho1, hu1⟩ := h1 hI0 hargs (by rw [hv0]; exact hN)
  obtain ⟨hI2, hc2, hs2, he2, hr2, ha2⟩ := h2 hI1
  have hI' : Inv sp s' := by
    rcases he5 with h | h
    · intro e he; rw [hv5]; exact hI2 e (h ▸ he)
    · intro e he; rw [h] at he; cases he
  have hsz0 : s0.variables.size = s.variables.size := by rw [hv0]
  have hsz5 : s'.variables.size = s2.variables.size := by rw [hv5]
  refine ⟨hI', by omega, R ++ (.builtin ef args' p.1 :: p.2),
    by rw [hc5]; simp [hc2, hc1, hc0], opShape_none (noOp_append (fresh_noOp hf1) fun z hz => ?_),
    fun L A hA hG w hw => ?_⟩
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact id
    · exact spills_noOp ha2 z hz
  have hres' : ∀ x, x < s1.variables.size → x ∉ params_of_builtin_res res →
      x ∉ params_of_builtin_res p.1 := fun x hx hn hp => by
    rcases hr2 x hp with h | h
    · exact hn h
    · omega
  have back : Good sp s0.equations (LB g R (LB g (.builtin ef args' p.1 :: p.2) L)) w →
      Good sp s.equations (LB g R (LB g (.builtin ef args' p.1 :: p.2) L)) w := fun h => by
    rcases he0 with he0 | he0
    · rwa [he0] at h
    · rw [he0] at h; exact .inl (good_nil h)
  rw [lb_append]
  rcases mem_lb_builtin hw with ⟨hw, hn⟩ | ⟨hw, -⟩
  · have hwN := hA w hw
    refine back (rl_back hI0 hf1 he1 (by omega) ?_)
    rcases he5 with he5 | he5
    · refine good_keep (.builtin ef args' p.1 :: p.2) (fun y hy => ?_) (fun e he hv ht => ?_)
        (he5 ▸ hG w hw)
      · rcases List.mem_cons.1 hy with rfl | hy
        · simpa [SpillLiveness.LKill] using hres' w (by omega) hn
        · obtain ⟨t, v, rfl, hv⟩ := ha2 y hy
          simp only [SpillLiveness.LKill]; rintro rfl; exact hn hv
      · rcases he2 e he with ⟨hm, hnv, hnt⟩ | hv'
        · refine ⟨e, hm, hv, rfl, fun y hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · simpa [SpillLiveness.LKill] using hres' _ (hI1 e hm).1 hnt
          · obtain ⟨t, v, rfl, hv⟩ := ha2 y hy
            simp only [SpillLiveness.LKill]; rintro rfl; exact hnt hv
        · exact absurd (hv ▸ hv') hn
    · have hwL := good_nil (he5 ▸ hG w hw)
      exact .inl (lb_builtin_keep g (lb_spills g ha2 hwL hn) (hres' w (by omega) hn))
  · exact back (hu1 _ (fun a' ha' => lb_builtin_use g hef ha') w hw)

/-- Other builtins: the arguments are reloaded, around clears for inline assembly and memcpy. -/
theorem il_bgen (sp : IndexSet) (D g : XFunction) (N : Nat) (ef : external_function)
    (hef : ∀ k t ty, ef ≠ .EF_debug k t ty) (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (hargs : ∀ v ∈ params_of_builtin_args args, v < N) :
    Run (do
        if clearsAroundBuiltin ef then
          modify fun state : SpillState => { state with equations := [] }
        let arguments ← args.mapM (reloadBuiltin sp)
        let p ← saveBuiltin sp res
        emitSpill (.builtin ef arguments p.1)
        p.2.forM emitSpill
        if clearsAroundBuiltin ef then
          modify fun state : SpillState => { state with equations := [] })
      (fun s _ s' => ILc sp D g N (.builtin ef args res) s s') := by
  dsimp only
  cases hcl : clearsAroundBuiltin ef
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (Run.bind (rl_builtins sp g N args) fun args' => Run.bind (sb sp res) fun p =>
      Run.bind (run_emitSpill _) fun _ => Run.bind (run_forM_emit p.2) fun _ => Run.pure _).mono
      fun s _ s' ⟨args', s1, h1, p, s2, h2, _, s3, h3, _, s4, h4, _, h5⟩ => ?_
    subst h3 h4 h5
    intro hI hN
    exact bgen_core hef hargs hI hN hI rfl rfl (.inl rfl) h1 h2 rfl rfl (.inl rfl) hI hN
  · simp only [↓reduceIte]
    refine (Run.bind (Run.modify _) fun _ => Run.bind (rl_builtins sp g N args) fun args' =>
      Run.bind (sb sp res) fun p => Run.bind (run_emitSpill _) fun _ =>
      Run.bind (run_forM_emit p.2) fun _ => Run.modify _).mono
      fun s _ s' ⟨_, s0, h0, args', s1, h1, p, s2, h2, _, s3, h3, _, s4, h4, h5⟩ => ?_
    subst h0 h3 h4 h5
    intro hI hN
    exact bgen_core hef hargs hI hN (inv_nil sp s) rfl rfl (.inr rfl) h1 h2 rfl rfl (.inr rfl) hI hN

theorem il_builtin (sp : IndexSet) (D g : XFunction) (N age : Nat) (ef : external_function)
    (args : List (builtin_arg Nat)) (res : builtin_res Nat)
    (hres : ∀ v ∈ params_of_builtin_res res, v < N)
    (hargs : ∀ v ∈ params_of_builtin_args args, v < N) :
    Run (spillInstruction sp age (.builtin ef args res))
      (fun s _ s' => ILc sp D g N (.builtin ef args res) s s') := by
  unfold spillInstruction
  refine il_trim ?_
  cases ef <;> dsimp only
  case EF_annot => exact il_bsave sp D g N _ args res hres
  case EF_debug => exact il_kills _ (il_bsave sp D g N _ args res hres)
  all_goals exact il_bgen sp D g N _ (by intro _ _ _ h; cases h) args res hargs

/-- **One instruction.** Rewriting `x` keeps alive what `x` reads, through the equations. -/
theorem il (sp : IndexSet) (D g : XFunction) (N age : Nat) (x : XInstruction)
    (hwf : ∀ v ∈ instrVars x, v < N)
    (hsh : ∀ op first rest r, x = .op op (first :: rest) r → twoAddress op = true →
      first = r ∨ r ∉ rest)
    (hfs : ∀ a < N, fixedStack g a = fixedStack D a) :
    Run (spillInstruction sp age x) (fun s _ s' => ILc sp D g N x s s') := by
  cases x with
  | move a d =>
      have ha : a < N := hwf a (by simp [instrVars])
      exact il_move sp D g N age a d ha (hfs a ha)
  | reload a d =>
      unfold spillInstruction
      refine il_trim ?_
      exact Run.throw _ _
  | spill a d =>
      unfold spillInstruction
      refine il_trim ?_
      exact Run.throw _ _
  | parmove ss ds it ft => exact il_parmove sp D g N age ss ds it ft
  | op op args r =>
      exact il_op sp D g N age op args r (fun a ha => hwf a (by simp [instrVars, ha]))
        (hwf r (by simp [instrVars])) (fun first rest h ht => hsh op first rest r (by rw [h]) ht)
  | load chunk addr args r =>
      exact il_load sp D g N age chunk addr args r (fun a ha => hwf a (by simp [instrVars, ha]))
        (hwf r (by simp [instrVars]))
  | store chunk addr args src =>
      exact il_store sp D g N age chunk addr args src (fun a ha => hwf a (by simp [instrVars, ha]))
        (hwf src (by simp [instrVars]))
  | call sg tgt args rs =>
      exact il_call sp D g N age sg tgt args rs (fun v hv => hwf v (by simp [instrVars, hv]))
        (fun a ha => hwf a (by simp [instrVars, ha]))
  | tailcall sg tgt args =>
      exact il_tailcall sp D g N age sg tgt args (fun v hv => hwf v (by simp [instrVars, hv]))
        (fun a ha => hwf a (by simp [instrVars, ha]))
  | builtin ef args res =>
      exact il_builtin sp D g N age ef args res (fun v hv => hwf v (by simp [instrVars, hv]))
        (fun v hv => hwf v (by simp [instrVars, hv]))
  | branch n => exact il_branch sp D g N age n
  | cond c args n1 n2 =>
      exact il_cond sp D g N age c args n1 n2 (fun a ha => hwf a (by simp [instrVars, ha]))
  | jumptable a tbl => exact il_jumptable sp D g N age a tbl (hwf a (by simp [instrVars]))
  | ret args => exact il_ret sp D g N age args

/-! ## Blocks -/

/-- **One step.** In an isolating block the step clears the equations around the instruction,
which only removes equations. -/
theorem il_step (sp : IndexSet) (D g : XFunction) (N age : Nat) (st : Bool) (x : XInstruction)
    (hwf : ∀ v ∈ instrVars x, v < N)
    (hsh : ∀ op first rest r, x = .op op (first :: rest) r → twoAddress op = true →
      first = r ∨ r ∉ rest)
    (hfs : ∀ a < N, fixedStack g a = fixedStack D a) :
    Run (spillStep sp age st x) (fun s _ s' => ILc sp D g N x s s') := by
  cases st
  · exact il sp D g N age x hwf hsh hfs
  · refine (Run.bind (Run.modify _) fun _ => Run.bind (il sp D g N age x hwf hsh hfs) fun _ =>
      Run.modify _).mono fun s _ s' ⟨_, s1, h1, _, s2, h2, h3⟩ => ?_
    subst h1 h3
    intro hI hN
    obtain ⟨-, hs2, c, hc, hsh2, hg⟩ := h2 (inv_nil sp s) hN
    refine ⟨inv_nil sp s2, hs2, c, hc, hsh2, fun L A hA hG w hw => ?_⟩
    exact Good.mono (fun e he => by cases he) (Sub.refl _) (hg L A hA
      (fun u hu => Good.mono (fun e he => by cases he) (Sub.refl _) (hG u hu)) w hw)

theorem lb_lt (D : XFunction) {N : Nat} : ∀ (xs : List XInstruction),
    (∀ x ∈ xs, ∀ v ∈ instrVars x, v < N) → ∀ {A : IndexSet}, (∀ w ∈ A, w < N) →
      ∀ w ∈ LB D xs A, w < N
  | [], _, _, hA, w, hw => hA w hw
  | x :: xs, hx, A, hA, w, hw => by
      rcases liveBefore_contains D x _ w (contains_iff.2 hw) with h | h
      · exact lb_lt D xs (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hA w (contains_iff.1 h)
      · exact hx x List.mem_cons_self w (TraceConflicts.uses_instrVars h)

/-- What rewriting a list of instructions gives: `ILc` for the list. -/
def BLc (sp : IndexSet) (D g : XFunction) (N : Nat) (xs : List XInstruction) (s s' : SpillState) :
    Prop :=
  Inv sp s → N ≤ s.variables.size →
    Inv sp s' ∧ s.variables.size ≤ s'.variables.size ∧ ∃ c, s'.code.toList = s.code.toList ++ c ∧
      ∀ (L A : IndexSet), (∀ w ∈ A, w < N) → (∀ w ∈ A, Good sp s'.equations L w) →
        ∀ w ∈ LB D xs A, Good sp s.equations (LB g c L) w

theorem bl (sp : IndexSet) (D g : XFunction) (N age : Nat) (st : Bool)
    (hfs : ∀ a < N, fixedStack g a = fixedStack D a) :
    ∀ xs : List XInstruction, (∀ x ∈ xs, ∀ v ∈ instrVars x, v < N) →
      (∀ x ∈ xs, ∀ op first rest r, x = .op op (first :: rest) r → twoAddress op = true →
        first = r ∨ r ∉ rest) →
      Run (xs.forM (spillStep sp age st)) (fun s _ s' => BLc sp D g N xs s s')
  | [], _, _ => (Run.pure _).mono fun s _ s' ⟨_, h⟩ => by
      subst h
      exact fun hI _ => ⟨hI, Nat.le_refl _, [], by simp, fun L A _ hG w hw => hG w hw⟩
  | x :: xs, hv, hs => by
      unfold List.forM
      refine (Run.bind (il_step sp D g N age st x (hv x List.mem_cons_self) (hs x List.mem_cons_self) hfs)
        fun _ => bl sp D g N age st hfs xs (fun y hy => hv y (List.mem_cons_of_mem _ hy))
          (fun y hy => hs y (List.mem_cons_of_mem _ hy))).mono
        fun s _ s' ⟨_, s1, h1, h2⟩ => ?_
      intro hI hN
      obtain ⟨hI1, hs1, c1, hc1, -, hg1⟩ := h1 hI hN
      obtain ⟨hI2, hs2, c2, hc2, hg2⟩ := h2 hI1 (by omega)
      refine ⟨hI2, by omega, c1 ++ c2, by rw [hc2, hc1, List.append_assoc], fun L A hA hG w hw => ?_⟩
      rw [lb_append]
      exact hg1 _ _ (lb_lt D xs (fun y hy => hv y (List.mem_cons_of_mem _ hy)) hA)
        (hg2 L A hA hG) w hw

/-! ## Spill rounds -/

theorem fixedStack_ext {O F : XFunction} (h : XTLFixed.Ext O.variables F.variables) :
    ∀ a < O.variables.size, fixedStack F a = fixedStack O a := by
  intro a ha
  simp only [fixedStack, variableInfo, h.2.1 a ha]

theorem cfg_succ {F O : XFunction} (h : SameCFG F.blocks O.blocks) {i : Nat}
    {bF b : XBlock} (hF : F.blocks[i]? = some bF) (hO : O.blocks[i]? = some b) :
    bF.successors = b.successors := by
  have := h i
  rw [hF, hO] at this
  simp only [Option.map_some, Option.some.injEq, blockShape, Prod.mk.injEq] at this
  exact this.2.1

/-- The incoming-equation invariant: temporaries are variables, values are spilled. -/
def PInv (sp : IndexSet) (E : List Equation) (n : Nat) : Prop :=
  ∀ e ∈ E, e.temporary < n ∧ sp.contains e.value = true

section Transfer

variable {O F : XFunction} {sp : IndexSet} {round n : Nat} {LF : Liveness}

/-- The spill round's runs, with the invariant. -/
def Runs (O F : XFunction) (sp : IndexSet) (round : Nat) (rec : Nat → SpillState × SpillState) :
    Prop :=
  ∀ j, j < O.blocks.size →
    Ran O F sp (SpillTraversal.roundAge round) j (rec j) ∧
    ((rec j).1.equations = [] ∨
      (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
        (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations)) ∧
    PInv sp (rec j).1.equations (rec j).1.variables.size

theorem runs_exist (h : insertSpills O sp round = .ok (F, n)) (hpred : PredWF O)
    (hwf : XWellFormed O) (hsh : LTLReady.EmitShape O) :
    ∃ rec, F.blocks.size = O.blocks.size ∧ Runs O F sp round rec := by
  have hfs := fixedStack_ext (XTLFixed.insertSpills_ext h)
  refine insertSpills_incomingN (PInv sp) (fun E n m hP hnm e he => ⟨by have := (hP e he).1; omega,
    (hP e he).2⟩) (fun _ e he => by cases he) (fun j b hb s0 s1 hs0 _ hP hrun => ?_) hpred h
  have hmem : b ∈ O.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have hb' := hwf.2 b hmem
  obtain ⟨hI1, -⟩ := bl sp O F O.variables.size _ _ hfs b.instructions
    (fun x hx => (hb'.2 x hx).1)
    (fun x hx op first rest r hxe ht => by
      have := hsh b hmem x hx
      subst hxe
      exact this ht) s0 () s1 hrun hP hs0
  exact hI1

/-- From a successor's start to the block's end: equations reach a block only from its unique
predecessor. -/
theorem bnd {rec : Nat → SpillState × SpillState} (hr : Runs O F sp round rec) (hpred : PredWF O)
    (hpf : PostFixpoint F LF) (hcfg : SameCFG F.blocks O.blocks) {i k : Nat}
    {b : XBlock} (hb : O.blocks[i]? = some b) (hk : k ∈ b.successors) {bF : XBlock}
    (hbF : F.blocks[i]? = some bF) (hkb : ∃ bk, O.blocks[k]? = some bk) {v : Nat}
    (h : Good sp (rec k).1.equations (LF.before[k]?.getD {}) v) :
    Good sp (rec i).2.equations (LF.after[i]?.getD {}) v := by
  have hsub : Sub (LF.before[k]?.getD {}) (LF.after[i]?.getD {}) :=
    (hpf i bF hbF).1 k (by rw [cfg_succ hcfg hbF hb]; exact hk)
  obtain ⟨bk, hbk⟩ : ∃ bk, O.blocks[k]? = some bk := hkb
  have hkO : k < O.blocks.size := (Array.getElem?_eq_some_iff.1 hbk).1
  obtain ⟨-, hin, -⟩ := hr k hkO
  rcases hin with he | ⟨hs, p, bp, hbp, hkp, -, he⟩
  · rw [he] at h; exact .inl (hsub v (good_nil h))
  · have h1 := hpred i b hb k hk bk hbk
    have h2 := hpred p bp hbp k hkp bk hbk
    have hlen : bk.predecessors.length = 1 := by
      simpa [SpillTraversal.Single, hbk] using hs
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
    rw [ha, List.mem_singleton] at h1 h2
    subst h1 h2
    rw [he] at h
    exact Good.mono (fun e he => ⟨e, he, rfl, rfl⟩) hsub h

theorem liveB_block {f : XFunction} {j w : Nat} (h : LiveLeast.LiveB f j w) :
    ∃ b, f.blocks[j]? = some b := by
  cases h with
  | step _ b hb => exact ⟨b, hb⟩

/-- **Transfer.** What is live at the start of a block of the original (inductively) is `Good`
at the start of its rewriting: live, or spilled with a live temporary of an incoming equation. -/
theorem transfer {rec : Nat → SpillState × SpillState} (hr : Runs O F sp round rec)
    (hpred : PredWF O) (hwf : XWellFormed O) (hsh : LTLReady.EmitShape O)
    (hfs : ∀ a < O.variables.size, fixedStack F a = fixedStack O a) (hpf : PostFixpoint F LF)
    (hcfg : SameCFG F.blocks O.blocks) :
    ∀ j w, LiveLeast.LiveB O j w → Good sp (rec j).1.equations (LF.before[j]?.getD {}) w := by
  intro j w h
  induction h with
  | step i b hb S succ hsucc hS v hv ih =>
      have hiO : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
      obtain ⟨⟨b0, bF, hb0, hbF, hc0, hrun, hins, hs0, -, -⟩, -, hP⟩ := hr i hiO
      rw [hb] at hb0; cases hb0
      have hmem : b ∈ O.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
      obtain ⟨-, -, c, hc, hg⟩ := bl sp O F O.variables.size _ _ hfs b.instructions
        (fun x hx => ((hwf.2 b hmem).2 x hx).1)
        (fun x hx op first rest r hxe ht => by
          have := hsh b hmem x hx
          subst hxe
          exact this ht) (rec i).1 () (rec i).2 hrun hP hs0
      rw [hc0] at hc
      simp only [Array.toList_empty, List.nil_append] at hc
      have hg' := hg (LF.after[i]?.getD {}) S (fun u hu => liveB_lt hwf (hS u hu))
        (fun u hu => bnd hr hpred hpf hcfg hb (hsucc u hu) hbF (liveB_block (hS u hu)) (ih u hu)) v hv
      rw [← hc, ← hins] at hg'
      exact Good.mono (fun e he => ⟨e, he, rfl, rfl⟩) (hpf i bF hbF).2 hg'

/-- **Transfer at a point**, the general form: in the rewriting of block `i` of the original,
cut after `pre`, a value live after `pre` in the original (towards live-out values `S`) is
`Good` at the cut, with the equations of the spill state there. -/
theorem transfer_at {rec : Nat → SpillState × SpillState} (hr : Runs O F sp round rec)
    (hpred : PredWF O) (hwf : XWellFormed O) (hsh : LTLReady.EmitShape O)
    (hfs : ∀ a < O.variables.size, fixedStack F a = fixedStack O a) (hpf : PostFixpoint F LF)
    (hcfg : SameCFG F.blocks O.blocks) {i : Nat} {b : XBlock} (hb : O.blocks[i]? = some b)
    {pre suf : List XInstruction} (hsplit : b.instructions = pre ++ suf) :
    ∃ s1 bF, F.blocks[i]? = some bF ∧
      (pre.forM (spillStep sp (SpillTraversal.roundAge round) (touchesOutside b))).run (rec i).1 =
        .ok ((), s1) ∧
      (suf.forM (spillStep sp (SpillTraversal.roundAge round) (touchesOutside b))).run s1 =
        .ok ((), (rec i).2) ∧
      Inv sp s1 ∧ ∃ c, bF.instructions = s1.code.toList ++ c ∧
      ∀ S : IndexSet, (∀ v ∈ S, LiveLeast.LiveA O i v) →
        ∀ w ∈ LB O suf S, Good sp s1.equations (LB F c (LF.after[i]?.getD {})) w := by
  have hiO : i < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
  obtain ⟨⟨b0, bF, hb0, hbF, hc0, hrun, hins, hs0, -, -⟩, -, hP⟩ := hr i hiO
  rw [hb] at hb0; cases hb0
  have hmem : b ∈ O.blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have hv : ∀ x ∈ b.instructions, ∀ v ∈ instrVars x, v < O.variables.size :=
    fun x hx => ((hwf.2 b hmem).2 x hx).1
  have hs : ∀ x ∈ b.instructions, ∀ op first rest r, x = .op op (first :: rest) r →
      twoAddress op = true → first = r ∨ r ∉ rest := fun x hx op first rest r hxe ht => by
    have := hsh b hmem x hx
    subst hxe
    exact this ht
  rw [hsplit] at hrun hv hs
  obtain ⟨s1, h1, h2⟩ := OperandChainsProof.forM_run_append pre hrun
  obtain ⟨hI1, hs1, -⟩ := bl sp O F O.variables.size _ _ hfs pre
    (fun x hx => hv x (List.mem_append_left _ hx)) (fun x hx => hs x (List.mem_append_left _ hx))
    (rec i).1 () s1 h1 hP hs0
  obtain ⟨-, -, c, hc, hg⟩ := bl sp O F O.variables.size _ _ hfs suf
    (fun x hx => hv x (List.mem_append_right _ hx)) (fun x hx => hs x (List.mem_append_right _ hx))
    s1 () (rec i).2 h2 hI1 (by omega)
  refine ⟨s1, bF, hbF, h1, h2, hI1, c, by rw [hins, hc], fun S hS w hw => ?_⟩
  refine hg _ S (fun u hu => ?_) (fun u hu => ?_) w hw
  · obtain ⟨b', hb', k, hk, hl⟩ := hS u hu
    exact liveB_lt hwf hl
  · obtain ⟨b', hb', k, hk, hl⟩ := hS u hu
    rw [hb] at hb'; cases hb'
    exact bnd hr hpred hpf hcfg hb hk hbF (liveB_block hl)
      (transfer hr hpred hwf hsh hfs hpf hcfg k u hl)

/-- A `Good` value that is unspilled, or has no equation, is live. -/
theorem good_direct {E : List Equation} {L : IndexSet} {w : Nat} (h : Good sp E L w)
    (hd : sp.contains w = false ∨ ∀ e ∈ E, e.value ≠ w) : w ∈ L := by
  rcases h with h | ⟨hs, e, he, hv, -⟩
  · exact h
  · rcases hd with hd | hd
    · rw [hs] at hd; cases hd
    · exact absurd hv (hd e he)

end Transfer

/-! ## Round 0: elimination keeps what the initial function reads -/

section Gap

open EntryLiveRoots EntryBlockProof EntryPremises KeyFinishLive

/-- A parallel move. -/
def IsPM (y : XInstruction) : Prop := ∃ ss ds a b, y = .parmove ss ds a b

/-- Every parallel move is followed by an instruction reading all its destinations. -/
def ParmCall (xs : List XInstruction) : Prop :=
  ∀ pre ss ds a b post, xs = pre ++ .parmove ss ds a b :: post → ss.length = ds.length ∧
    ∃ y post', post = y :: post' ∧ ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ds, d ∈ liveBefore f y T

theorem parmCall_noPM {xs : List XInstruction} (h : ∀ y ∈ xs, ¬ IsPM y) : ParmCall xs :=
  fun pre ss ds a b post hx => absurd ⟨ss, ds, a, b, rfl⟩ (h _ (by rw [hx]; simp))

theorem parmCall_tail {x : XInstruction} {xs : List XInstruction} (h : ParmCall (x :: xs)) :
    ParmCall xs := fun pre ss ds a b post hx => h (x :: pre) ss ds a b post (by rw [hx]; rfl)

theorem parmCall_core {P Q : List XInstruction} {y : XInstruction}
    (hP : (∀ z ∈ P, ¬ IsPM z) ∨ ∃ ss ds a b, P = [.parmove ss ds a b] ∧ ss.length = ds.length ∧
      ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ds, d ∈ liveBefore f y T)
    (hy : ¬ IsPM y) (hQ : ∀ z ∈ Q, ¬ IsPM z) : ParmCall (P ++ y :: Q) := by
  intro pre ss ds a b post h
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · exfalso
    have hm : XInstruction.parmove ss ds a b ∈ y :: Q := by rw [h2]; simp
    rcases List.mem_cons.1 hm with h3 | h3
    · exact hy ⟨_, _, _, _, h3.symm⟩
    · exact hQ _ h3 ⟨_, _, _, _, rfl⟩
  · cases c' with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact absurd ⟨_, _, _, _, h2.1.symm⟩ hy
    | cons z c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rcases hP with hP | ⟨ss', ds', a', b', hPe, hlen, hds⟩
        · exact (hP (.parmove ss ds a b) (by simp) ⟨ss, ds, a, b, rfl⟩).elim
        · cases pre with
          | nil =>
              simp only [List.nil_append, List.cons.injEq, XInstruction.parmove.injEq] at hPe
              obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hPe
              exact ⟨hlen, y, Q, rfl, hds⟩
          | cons _ _ => simp at hPe

theorem moveList_noPM {S D : List Nat} {c : List XInstruction} (hm : moveList S D = .ok c) :
    ∀ z ∈ c, ¬ IsPM z := fun z hz ⟨ss, ds, a, b, he⟩ => by
  obtain ⟨_, _, h', -⟩ := movesFrom_moveList hm z hz
  subst he; cases h'

theorem parallel1_noPM {x y : Nat} {c : List XInstruction} {t t' : BuildState}
    (h : (parallel [x] [y]).run t = .ok (c, t')) : ∀ z ∈ c, ¬ IsPM z := by
  obtain ⟨-, -, hsh⟩ := run_parallel _ _ h
  rcases hsh with ⟨h0, -⟩ | ⟨x', y', -, -, rfl⟩ | ⟨h2, -⟩
  · cases h0
  · split
    · intro z hz; cases hz
    · intro z hz ⟨ss, ds, a, b, he⟩; simp at hz; rw [hz] at he; cases he
  · simp at h2

theorem parallel_pm {as ls : List Nat} {c : List XInstruction} {t t' : BuildState} {y : XInstruction}
    (h : (parallel as ls).run t = .ok (c, t'))
    (hy : ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ls, d ∈ liveBefore f y T) :
    (∀ z ∈ c, ¬ IsPM z) ∨ ∃ ss ds a b, c = [.parmove ss ds a b] ∧ ss.length = ds.length ∧
      ∀ (f : XFunction) (T : IndexSet), ∀ d ∈ ds, d ∈ liveBefore f y T := by
  obtain ⟨hlen, -, hsh⟩ := run_parallel _ _ h
  rcases hsh with ⟨-, rfl⟩ | ⟨x', y', -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
  · exact .inl (by simp)
  · refine .inl ?_
    split
    · intro z hz; cases hz
    · intro z hz ⟨ss, ds, a, b, he⟩; simp at hz; rw [hz] at he; cases he
  · exact .inr ⟨as, ls, it, ft, rfl, hlen, hy⟩

theorem makeBlock_parmCall {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction}
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) : ParmCall code := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact parmCall_noPM (by simp [IsPM])
  case Iload =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact parmCall_noPM (by simp [IsPM])
  case Istore =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact parmCall_noPM (by simp [IsPM])
  case Icond =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact parmCall_noPM (by simp [IsPM])
  case Ijumptable =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact parmCall_noPM (by simp [IsPM])
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        exact parmCall_noPM (by simp [IsPM])
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm⟩ := resultLocation_eq sg
        rw [hm, pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        have := parallel1_noPM h1
        exact parmCall_noPM fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact this z hz
          · simp at hz; subst hz; simp [IsPM]
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine parmCall_core (parallel_pm h2 fun f T d hd => ?_) (by simp [IsPM]) fun z hz => ?_
    · simp only [liveBefore, mem_addUses]
      exact .inr (List.mem_append_left _ hd)
    · rcases List.mem_append.1 hz with hz | hz
      · exact parallel1_noPM h3 z hz
      · simp at hz; subst hz; simp [IsPM]
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine parmCall_core (Q := []) (parallel_pm h2 fun f T d hd => ?_) (by simp [IsPM]) (by simp)
    simp only [liveBefore, mem_setOfList]
    exact List.mem_append_left _ hd
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      exact parmCall_noPM fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact moveList_noPM hm1 z hz
        · simp at hz; subst hz; simp [IsPM]
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have fin : ∀ (aa : List Nat) (ar : Nat) (S1 S2 : List Nat) (c1 c2 : List XInstruction),
          moveList S1 aa = .ok c1 → moveList [ar] S2 = .ok c2 →
          ParmCall (c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ]) := by
        intro aa ar S1 S2 c1 c2 hm1 hm2
        exact parmCall_noPM fun z hz => by
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with ((hz | rfl) | hz) | rfl
          · exact moveList_noPM hm1 z hz
          · simp [IsPM]
          · exact moveList_noPM hm2 z hz
          · simp [IsPM]
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact fin _ _ _ _ c1 c2 hm1 hm2
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact fin _ _ _ _ c1 c2 hm1 hm2
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    exact parmCall_noPM fun z hz => by
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with ((hz | rfl) | hz) | rfl
      · exact moveList_noPM hm1 z hz
      · simp [IsPM]
      · exact moveList_noPM hm2 z hz
      · simp [IsPM]

theorem fs_elim (f : XFunction) (L : Liveness) :
    fixedStack (eliminateDeadCode f L).1 = fixedStack f := by
  funext a
  simp only [fixedStack, variableInfo, ShapeWebsProof.eliminateDeadCode_variables]

theorem lb_elim (f : XFunction) (L : Liveness) :
    liveBefore (eliminateDeadCode f L).1 = liveBefore f := by
  funext x T
  unfold liveBefore
  rw [fs_elim]

/-- Eliminating one instruction against `a` keeps what it reads from `T ⊆ a`. -/
theorem elimI_sub (f : XFunction) (x : XInstruction) {T T' a : IndexSet} (hTT : Sub T T')
    (hTa : Sub T a)
    (hpm : ∀ ss ds i j, x = .parmove ss ds i j → ss.length = ds.length ∧ ∀ d ∈ ds, d ∈ T) :
    Sub (liveBefore f x T) (LB f (eliminateInstruction f x a) T') := by
  intro w hw
  cases x with
  | move s d =>
      simp only [eliminateInstruction]
      split
      · exact liveBefore_mono f _ hTT w hw
      · rename_i hc
        rcases mem_lb_move hw with ⟨hc', rfl⟩ | ⟨hw, -⟩
        · exfalso; apply hc
          simp only [Bool.or_eq_true] at hc' ⊢
          rcases hc' with h | h
          · exact .inl (contains_iff.2 (hTa _ (contains_iff.1 h)))
          · exact .inr h
        · exact hTT w hw
  | op o args d =>
      simp only [eliminateInstruction]
      split
      · exact liveBefore_mono f _ hTT w hw
      · rename_i hc
        simp only [liveBefore] at hw
        rcases mem_lb_def hw with ⟨hd, -⟩ | ⟨hw, -⟩
        · exact absurd (contains_iff.2 (hTa d hd)) hc
        · exact hTT w hw
  | load c ad args d =>
      simp only [eliminateInstruction]
      split
      · exact liveBefore_mono f _ hTT w hw
      · rename_i hc
        simp only [liveBefore] at hw
        rcases mem_lb_def hw with ⟨hd, -⟩ | ⟨hw, -⟩
        · exact absurd (contains_iff.2 (hTa d hd)) hc
        · exact hTT w hw
  | parmove ss ds i j =>
      obtain ⟨hlen, hds⟩ := hpm ss ds i j rfl
      have hfilt : (ss.zip ds).filter (fun (p : Nat × Nat) => a.contains p.2 || fixedStack f p.1) =
          ss.zip ds := by
        apply List.filter_eq_self.2
        intro p hp
        have := (List.of_mem_zip hp).2
        simp [contains_iff.2 (hTa _ (hds _ this))]
      simp only [eliminateInstruction, hfilt]
      simp only [liveBefore, mem_addUses, mem_setRemove] at hw
      split
      · rename_i hz
        have hss : ss = [] := by
          cases ss with
          | nil => rfl
          | cons _ _ => cases ds with
            | nil => simp at hlen
            | cons _ _ => simp at hz
        subst hss
        rcases hw with ⟨hw, -⟩ | hw
        · exact hTT w hw
        · cases hw
      · rename_i s0 d0 hz
        obtain ⟨rfl, rfl⟩ : ss = [s0] ∧ ds = [d0] := by
          cases ss with
          | nil => simp at hz
          | cons x xs => cases ds with
            | nil => simp at hz
            | cons y ys =>
                simp only [List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at hz
                obtain ⟨⟨rfl, rfl⟩, hz⟩ := hz
                have : xs = [] := by
                  cases xs with
                  | nil => rfl
                  | cons _ _ => cases ys with
                    | nil => simp at hlen
                    | cons _ _ => simp at hz
                subst this
                have : ys = [] := by
                  cases ys with
                  | nil => rfl
                  | cons _ _ => simp at hlen
                subst this
                exact ⟨rfl, rfl⟩
        have hd0 : d0 ∈ T' := hTT _ (hds d0 List.mem_cons_self)
        rcases hw with ⟨hw, hne⟩ | hw
        · exact liveBefore_keep f _ (hTT w hw) (by simpa [SpillLiveness.LKill] using hne)
        · simp only [List.mem_singleton] at hw; subst hw
          exact lb_move_mem f hd0
      · rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
        simp only [LB, List.foldr_cons, List.foldr_nil, liveBefore, mem_addUses, mem_setRemove]
        rcases hw with ⟨hw, h⟩ | hw
        · exact .inl ⟨hTT w hw, h⟩
        · exact .inr hw
  | builtin ef args res =>
      cases ef <;> simp only [eliminateInstruction] <;> first
        | exact liveBefore_mono f _ hTT w hw
        | (simp only [LB, List.foldr_cons, List.foldr_nil, liveBefore, mem_setRemove] at hw ⊢
           exact ⟨hTT w hw.1, hw.2⟩)
  | _ => simp only [eliminateInstruction]; exact liveBefore_mono f _ hTT w hw

/-- Elimination of a block whose parallel moves feed calls keeps what it reads. -/
theorem gap_block (f : XFunction) (A0 : IndexSet) : ∀ xs : List XInstruction, ParmCall xs →
    ∀ S : IndexSet, Sub S A0 → Sub (LB f xs S) (LB f (eliminateBlock f xs A0) S)
  | [], _, S, _ => by simp only [eliminateBlock, List.foldr_nil]; exact Sub.refl _
  | x :: xs, hp, S, hS => by
      rw [KeyFinishProof.elimBlock_cons]
      intro w hw
      rw [lb_append]
      refine elimI_sub f x (gap_block f A0 xs (parmCall_tail hp) S hS) (lb_mono f xs hS)
        (fun ss ds i j hx => ?_) w hw
      subst hx
      obtain ⟨hlen, y, post', hpost, hds⟩ := hp [] ss ds i j xs rfl
      refine ⟨hlen, fun d hd => ?_⟩
      rw [hpost]
      exact hds f _ d hd

/-- **The round-0 gap.** Outside the entry block, what is live in the initial function is live
in its dead-code-eliminated form. -/
theorem gap (I : XFunction) (L0 : Liveness) (hpf : PostFixpoint I L0) (hpred : PredWF I)
    (hentry : ∀ b, I.blocks[I.entry]? = some b → b.predecessors = [])
    (hpc : ∀ j b, I.blocks[j]? = some b → j ≠ I.entry → ParmCall b.instructions) :
    ∀ j w, LiveLeast.LiveB I j w → j ≠ I.entry → LiveLeast.LiveB (eliminateDeadCode I L0).1 j w := by
  intro j w h
  induction h with
  | step j b hb S succ hsucc hS v hv ih =>
      intro hj
      have hbD : (eliminateDeadCode I L0).1.blocks[j]? = some (eliminatedBlock I L0 j b) := by
        rw [eliminateDeadCode_blocks, hb]; rfl
      refine LiveLeast.LiveB.step j _ hbD S succ hsucc (fun u hu => ih u hu ?_) v ?_
      · intro he
        obtain ⟨bk, hbk⟩ := liveB_block (hS u hu)
        have := hpred j b hb (succ u) (hsucc u hu) bk hbk
        rw [he] at hbk
        rw [hentry bk hbk] at this
        cases this
      · rw [lb_elim]
        exact gap_block I _ b.instructions (hpc j b hb hj) S (fun u hu =>
          (hpf j b hb).1 (succ u) (hsucc u hu) u (liveB_post hpf (hS u hu))) v hv

/-! ## Locating the core -/

theorem parmCall_suffix {P Q : List XInstruction} (h : ParmCall (P ++ Q)) : ParmCall Q :=
  fun pre ss ds a b post hx => h (P ++ pre) ss ds a b post (by rw [hx, List.append_assoc])

theorem elimI_opLoad (f : XFunction) (x : XInstruction) (a : IndexSet) {y : XInstruction}
    (hy : y ∈ eliminateInstruction f x a) (hol : OpLoad y) :
    eliminateInstruction f x a = [x] ∧ y = x ∧ ∃ d, KeyFinish.coreDest x = some d ∧ d ∈ a := by
  cases x with
  | op o args d =>
      simp only [eliminateInstruction] at hy ⊢
      split at hy
      · rename_i hc
        simp only [List.mem_singleton] at hy
        exact ⟨by simp [hc], hy, d, rfl, contains_iff.1 hc⟩
      · cases hy
  | load c ad args d =>
      simp only [eliminateInstruction] at hy ⊢
      split at hy
      · rename_i hc
        simp only [List.mem_singleton] at hy
        exact ⟨by simp [hc], hy, d, rfl, contains_iff.1 hc⟩
      · cases hy
  | move s d =>
      simp only [eliminateInstruction] at hy
      split at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact absurd hol id
      · cases hy
  | parmove ss ds i j =>
      simp only [eliminateInstruction] at hy
      split at hy
      · cases hy
      · simp only [List.mem_singleton] at hy; subst hy; exact absurd hol id
      · simp only [List.mem_singleton] at hy; subst hy; exact absurd hol id
  | builtin ef args res =>
      cases ef <;> simp only [eliminateInstruction, List.mem_singleton] at hy <;> subst hy <;>
        exact absurd hol id
  | _ => simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; exact absurd hol id

/-- An operation or load of an eliminated block is one of the original's, kept because its
destination is live after it. -/
theorem elim_split (f : XFunction) (A : IndexSet) {y : XInstruction} (hol : OpLoad y) :
    ∀ (bI pre suf : List XInstruction), eliminateBlock f bI A = pre ++ y :: suf →
      ∃ preI sufI, bI = preI ++ y :: sufI ∧ suf = eliminateBlock f sufI A ∧
        ∃ d, KeyFinish.coreDest y = some d ∧ d ∈ LB f sufI A
  | [], pre, suf, h => by simp [eliminateBlock] at h
  | x :: xs, pre, suf, h => by
      rw [KeyFinishProof.elimBlock_cons] at h
      rcases List.append_eq_append_iff.1 h with ⟨a', hpre, h2⟩ | ⟨c', h1, h2⟩
      · obtain ⟨preI, sufI, h3, h4, h5⟩ := elim_split f A hol xs a' suf h2
        exact ⟨x :: preI, sufI, by rw [h3]; rfl, h4, h5⟩
      · cases c' with
        | nil =>
            simp only [List.nil_append] at h2
            obtain ⟨preI, sufI, h3, h4, h5⟩ := elim_split f A hol xs [] suf h2.symm
            exact ⟨x :: preI, sufI, by rw [h3]; rfl, h4, h5⟩
        | cons z c'' =>
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨he, rfl, d, hd, hda⟩ := elimI_opLoad f x _ (by rw [h1]; simp) hol
            rw [he] at h1
            have hpre : pre = [] ∧ c'' = [] := by
              cases pre with
              | nil => simp at h1; exact ⟨rfl, h1⟩
              | cons _ _ => simp at h1
            obtain ⟨rfl, rfl⟩ := hpre
            exact ⟨[], xs, rfl, rfl, d, hd, hda⟩

theorem forM_cons_run {m : XInstruction → SpillM Unit} {x : XInstruction} {l : List XInstruction}
    {s s1 s2 : SpillState} (h1 : (m x).run s = .ok ((), s1))
    (h2 : (l.forM m).run s1 = .ok ((), s2)) :
    ((x :: l).forM m).run s = .ok ((), s2) := by
  change ((m x) >>= fun _ => l.forM m).run s = _
  rw [StateT.run_bind, h1]
  exact h2

/-- An operation or load of rewritten code sits in the rewriting of an operation or load. -/
theorem split_code (sp : IndexSet) (D g : XFunction) (N age : Nat) (st : Bool)
    (hfs : ∀ a < N, fixedStack g a = fixedStack D a) :
    ∀ xs : List XInstruction, (∀ x ∈ xs, ∀ v ∈ instrVars x, v < N) →
      (∀ x ∈ xs, ∀ op first rest r, x = .op op (first :: rest) r → twoAddress op = true →
        first = r ∨ r ∉ rest) →
      ∀ s s', Inv sp s → N ≤ s.variables.size →
      (xs.forM (spillStep sp age st)).run s = .ok ((), s') →
      ∀ pre z post, s'.code.toList = s.code.toList ++ (pre ++ z :: post) → OpLoad z →
      ∃ preD y sufD sB cpost csuf, xs = preD ++ y :: sufD ∧
        ((preD ++ [y]).forM (spillStep sp age st)).run s = .ok ((), sB) ∧
        (sufD.forM (spillStep sp age st)).run sB = .ok ((), s') ∧
        s'.code.toList = sB.code.toList ++ csuf ∧ post = cpost ++ csuf ∧
        ∃ dy dz, KeyFinish.coreDest y = some dy ∧ OpLoad y ∧ KeyFinish.coreDest z = some dz ∧
          ((sp.contains dy = false ∧ dz = dy ∧ cpost = []) ∨ cpost = [.spill dz dy])
  | [], _, _, s, s', _, _, h, pre, z, post, hc, _ => by
      obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure h
      simp at hc
  | x :: xs, hv, hs, s, s', hI, hN, h, pre, z, post, hc, hz => by
      obtain ⟨s1, h1, h2⟩ := OperandChainsProof.forM_run_cons h
      obtain ⟨hI1, hs1, c1, hc1, hsh1, -⟩ := il_step sp D g N age st x (hv x List.mem_cons_self)
        (hs x List.mem_cons_self) hfs s () s1 h1 hI hN
      have hv' : ∀ y ∈ xs, ∀ v ∈ instrVars y, v < N := fun y hy => hv y (List.mem_cons_of_mem _ hy)
      have hs' := fun y hy => hs y (List.mem_cons_of_mem _ hy)
      obtain ⟨-, -, c2, hc2, -⟩ := bl sp D g N age st hfs xs hv' hs' s1 () s' h2 hI1 (by omega)
      have hC : c1 ++ c2 = pre ++ z :: post := by
        rw [hc2, hc1, List.append_assoc] at hc
        exact List.append_cancel_left hc
      rcases List.append_eq_append_iff.1 hC with ⟨a', rfl, h3⟩ | ⟨c', rfl, h3⟩
      · obtain ⟨preD, y, sufD, sB, cpost, csuf, hx, hr1, hr2, hc3, hp, hsh⟩ :=
          split_code sp D g N age st hfs xs hv' hs' s1 s' hI1 (by omega) h2 a' z post
            (by rw [hc2, h3]) hz
        exact ⟨x :: preD, y, sufD, sB, cpost, csuf, by rw [hx]; rfl, forM_cons_run h1 hr1, hr2, hc3,
          hp, hsh⟩
      · cases c' with
        | nil =>
            simp only [List.nil_append] at h3
            obtain ⟨preD, y, sufD, sB, cpost, csuf, hx, hr1, hr2, hc3, hp, hsh⟩ :=
              split_code sp D g N age st hfs xs hv' hs' s1 s' hI1 (by omega) h2 [] z post
                (by rw [hc2, ← h3]; rfl) hz
            exact ⟨x :: preD, y, sufD, sB, cpost, csuf, by rw [hx]; rfl, forM_cons_run h1 hr1, hr2,
              hc3, hp, hsh⟩
        | cons z' c'' =>
            simp only [List.cons_append, List.cons.injEq] at h3
            obtain ⟨rfl, rfl⟩ := h3
            refine ⟨[], x, xs, s1, c'', c2, rfl, forM_cons_run h1 (by rfl), h2, hc2, rfl, ?_⟩
            exact hsh1 pre z c'' rfl hz

end Gap

/-! ## Assembly -/

section Assembly

open EntryLiveRoots EntryBlockProof

/-- What round 0 has live after a non-entry block is live after it in `D`. -/
theorem liveA_D (I : XFunction) (L0 : Liveness) (hpf : PostFixpoint I L0)
    (hbelow : LiveLeast.BelowP L0 (LiveLeast.LiveB I) (LiveLeast.LiveA I)) (hpred : PredWF I)
    (hentry : ∀ b, I.blocks[I.entry]? = some b → b.predecessors = [])
    (hpc : ∀ j b, I.blocks[j]? = some b → j ≠ I.entry → ParmCall b.instructions) {i v : Nat}
    (hv : v ∈ L0.after[i]?.getD {}) : LiveLeast.LiveA (eliminateDeadCode I L0).1 i v := by
  obtain ⟨bI, hbI, s, hs, hl⟩ := (hbelow i v).2 hv
  have hse : s ≠ I.entry := by
    intro he
    obtain ⟨bk, hbk⟩ := liveB_block hl
    have := hpred i bI hbI s hs bk hbk
    rw [he] at hbk
    rw [hentry bk hbk] at this
    cases this
  exact ⟨eliminatedBlock I L0 i bI, by rw [eliminateDeadCode_blocks, hbI]; rfl, s, hs,
    gap I L0 hpf hpred hentry hpc s v hl hse⟩

/-- A kept operation or load of a non-entry block of `D` has its destination live after it,
towards round 0's live-out set. -/
theorem dce_dest (I : XFunction) (L0 : Liveness)
    (hpc : ∀ j b, I.blocks[j]? = some b → j ≠ I.entry → ParmCall b.instructions) {i : Nat}
    (hi : i ≠ I.entry) {b0 : XBlock} (hb0 : (eliminateDeadCode I L0).1.blocks[i]? = some b0)
    {P Q : List XInstruction} {y : XInstruction} (hsplit : b0.instructions = P ++ y :: Q)
    (hol : OpLoad y) {d : Nat} (hd : KeyFinish.coreDest y = some d) :
    d ∈ LB (eliminateDeadCode I L0).1 Q (L0.after[i]?.getD {}) := by
  rw [eliminateDeadCode_blocks] at hb0
  cases hbI : I.blocks[i]? with
  | none => rw [hbI] at hb0; cases hb0
  | some bI =>
      rw [hbI] at hb0
      simp only [Option.map_some, Option.some.injEq] at hb0
      subst hb0
      obtain ⟨preI, sufI, h1, h2, d', hd', hl⟩ := elim_split I _ hol bI.instructions P Q hsplit
      rw [hd] at hd'
      cases hd'
      have hpcs : ParmCall sufI := by
        have := hpc i bI hbI hi
        rw [h1, ← List.singleton_append, ← List.append_assoc] at this
        exact parmCall_suffix this
      have := gap_block I _ sufI hpcs _ (Sub.refl _) d hl
      rw [← h2] at this
      unfold LB
      rw [lb_elim]
      exact this

open SpillLiveness in
/-- **`LiveDest`.** -/
theorem liveDest (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    CoreFactsProof.LiveDest cfg context f := by
  intro t origin ht _ i b hb hi ins _ _ _ pre x post hxs d hd hx
  have hol : OpLoad x := by
    rcases hx with ⟨op, xa, rfl⟩ | ⟨c, a, xa, rfl⟩ <;> trivial
  unfold ShapeKeys.liveAt
  rw [hxs, show (pre ++ x :: post).drop (pre.length + 1) = post by simp]
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -, hsh0⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨hpf0, hpfF, hcfgF⟩ := trace_liveness cfg context f t ht hpred0
  have hbelow := LiveLeast.analyzeLiveness_live hL0
  obtain ⟨hwfD, -, -, hentryD, -⟩ := eliminateDeadCode_wf _ _ hwf0 hno0
  have hshD := LTLReady.eliminateDeadCode_emitShape _ t.initialLiveness hsh0
  have hcfgD := sameCFG_eliminateDeadCode t.initial t.initialLiveness
  have hpredD := predWF_of_sameCFG hcfgD hpred0
  obtain ⟨R, P, Iarr, entry, locs, code0, hsplit0, -, -, hentry0, -, hlast0, -⟩ := buildXTL_entry hinit
  have hentry : ∀ b, t.initial.blocks[t.initial.entry]? = some b → b.predecessors = [] := by
    intro b hb
    rw [hentry0, hlast0] at hb
    cases hb
    rfl
  have hpc : ∀ j b, t.initial.blocks[j]? = some b → j ≠ t.initial.entry →
      ParmCall b.instructions := by
    intro j bj hbj hj
    obtain ⟨R', P', I', hs', hsize', hblk⟩ := buildXTL_blocks hinit
    rw [hsplit0] at hs'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    have hjlt : j < Iarr.size := by
      have := (Array.getElem?_eq_some_iff.1 hbj).1
      rw [hentry0] at hj
      omega
    obtain ⟨b', ts, code, ts', hb', -, hcode, -, -, -, hmk, -⟩ := hblk j hjlt
    rw [hbj] at hb'
    cases hb'
    rw [hcode]
    exact makeBlock_parmCall hmk
  have hfin := TraceConflicts.trace_final ht
  have hiI : i ≠ t.initial.entry := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hentryD] at hi; exact hi
    · rw [(ShapeMatching.insertSpills_rel _ _ _ hs).entry, hentryD] at hi; exact hi
  have hA0 := fun v (hv : v ∈ t.initialLiveness.after[i]?.getD {}) =>
    liveA_D t.initial t.initialLiveness hpf0 hbelow hpred0 hentry hpc hv
  rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
  · rw [hg] at hb hpfF ⊢
    have hsub : Sub (t.initialLiveness.after[i]?.getD {}) (t.liveness.after[i]?.getD {}) := by
      intro v hv
      obtain ⟨b', hb', s, hs, hl⟩ := hA0 v hv
      exact (hpfF i b' hb').1 s hs v (liveB_post hpfF hl)
    exact lb_mono _ post hsub d (dce_dest _ _ hpc hiI hb hxs hol hd)
  · have hfs := fixedStack_ext (XTLFixed.insertSpills_ext hs)
    have hcfg : SameCFG t.function.blocks (eliminateDeadCode t.initial t.initialLiveness).1.blocks :=
      fun k => (hcfgF k).trans (hcfgD k).symm
    obtain ⟨rec, hsize, hr⟩ := runs_exist hs hpredD hwfD hshD
    have hiD : i < (eliminateDeadCode t.initial t.initialLiveness).1.blocks.size := by
      rw [← hsize]; exact (Array.getElem?_eq_some_iff.1 hb).1
    obtain ⟨⟨b0, bF, hb0, hbF, hc0, hrun, hins, hs0, -, -⟩, -, hP⟩ := hr i hiD
    rw [hb] at hbF
    cases hbF
    have hmem : b0 ∈ (eliminateDeadCode t.initial t.initialLiveness).1.blocks.toList :=
      Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb0)
    have hv : ∀ x ∈ b0.instructions, ∀ v ∈ instrVars x,
        v < (eliminateDeadCode t.initial t.initialLiveness).1.variables.size :=
      fun x hx => ((hwfD.2 b0 hmem).2 x hx).1
    have hsh : ∀ x ∈ b0.instructions, ∀ op first rest r, x = .op op (first :: rest) r →
        twoAddress op = true → first = r ∨ r ∉ rest := fun x hx op first rest r hxe ht => by
      have := hshD b0 hmem x hx
      subst hxe
      exact this ht
    obtain ⟨preD, y, sufD, sB, cpost, csuf, hxsD, hr1, hr2, hc3, hp, dy, dz, hdy, holy, hdz, hcase⟩ :=
      split_code sp _ t.function _ _ _ hfs b0.instructions hv hsh (rec i).1 (rec i).2 hP hs0 hrun
        pre x post (by rw [hc0, ← hins, hxs]; rfl) hol
    rw [hd] at hdz
    cases hdz
    rcases hcase with ⟨hspd, rfl, rfl⟩ | rfl
    · simp only [List.nil_append] at hp
      rw [hp]
      obtain ⟨s1, bF, hbF, h1, -, -, c, hc, hg⟩ := transfer_at hr hpredD hwfD hshD hfs hpfF hcfg hb0
        (pre := preD ++ [y]) (suf := sufD) (by rw [hxsD]; simp)
      rw [hr1] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h1
      subst h1
      rw [hb] at hbF
      cases hbF
      have hcc : c = csuf := by
        rw [hins, hc3] at hc
        exact (List.append_cancel_left hc).symm
      subst hcc
      have hdl := dce_dest _ _ hpc hiI hb0 hxsD holy hdy
      exact good_direct (hg _ (fun v hv => hA0 v hv) d hdl) (.inl hspd)
    · rw [hp]
      exact lb_spill _

end Assembly

end CompCert4Lean.Allocator.Complete.LiveDestProof
