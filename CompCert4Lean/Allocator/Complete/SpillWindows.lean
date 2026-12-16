import CompCert4Lean.Allocator.Complete.SpillIncoming
import CompCert4Lean.Allocator.Complete.SpillLiveness

set_option autoImplicit false

/-!
# A spill round, one original instruction at a time

`insertSpills_expansion` splits a spill round's rewriting of a block around any one of its
original instructions `J`. A block's run of `spillInstruction` (the run that
`SpillIncoming.insertSpills_incoming` records) is the run over the instructions before `J` to
a state `s`, then `J`'s run from `s` to `s'`, then the run over the rest. The rewritten block
is `Fpre ++ seg ++ Fpost`: the code emitted before `J`, `J`'s segment, and the rest. The rest
rewrites the original instructions after `J` segment by segment (`SpillLiveness.Segs`).
-/

namespace CompCert4Lean.Allocator.Complete.SpillWindows

open CompCert4Lean.Allocator.Complete LivenessSound

/-- Block `j`'s rewriting, split around its original instruction `J`: `J` runs from `s` to
`s'` and emits `seg` after `Fpre`, and the rest of the block emits `Fpost`. (The instructions
after `J` are the parameter `rest`, since `post` names the field about them.) -/
structure Expansion (O F : XFunction) (spilled : IndexSet) (maxAge j : Nat)
    (pre : List XInstruction) (J : XInstruction) (rest : List XInstruction)
    (Fpre seg Fpost : List XInstruction) (s s' : SpillState) : Prop where
  orig : ∃ b0, O.blocks[j]? = some b0 ∧ b0.instructions = pre ++ J :: rest
  block : ∃ b, F.blocks[j]? = some b ∧ b.instructions = Fpre ++ seg ++ Fpost
  run : (spillStep spilled maxAge (SpillStep.blockTouches O j) J).run s = .ok ((), s')
  code : s.code.toList = Fpre ∧ s'.code.toList = Fpre ++ seg
  post : ∃ s1, (rest.forM (spillStep spilled maxAge (SpillStep.blockTouches O j))).run s' =
    .ok ((), s1) ∧
    s1.code.toList = Fpre ++ seg ++ Fpost
  segs : SpillLiveness.Segs O.variables.size rest Fpost
  vars : O.variables.size ≤ s.variables.size ∧ s.variables.size ≤ s'.variables.size ∧
    s'.variables.size ≤ F.variables.size

/-! ## Splitting runs -/

theorem run_bind {α β : Type} {m : SpillM α} {k : α → SpillM β} {s s'' : SpillState} {b : β}
    (h : (m >>= k).run s = .ok (b, s'')) :
    ∃ a s1, m.run s = .ok (a, s1) ∧ (k a).run s1 = .ok (b, s'') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h ⊢
  cases hm : m s with
  | error e => rw [hm] at h; cases h
  | ok r => rw [hm] at h; exact ⟨r.1, r.2, rfl, h⟩

theorem run_forM_append {f : XInstruction → SpillM PUnit} :
    ∀ (l1 l2 : List XInstruction) {s s'' : SpillState}, ((l1 ++ l2).forM f).run s = .ok ((), s'') →
      ∃ s', (l1.forM f).run s = .ok ((), s') ∧ (l2.forM f).run s' = .ok ((), s'')
  | [], l2, s, s'', h => ⟨s, rfl, h⟩
  | a :: l1, l2, s, s'', h => by
      rw [List.cons_append] at h
      simp only [List.forM] at h
      obtain ⟨u, s1, h1, h⟩ := run_bind h
      obtain ⟨s', h2, h3⟩ := run_forM_append l1 l2 h
      refine ⟨s', ?_, h3⟩
      simp only [List.forM]
      simp only [StateT.run, bind, StateT.bind, Except.bind] at h1 h2 ⊢
      rw [h1]; exact h2

theorem run_forM_cons {f : XInstruction → SpillM PUnit} {a : XInstruction} {l : List XInstruction}
    {s s'' : SpillState} (h : ((a :: l).forM f).run s = .ok ((), s'')) :
    ∃ s', (f a).run s = .ok ((), s') ∧ (l.forM f).run s' = .ok ((), s'') := by
  simp only [List.forM] at h
  obtain ⟨u, s1, h1, h⟩ := run_bind h
  exact ⟨s1, h1, h⟩

theorem spill_size_le (spilled : IndexSet) (maxAge : Nat) (b : Bool) (J : XInstruction)
    (s s' : SpillState) (h : (spillStep spilled maxAge b J).run s = .ok ((), s')) :
    s.variables.size ≤ s'.variables.size :=
  (IncomingProof.pr_spillStep b (IncomingProof.pr_spill_good (G := fun _ => True)
    (N := s.variables.size) (fun _ _ => trivial) spilled maxAge J (fun _ _ => trivial)) s
    ⟨Nat.le_refl _, fun _ _ => trivial, fun _ _ _ _ => trivial⟩ () s' h).1.1

/-! ## The decomposition -/

/-- **Every original instruction's window.** For the run `rec` of `insertSpills_incoming` (whose
two conclusions are restated), every block and every split `pre ++ J :: post` of its original
instructions has an `Expansion`, with `s` the state the run reaches after `pre`. -/
theorem insertSpills_expansion {O F : XFunction} {spilled : IndexSet} {round n : Nat}
    (hpred : PredWF O) (h : insertSpills O spilled round = .ok (F, n)) :
    ∃ rec : Nat → SpillState × SpillState,
      (∀ j b, F.blocks[j]? = some b →
        SpillIncoming.Ran O F spilled (SpillTraversal.roundAge round) j (rec j) ∧
        ((rec j).1.equations = [] ∨
          (SpillTraversal.Single O j ∧ ∃ p bp, O.blocks[p]? = some bp ∧ j ∈ bp.successors ∧
            (∃ b', F.blocks[p]? = some b') ∧ (rec j).1.equations = (rec p).2.equations))) ∧
      ∀ j b0 pre J post, O.blocks[j]? = some b0 → b0.instructions = pre ++ J :: post →
        ∃ Fpre seg Fpost s s',
          Expansion O F spilled (SpillTraversal.roundAge round) j pre J post Fpre seg Fpost s s' ∧
          (pre.forM (spillStep spilled (SpillTraversal.roundAge round)
            (SpillStep.blockTouches O j))).run (rec j).1 = .ok ((), s) := by
  let V := O.variables.size
  let age := SpillTraversal.roundAge round
  have hinvOf : ∀ s : SpillState, V ≤ s.variables.size → (∀ e ∈ s.equations, V ≤ e.temporary) →
      SpillLiveness.Inv V SpillShape.NoAllow s := fun s h1 h2 => ⟨h1, fun e he => .inl (h2 e he)⟩
  obtain ⟨rec, hsz, hall⟩ := SpillIncoming.insertSpills_incomingP
    (fun E => ∀ e ∈ E, V ≤ e.temporary) (fun _ he => by simp at he)
    (fun index block _ s0 s1 hs0 hc hP hr => by
      have := SpillLiveness.forM_spill_track (V := V) spilled age (touchesOutside block) block.instructions [] s0
        ⟨hinvOf s0 hs0 hP, by simp [hc]⟩
      rw [hr] at this
      exact fun e he => (this.1.2 e he).elim id False.elim) hpred h
  refine ⟨rec, fun j b hb => ?_, ?_⟩
  · have hj : j < O.blocks.size := by
      rw [← hsz]; exact (Array.getElem?_eq_some_iff.1 hb).1
    exact ⟨(hall j hj).1, (hall j hj).2.1⟩
  intro j b0 pre J post hb0 hsplit
  have hj : j < O.blocks.size := (Array.getElem?_eq_some_iff.1 hb0).1
  obtain ⟨⟨b0', b, hb0', hb, hc, hrun, hcode, hv1, hv2, -⟩, -, hPj⟩ := hall j hj
  rw [hb0] at hb0'; cases hb0'
  rw [hsplit, ← SpillStep.blockTouches_eq hb0] at hrun
  obtain ⟨s, hpre, hrest⟩ := run_forM_append pre (J :: post) hrun
  obtain ⟨s', hJ, hpost⟩ := run_forM_cons hrest
  have h0 := SpillLiveness.forM_spill_track (V := V) spilled age (SpillStep.blockTouches O j) pre [] (rec j).1
    ⟨hinvOf _ hv1 hPj, by simp [hc]⟩
  rw [hpre] at h0
  have h1 := SpillLiveness.spillStep_track (V := V) (C := s.code.toList) spilled age
    (SpillStep.blockTouches O j) J s
    (SpillLiveness.Track.start h0.1)
  rw [hJ] at h1
  obtain ⟨hinv1, seg, hseg, -⟩ := h1
  have h2 := SpillLiveness.forM_spill_track (V := V) spilled age (SpillStep.blockTouches O j) post s'.code.toList s'
    ⟨hinv1, rfl⟩
  rw [hpost] at h2
  obtain ⟨-, N, hN, hsegs⟩ := h2
  have hs0s : (rec j).1.variables.size ≤ s.variables.size :=
    SpillIncoming.run_size_le spilled age _ pre _ _ hpre
  have hss' : s.variables.size ≤ s'.variables.size := spill_size_le spilled age _ J s s' hJ
  have hs's1 : s'.variables.size ≤ (rec j).2.variables.size :=
    SpillIncoming.run_size_le spilled age _ post _ _ hpost
  refine ⟨s.code.toList, seg, N, s, s', ⟨⟨b0, hb0, hsplit⟩, ⟨b, hb, ?_⟩, hJ, ⟨rfl, hseg⟩,
    ⟨(rec j).2, hpost, ?_⟩, hsegs, Nat.le_trans hv1 hs0s, hss', Nat.le_trans hs's1 hv2⟩, hpre⟩
  · rw [hcode, hN, hseg]
  · rw [hN, hseg]

end CompCert4Lean.Allocator.Complete.SpillWindows
