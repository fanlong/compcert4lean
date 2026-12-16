import CompCert4Lean.Allocator.Complete.LocalCompetitors

/-!
# Neighbours of a variable local to the expansion of a builtin (D1)

The expansion of a builtin is a segment `Rc ++ .builtin ext args' res' :: after`: reloads of
the argument temporaries, the builtin, then spills of the result temporaries. `nbr_builtin`
classifies the interference neighbours of a variable local to such a segment: for a reload
temporary, the arguments, what is live at the segment's end and not a result, the reloaded
values and the asm clobbers; for a save temporary, the results, what is live at the segment's
end and not a result, the spilled-to values and the asm clobbers.
-/

namespace CompCert4Lean.Allocator.Complete.D1Builtin

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SlotSeparation InterferenceSound
open InterferenceFootprint BoundaryRegisters LocalCompetitors
open Common.AST Backend.Locations X86.Machregs

/-- `w` is a register an inline assembly statement clobbers. -/
def AsmClob (ext : external_function) (w : Nat) : Prop :=
  ∃ text sg clobbers, ext = .EF_inline_asm text sg clobbers ∧
    ∃ m ∈ X86.Machregs.destroyed_by_clobber clobbers, w = machineIndex m

section
variable {F : XFunction}

/-- What is live before spills of results is live after them or a result. -/
theorem spills_live {res : builtin_res Nat} {c : List XInstruction}
    (hc : ∀ ins ∈ c, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res)
    {E : IndexSet} {x : Nat} (hx : x ∈ c.foldr (liveBefore F) E) :
    x ∈ E ∨ x ∈ params_of_builtin_res res := by
  rcases foldr_upper F c E x hx with ⟨h, _⟩ | ⟨i, hi, hu⟩
  · exact .inl h
  · obtain ⟨t, v, rfl, ht⟩ := hc i hi
    simp only [LUse, instructionUses, List.mem_singleton] at hu
    exact .inr (hu ▸ ht)

/-- What is live before reloads is live after them or a reloaded value. -/
theorem reloads_live {Rc c : List XInstruction}
    (hc : ∀ ins ∈ c, ins ∈ Rc ∧ ∃ v t, ins = .reload v t)
    {S : IndexSet} {x : Nat} (hx : x ∈ c.foldr (liveBefore F) S) :
    x ∈ S ∨ ∃ v t, XInstruction.reload v t ∈ Rc ∧ x = v := by
  rcases foldr_upper F c S x hx with ⟨h, _⟩ | ⟨i, hi, hu⟩
  · exact .inl h
  · obtain ⟨hR, v, t, rfl⟩ := hc i hi
    simp only [LUse, instructionUses, List.mem_singleton] at hu
    exact .inr ⟨v, t, hR, hu⟩

/-- What is live before a builtin is live after it and not a result, or an argument. -/
theorem builtin_live {ext : external_function} {args : List (builtin_arg Nat)}
    {res : builtin_res Nat} {S : IndexSet} {x : Nat}
    (hx : x ∈ liveBefore F (.builtin ext args res) S) :
    (x ∈ S ∧ x ∉ params_of_builtin_res res) ∨ x ∈ params_of_builtin_args args := by
  rcases liveBefore_upper F _ S x hx with ⟨h, hk⟩ | hu
  · exact .inl ⟨h, hk⟩
  · right
    cases ext <;> simp [LUse, instructionUses] at hu <;> exact hu

end

theorem nbr_builtin {cfg : Config.CompilerConfig} {F : XFunction} {L : Liveness} {u j : Nat}
    {Fpre Fpost Rc after : List XInstruction} {ext : external_function}
    {args' : List (builtin_arg Nat)} {res' : builtin_res Nat}
    (hr : analyzeLiveness F = .ok L) (hpost : LivenessSound.PostFixpoint F L)
    (hl : LocalCompetitors.Local F L u j Fpre (Rc ++ .builtin ext args' res' :: after) Fpost)
    (hRc : ∀ ins ∈ Rc, ∃ v t, ins = .reload v t ∧ t ∈ params_of_builtin_args args' ∧
      incoming F v = false)
    (hafter : ∀ ins ∈ after, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res' ∧
      incoming F t = false)
    {w : Nat} (hadj : InterferenceSound.Adj (buildInterference cfg F L) u w) :
    -- a reload temporary (an argument, not a result, not mentioned by the spills)
    (u ∈ params_of_builtin_args args' → u ∉ params_of_builtin_res res' →
      (∀ ins ∈ after, u ∉ instrVars ins) →
      w ∈ params_of_builtin_args args' ∨
      (w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∧ w ∉ params_of_builtin_res res') ∨
      (∃ v t, XInstruction.reload v t ∈ Rc ∧ w = v) ∨ AsmClob ext w) ∧
    -- a save temporary (a result, not an argument, not mentioned by the reloads)
    (u ∈ params_of_builtin_res res' → u ∉ params_of_builtin_args args' →
      (∀ ins ∈ Rc, u ∉ instrVars ins) →
      w ∈ params_of_builtin_res res' ∨
      (w ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) ∧ w ∉ params_of_builtin_res res') ∨
      (∃ t v, XInstruction.spill t v ∈ after ∧ w = v) ∨ AsmClob ext w) := by
  have hm := hl.not_machine
  have hsp : ∀ c : List XInstruction, (∀ ins ∈ c, ins ∈ after) →
      ∀ ins ∈ c, ∃ t v, ins = .spill t v ∧ t ∈ params_of_builtin_res res' := by
    intro c hc ins hi
    obtain ⟨t, v, h1, h2, -⟩ := hafter ins (hc ins hi)
    exact ⟨t, v, h1, h2⟩
  -- What is live after the builtin and not a result is live at the segment's end.
  have hAft : ∀ x, x ∈ after.foldr (liveBefore F) (Fpost.foldr (liveBefore F) (L.after[j]?.getD {})) →
      x ∉ params_of_builtin_res res' → x ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {}) :=
    fun x hx hn => (spills_live (hsp after fun _ h => h) hx).resolve_right hn
  obtain ⟨a, ins, c, hseg, hf⟩ := local_foot cfg hr hpost hl hadj
  rw [List.foldr_append] at hf
  rcases split_append hseg.symm with ⟨a', hRc', rfl⟩ | ⟨c', hB, -⟩
  · -- a reload
    have hin : ins ∈ Rc := by rw [hRc']; simp
    obtain ⟨v, t, rfl, ht, hinc⟩ := hRc _ hin
    have hc' : ∀ k ∈ a', k ∈ Rc ∧ ∃ v t, k = .reload v t := by
      intro k hk
      have hk' : k ∈ Rc := by rw [hRc']; simp [hk]
      obtain ⟨v, t, rfl, -⟩ := hRc k hk'
      exact ⟨hk', v, t, rfl⟩
    rw [List.foldr_append, List.foldr_cons] at hf
    simp only [Foot, hinc, mem_erase', Bool.false_eq_true, false_and, or_false] at hf
    refine ⟨fun _ _ _ => ?_, fun hur hua hnr => ?_⟩
    · rcases hf with ⟨rfl, -, hw⟩ | ⟨rfl, -, -⟩
      · rcases reloads_live hc' hw with hw | hw
        · rcases builtin_live hw with ⟨hw, hn⟩ | hw
          · exact .inr (.inl ⟨hAft w hw hn, hn⟩)
          · exact .inl hw
        · exact .inr (.inr (.inl hw))
      · exact .inl ht
    · exfalso
      have hu1 : u ∉ instrVars (.reload v t) := hnr _ hin
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu1
      rcases hf with ⟨rfl, -, -⟩ | ⟨-, -, hu⟩
      · exact hu1.2 rfl
      · rcases reloads_live hc' hu with hu | ⟨v', t', hv', rfl⟩
        · rcases builtin_live hu with ⟨-, hn⟩ | hn
          · exact hn hur
          · exact hua hn
        · have := hnr _ hv'
          simp [instrVars] at this
  · cases c' with
    | nil =>
      -- the builtin
      simp only [List.nil_append, List.cons.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      simp only [Foot, mem_setRemove, mem_setOfList, List.mem_append] at hf
      refine ⟨fun hua hur hna => ?_, fun hur hua hnr => ?_⟩
      · have hdead : u ∉ after.foldr (liveBefore F) (Fpost.foldr (liveBefore F) (L.after[j]?.getD {})) :=
          not_live_of hl.dead_end hna
        rcases hf with (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨m, -, h1, -⟩ | ⟨tx, sg, cl, rfl, m, -, h1, -⟩) |
            (⟨-, h2, -⟩ | ⟨-, h2⟩ | ⟨m, -, -, h2, -⟩ | ⟨tx, sg, cl, rfl, m, hm', rfl, -⟩)
        · exact absurd h1 hur
        · exact absurd h1 hur
        · exact absurd h1 (hm m)
        · exact absurd h1 (hm m)
        · exact absurd h2 hdead
        · exact absurd h2 hur
        · exact absurd h2 hdead
        · exact .inr (.inr (.inr ⟨tx, sg, cl, rfl, m, hm', rfl⟩))
      · rcases hf with (⟨-, h2, hn⟩ | ⟨-, h2⟩ | ⟨m, -, h1, -⟩ | ⟨tx, sg, cl, rfl, m, -, h1, -⟩) |
            (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨m, -, -, -, h2⟩ | ⟨tx, sg, cl, rfl, m, hm', rfl, -⟩)
        · exact .inr (.inl ⟨hAft w h2 hn, hn⟩)
        · exact .inl h2
        · exact absurd h1 (hm m)
        · exact absurd h1 (hm m)
        · exact .inl h1
        · exact .inl h1
        · exact absurd hur h2
        · exact .inr (.inr (.inr ⟨tx, sg, cl, rfl, m, hm', rfl⟩))
    | cons z c'' =>
      -- a spill
      simp only [List.cons_append, List.cons.injEq] at hB
      obtain ⟨-, rfl⟩ := hB
      have hin : ins ∈ c'' ++ ins :: c := by simp
      obtain ⟨t, v, rfl, ht, hinc⟩ := hafter _ hin
      have hc' : ∀ k ∈ c, k ∈ c'' ++ .spill t v :: c := fun k hk => by simp [hk]
      simp only [Foot, hinc, mem_erase', Bool.false_eq_true, false_and, or_false] at hf
      refine ⟨fun _ _ hna => ?_, fun _ _ _ => ?_⟩
      · exfalso
        have hu1 := hna _ hin
        simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu1
        rcases hf with ⟨rfl, -, -⟩ | ⟨-, -, hu⟩
        · exact hu1.2 rfl
        · exact not_live_of hl.dead_end (fun k hk => hna k (hc' k hk)) hu
      · rcases hf with ⟨rfl, -, hw⟩ | ⟨rfl, -, -⟩
        · rcases spills_live (hsp c hc') hw with hw | hw
          · by_cases hn : w ∈ params_of_builtin_res res'
            · exact .inl hn
            · exact .inr (.inl ⟨hw, hn⟩)
          · exact .inl hw
        · exact .inr (.inr (.inl ⟨t, _, hin, rfl⟩))

end CompCert4Lean.Allocator.Complete.D1Builtin
