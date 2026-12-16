import CompCert4Lean.Allocator.Complete.InterferenceFootprint
import CompCert4Lean.Allocator.Complete.BoundaryRegisters

/-!
# Neighbours of a variable local to one code segment (D1, structural part)

A variable `u` is local to a segment `seg` of block `j` when it is mentioned only by
instructions of `seg` and is dead at both ends of `seg`. `local_neighbours`: every interference
neighbour of `u` is mentioned by an instruction of `seg`, is a machine register one of them
destroys (`FX`), or is live at the end of `seg`.

The proof uses F1 (`buildInterference_foot`): an edge comes from an instruction's footprint,
whose defining side is in `FX` and whose other side is live after the instruction or mentioned by
it (`foot_sides`). Since `u` is dead at every block boundary (a post-fixpoint without `u`) and at
both ends of `seg`, the instruction is one of `seg`'s. What is live after an instruction of `seg`
is mentioned later in `seg` or live at its end.
-/

namespace CompCert4Lean.Allocator.Complete.LocalCompetitors

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SlotSeparation InterferenceSound
open InterferenceFootprint BoundaryRegisters
open Common.AST Backend.Locations X86.Machregs

/-! ## Footprint sides -/

/-- The machine registers an instruction's interference footprint attaches to. -/
def clobbers (cfg : Config.CompilerConfig) : XInstruction → List mreg
  | .move .. | .reload .. | .spill .. | .parmove .. => [temp_for_parent_frame]
  | .op op _ _ => destroyed_by_op op
  | .load chunk addr _ _ => destroyed_by_load chunk addr
  | .store chunk addr _ _ => destroyed_by_store chunk addr
  | .call .. => X86.Conventions1.destroyed_at_call cfg ++ [.AX]
  | .tailcall .. => .AX :: integerRemaining
  | .builtin ext _ _ => destroyed_by_builtin ext ++ match ext with
      | .EF_inline_asm _ _ clobbers => destroyed_by_clobber clobbers
      | _ => []
  | .cond c _ _ _ => destroyed_by_cond c
  | .jumptable .. => destroyed_by_jumptable
  | _ => []

/-- The variables an instruction's footprint can define: what it mentions, and its clobbered
machine registers. -/
def FX (cfg : Config.CompilerConfig) (ins : XInstruction) : List Nat :=
  instrVars ins ++ (clobbers cfg ins).map machineIndex

theorem foot_sides (cfg : Config.CompilerConfig) (f : XFunction) (ins : XInstruction) (A : IndexSet)
    {x y : Nat} (h : Foot cfg f ins A x y) : x ∈ FX cfg ins ∧ (y ∈ A ∨ y ∈ instrVars ins) := by
  cases ins <;> simp only [Foot] at h <;>
    simp only [FX, clobbers, instrVars, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, mem_erase', mem_setRemove, mem_setOfList, mem_addUses] at h ⊢
  all_goals grind

/-- Machine registers an instruction's footprint attaches to what is live after it. -/
def liveClobbers (cfg : Config.CompilerConfig) (f : XFunction) : XInstruction → List mreg
  | .move s _ | .reload s _ | .spill s _ => if incoming f s then [temp_for_parent_frame] else []
  | .parmove srcs .. => if srcs.any (incoming f) then [temp_for_parent_frame] else []
  | .op op _ _ => destroyed_by_op op
  | .load chunk addr _ _ => destroyed_by_load chunk addr
  | .store chunk addr _ _ => destroyed_by_store chunk addr
  | .call .. => X86.Conventions1.destroyed_at_call cfg
  | .builtin ext _ _ => destroyed_by_builtin ext
  | .cond c _ _ _ => destroyed_by_cond c
  | .jumptable .. => destroyed_by_jumptable
  | _ => []

/-- Machine registers an instruction's footprint attaches to its own operands. -/
def operandClobbers (f : XFunction) : XInstruction → List mreg
  | .parmove srcs .. => if srcs.any (incoming f) then [temp_for_parent_frame] else []
  | .call .. => [.AX]
  | .tailcall .. => .AX :: integerRemaining
  | .builtin (.EF_inline_asm _ _ clobbers) _ _ => destroyed_by_clobber clobbers
  | _ => []

/-- What an instruction defines that its live clobbers spare. -/
def spared : XInstruction → List Nat
  | .op _ _ r | .load _ _ _ r => [r]
  | .call _ _ _ res => res
  | .builtin _ _ res => params_of_builtin_res res
  | _ => []

/-- The precise sides of a footprint edge: between operands (or an operand and what is live
after), a live-clobbered register and what is live after, or an operand-clobbered register and
an operand. -/
theorem foot_cases (cfg : Config.CompilerConfig) (f : XFunction) (ins : XInstruction)
    (A : IndexSet) {x y : Nat} (h : Foot cfg f ins A x y) :
    (x ∈ instrVars ins ∧ (y ∈ A ∨ y ∈ instrVars ins)) ∨
      (∃ m ∈ liveClobbers cfg f ins, x = machineIndex m ∧ y ∈ A ∧ y ∉ spared ins) ∨
      (∃ m ∈ operandClobbers f ins, x = machineIndex m ∧ y ∈ instrVars ins) := by
  cases ins <;> simp only [Foot] at h <;>
    simp only [liveClobbers, operandClobbers, instrVars, spared, List.mem_append, List.mem_cons,
      List.not_mem_nil, mem_erase', mem_setRemove, mem_setOfList, mem_addUses] at h ⊢
  all_goals grind

/-! ## Positions in a block -/

theorem split_append {pre post X Y : List XInstruction} {ins : XInstruction}
    (h : pre ++ ins :: post = X ++ Y) :
    (∃ a, X = pre ++ ins :: a ∧ post = a ++ Y) ∨ (∃ c, Y = c ++ ins :: post ∧ pre = X ++ c) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', hX, hY⟩ | ⟨c', hpre, hY⟩
  · cases a' with
    | nil => exact .inr ⟨[], by simpa using hY.symm, by simpa using hX.symm⟩
    | cons z a'' =>
        simp only [List.cons_append, List.cons.injEq] at hY
        obtain ⟨rfl, rfl⟩ := hY
        exact .inl ⟨a'', hX, rfl⟩
  · exact .inr ⟨c', hY, hpre⟩

/-! ## A variable local to a segment -/

/-- `u` is mentioned only in `seg`, the middle of block `j`, and is dead at both its ends. -/
structure Local (f : XFunction) (L : Liveness) (u j : Nat) (Fpre seg Fpost : List XInstruction) :
    Prop where
  block : ∃ b, f.blocks[j]? = some b ∧ b.instructions = Fpre ++ seg ++ Fpost
  only : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ ins ∈ b.instructions,
    u ∈ instrVars ins → i = j
  outside : ∀ ins ∈ Fpre ++ Fpost, u ∉ instrVars ins
  dead_end : u ∉ Fpost.foldr (liveBefore f) (L.after[j]?.getD {})
  dead_start : u ∉ (seg ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {})
  not_machine : ∀ m, u ≠ machineIndex m

section
variable {f : XFunction} {L : Liveness} {u j : Nat} {Fpre seg Fpost : List XInstruction}

theorem lUse_vars {i : XInstruction} {x : Nat} (h : LUse i x) : x ∈ instrVars i := by
  cases i <;> simp only [LUse] at h <;> first
    | exact TraceConflicts.uses_instrVars h
    | (rename_i e _ _; cases e <;> simp_all [instructionUses, instrVars])

theorem not_live_of {g : XFunction} {c : List XInstruction} {S : IndexSet} {x : Nat}
    (hS : x ∉ S) (hc : ∀ ins ∈ c, x ∉ instrVars ins) : x ∉ c.foldr (liveBefore g) S := by
  intro hx
  rcases foldr_upper g c S x hx with ⟨h, _⟩ | ⟨i, hi, hu⟩
  · exact hS h
  · exact hc i hi (lUse_vars hu)

/-- A local variable is dead at every block boundary. -/
theorem local_boundary (hr : analyzeLiveness f = .ok L) (hpost : PostFixpoint f L)
    (hl : Local f L u j Fpre seg Fpost) (i : Nat) :
    u ∉ L.before[i]?.getD {} ∧ u ∉ L.after[i]?.getD {} := by
  let P : Liveness := ⟨L.before.map fun S => S.erase u, L.after.map fun S => S.erase u⟩
  have getE : ∀ (a : Array IndexSet) (k x : Nat),
      x ∈ (a.map fun S => S.erase u)[k]?.getD {} ↔ x ≠ u ∧ x ∈ a[k]?.getD {} := by
    intro a k x
    rw [Array.getElem?_map]
    cases a[k]? with
    | none => simp
    | some S => simp only [Option.map_some, Option.getD_some, mem_erase']
  have hP : PostFixpoint f P := by
    intro k b hb
    obtain ⟨h1, h2⟩ := hpost k b hb
    refine ⟨fun s hs y hy => ?_, fun y hy => ?_⟩
    · rw [getE] at hy ⊢; exact ⟨hy.1, h1 s hs y hy.2⟩
    · rw [getE]
      have hsub : Sub (P.after[k]?.getD {}) (L.after[k]?.getD {}) := fun z hz => ((getE _ _ z).1 hz).2
      refine ⟨fun hyu => ?_, h2 y (foldr_liveBefore_mono f _ hsub y hy)⟩
      subst hyu
      have hnot : y ∉ P.after[k]?.getD {} := fun h => ((getE _ _ _).1 h).1 rfl
      by_cases hk : k = j
      · subst hk
        obtain ⟨b', hb', hcode⟩ := hl.block
        rw [hb] at hb'; cases hb'
        rw [hcode, List.foldr_append, List.foldr_append] at hy
        refine not_live_of (c := Fpre) ?_ (fun ins hi => hl.outside ins (List.mem_append_left _ hi)) hy
        intro hy'
        have hm := foldr_liveBefore_mono f seg
          (foldr_liveBefore_mono f Fpost hsub) y hy'
        exact hl.dead_start (by rw [List.foldr_append]; exact hm)
      · exact not_live_of hnot (fun ins hi hu => hk (hl.only k b hb ins hi hu)) hy
  have hb := analyzeLiveness_least hr hP i
  exact ⟨fun h => ((getE _ _ _).1 (hb.1 u h)).1 rfl, fun h => ((getE _ _ _).1 (hb.2 u h)).1 rfl⟩

/-- An instruction whose footprint touches a local variable lies in its segment. -/
theorem local_position (hr : analyzeLiveness f = .ok L) (hpost : PostFixpoint f L)
    (hl : Local f L u j Fpre seg Fpost) {i : Nat} {b : XBlock} {pre post : List XInstruction}
    {ins : XInstruction} (hb : f.blocks[i]? = some b) (hs : b.instructions = pre ++ ins :: post)
    (hu : u ∈ post.foldr (liveBefore f) (L.after[i]?.getD {}) ∨ u ∈ instrVars ins) :
    i = j ∧ ∃ a c, seg = a ++ ins :: c ∧ post = c ++ Fpost := by
  have hdead := local_boundary hr hpost hl
  -- `u` is mentioned by `ins` or by a later instruction of the block.
  have hij : i = j := by
    rcases hu with hu | hu
    · rcases foldr_upper f post _ u hu with ⟨h, _⟩ | ⟨k, hk, hk'⟩
      · exact absurd h (hdead i).2
      · exact hl.only i b hb k (by rw [hs]; simp [hk]) (lUse_vars hk')
    · exact hl.only i b hb ins (by rw [hs]; simp) hu
  subst hij
  refine ⟨rfl, ?_⟩
  obtain ⟨b', hb', hcode⟩ := hl.block
  rw [hb] at hb'; cases hb'
  rw [hs, List.append_assoc] at hcode
  rcases split_append hcode with ⟨a, hpre, hpost'⟩ | ⟨c, hrest, hpre⟩
  · -- `ins` in `Fpre`
    exfalso
    rcases hu with hu | hu
    · rw [hpost', List.foldr_append] at hu
      refine not_live_of hl.dead_start (fun k hk => hl.outside k ?_) hu
      rw [hpre]; simp [hk]
    · exact hl.outside ins (by rw [hpre]; simp) hu
  · rcases split_append hrest.symm with ⟨a, hseg, hpost'⟩ | ⟨c', hFpost, hc⟩
    · exact ⟨c, a, hseg, hpost'⟩
    · -- `ins` in `Fpost`
      exfalso
      rcases hu with hu | hu
      · refine not_live_of (hdead _).2 (fun k hk => hl.outside k ?_) hu
        rw [hFpost]; simp [hk]
      · exact hl.outside ins (by rw [hFpost]; simp) hu

/-- **D1, positional form.** Every interference edge at a local variable comes from the footprint
of an instruction of its segment, at the live set after that instruction. -/
theorem local_foot (cfg : Config.CompilerConfig) (hr : analyzeLiveness f = .ok L)
    (hpost : PostFixpoint f L) (hl : Local f L u j Fpre seg Fpost) {w : Nat}
    (hadj : Adj (buildInterference cfg f L) u w) :
    ∃ a ins c, seg = a ++ ins :: c ∧
      (Foot cfg f ins ((c ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {})) u w ∨
        Foot cfg f ins ((c ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {})) w u) := by
  have hdead := local_boundary hr hpost hl
  rcases buildInterference_foot cfg f L hadj with h | h
  · rcases h with ⟨m, _, hx, _⟩ | ⟨i, b, pre, ins, post, hb, hs, hf⟩
    · exact absurd hx (hl.not_machine m)
    · obtain ⟨hx, -⟩ := foot_sides cfg f ins _ hf
      have hux : u ∈ instrVars ins := by
        simp only [FX, List.mem_append, List.mem_map] at hx
        rcases hx with hx | ⟨m, _, hm⟩
        · exact hx
        · exact absurd hm.symm (hl.not_machine m)
      obtain ⟨rfl, a, c, hseg, rfl⟩ := local_position hr hpost hl hb hs (.inr hux)
      exact ⟨a, ins, c, hseg, .inl hf⟩
  · rcases h with ⟨m, _, _, hy⟩ | ⟨i, b, pre, ins, post, hb, hs, hf⟩
    · exact absurd hy (hdead f.entry).1
    · obtain ⟨-, hy⟩ := foot_sides cfg f ins _ hf
      obtain ⟨rfl, a, c, hseg, rfl⟩ := local_position hr hpost hl hb hs hy
      exact ⟨a, ins, c, hseg, .inr hf⟩

/-- **D1, structural part.** Every interference neighbour of a local variable is mentioned or
clobbered by an instruction of its segment, or live at the segment's end. -/
theorem local_neighbours (cfg : Config.CompilerConfig) (hr : analyzeLiveness f = .ok L)
    (hpost : PostFixpoint f L) (hl : Local f L u j Fpre seg Fpost) {w : Nat}
    (hadj : Adj (buildInterference cfg f L) u w) :
    (∃ ins ∈ seg, w ∈ FX cfg ins) ∨ w ∈ Fpost.foldr (liveBefore f) (L.after[j]?.getD {}) := by
  -- What is live after an instruction of `seg` is used later in `seg` or live at its end.
  have later : ∀ a c ins, seg = a ++ ins :: c → ∀ y,
      y ∈ (c ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {}) ∨ y ∈ instrVars ins →
      (∃ k ∈ seg, y ∈ FX cfg k) ∨ y ∈ Fpost.foldr (liveBefore f) (L.after[j]?.getD {}) := by
    intro a c ins hseg y hy
    rcases hy with hy | hy
    · rw [List.foldr_append] at hy
      rcases foldr_upper f c _ y hy with ⟨h, _⟩ | ⟨k, hk, hk'⟩
      · exact .inr h
      · refine .inl ⟨k, by rw [hseg]; simp [hk], List.mem_append_left _ (lUse_vars hk')⟩
    · exact .inl ⟨ins, by rw [hseg]; simp, List.mem_append_left _ hy⟩
  obtain ⟨a, ins, c, hseg, hf | hf⟩ := local_foot cfg hr hpost hl hadj
  · exact later a c ins hseg w (foot_sides cfg f ins _ hf).2
  · exact .inl ⟨ins, by rw [hseg]; simp, (foot_sides cfg f ins _ hf).1⟩

/-- **D1, positional cases.** A neighbour `w` of a local variable `u` meets it at one instruction
`ins` of the segment, followed in the segment by `c`: both are mentioned by `ins` or read in `c`
(and `w` may instead be live at the segment's end); or `w` is a live clobber of `ins` and `u` is
read in `c`; or `w` is an operand clobber of `ins` and `u` an operand. -/
theorem local_cases (cfg : Config.CompilerConfig) (hr : analyzeLiveness f = .ok L)
    (hpost : PostFixpoint f L) (hl : Local f L u j Fpre seg Fpost) {w : Nat}
    (hadj : Adj (buildInterference cfg f L) u w) :
    ∃ a ins c, seg = a ++ ins :: c ∧
      (((w ∈ instrVars ins ∨ w ∈ Fpost.foldr (liveBefore f) (L.after[j]?.getD {}) ∨
          ∃ k ∈ c, LUse k w) ∧ (u ∈ instrVars ins ∨ ∃ k ∈ c, LUse k u)) ∨
      (∃ m ∈ liveClobbers cfg f ins, w = machineIndex m ∧ (∃ k ∈ c, LUse k u) ∧ u ∉ spared ins) ∨
      (∃ m ∈ operandClobbers f ins, w = machineIndex m ∧ u ∈ instrVars ins)) := by
  have hA : ∀ (c : List XInstruction) y,
      y ∈ (c ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {}) →
      y ∈ Fpost.foldr (liveBefore f) (L.after[j]?.getD {}) ∨ ∃ k ∈ c, LUse k y := by
    intro c y hy
    rw [List.foldr_append] at hy
    rcases foldr_upper f c _ y hy with ⟨h, _⟩ | h
    · exact .inl h
    · exact .inr h
  have hU : ∀ (c : List XInstruction),
      u ∈ (c ++ Fpost).foldr (liveBefore f) (L.after[j]?.getD {}) → ∃ k ∈ c, LUse k u :=
    fun c h => (hA c u h).resolve_left hl.dead_end
  obtain ⟨a, ins, c, hseg, hf | hf⟩ := local_foot cfg hr hpost hl hadj
  · refine ⟨a, ins, c, hseg, ?_⟩
    rcases foot_cases cfg f ins _ hf with ⟨hu, hw | hw⟩ | ⟨m, -, hm, -⟩ | ⟨m, -, hm, -⟩
    · exact .inl ⟨(hA c w hw).elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), .inl hu⟩
    · exact .inl ⟨.inl hw, .inl hu⟩
    · exact absurd hm (hl.not_machine m)
    · exact absurd hm (hl.not_machine m)
  · refine ⟨a, ins, c, hseg, ?_⟩
    rcases foot_cases cfg f ins _ hf with ⟨hw, hu | hu⟩ | ⟨m, hm, rfl, hu, hs⟩ | h
    · exact .inl ⟨.inl hw, .inr (hU c hu)⟩
    · exact .inl ⟨.inl hw, .inl hu⟩
    · exact .inr (.inl ⟨m, hm, rfl, hU c hu, hs⟩)
    · exact .inr (.inr h)

end

end CompCert4Lean.Allocator.Complete.LocalCompetitors
