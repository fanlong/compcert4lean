import CompCert4Lean.Allocator.Complete.SlotSeparation

/-!
# Where interference edges come from (F1)

`Foot cfg f ins A x y` lists, per instruction kind, the ordered pairs `(x, y)` that
`instructionInterference cfg f ins A` may join, where `A` is the live-out set:
* `x` is the node the code calls `graphLive` on: a definition, a parmove scratch temporary, a
  destroyed machine register (`temp_for_parent_frame`, call clobbers, asm clobbers, ...) or a
  two-address result;
* `y` ranges over the set it is joined to: the live-out set, adjusted, or the instruction's own
  uses and definitions.

`buildInterference_foot`: every edge of `buildInterference cfg f L` is an entry edge (a register
destroyed at function entry against the entry live-in set), or `Foot` holds in one direction
at some instruction of some block, with `A` the live-out set of that instruction.
`foot_sub` is the coarse form: one endpoint is in `footDefs`, the other is live-out, a use or
in `footDefs`.
-/

namespace CompCert4Lean.Allocator.Complete.InterferenceFootprint

open CompCert4Lean.Allocator.Complete ColoringSound InterferenceSound LivenessSound SlotSeparation
open Common.AST Backend.Locations X86.Machregs

/-- The pairs `instructionInterference` may join at `ins` with live-out set `A`. -/
def Foot (cfg : Config.CompilerConfig) (f : XFunction) : XInstruction → IndexSet → Nat → Nat → Prop
  | .move s d, A, x, y | .reload s d, A, x, y | .spill s d, A, x, y =>
      (x = d ∧ y ∈ A.erase s) ∨
        (incoming f s = true ∧ x = machineIndex temp_for_parent_frame ∧ y ∈ A)
  | .parmove srcs ds it ft, A, x, y =>
      (x ∈ it :: ft :: ds ∧ y ∈ setRemove ds A) ∨ (x ∈ ds ∧ y ∈ setOfList ds) ∨
        ((x = it ∨ x = ft) ∧ y ∈ setOfList (srcs ++ ds)) ∨
        (srcs.any (incoming f) = true ∧ x = machineIndex temp_for_parent_frame ∧
          y ∈ addUses ds (setRemove ds A))
  | .op op args r, A, x, y =>
      (x = r ∧ y ∈ A) ∨
        (twoAddress op = true ∧ ∃ s rest, args = s :: rest ∧ x = r ∧ y ∈ (addUses rest A).erase s) ∨
        (∃ m ∈ destroyed_by_op op, x = machineIndex m ∧ y ∈ A.erase r)
  | .load chunk addr _ r, A, x, y =>
      (x = r ∧ y ∈ A) ∨ (∃ m ∈ destroyed_by_load chunk addr, x = machineIndex m ∧ y ∈ A.erase r)
  | .store chunk addr _ _, A, x, y => ∃ m ∈ destroyed_by_store chunk addr, x = machineIndex m ∧ y ∈ A
  | .call _ target _ results, A, x, y =>
      (∃ m ∈ X86.Conventions1.destroyed_at_call cfg, x = machineIndex m ∧ y ∈ setRemove results A) ∨
        (x = machineIndex .AX ∧ y ∈ setOfList (targetUses target))
  | .tailcall _ target _, A, x, y =>
      ∃ m ∈ (.AX :: integerRemaining : List mreg), x = machineIndex m ∧ y ∈ setOfList (targetUses target)
  | .builtin ext args res, A, x, y =>
      (x ∈ params_of_builtin_res res ∧ y ∈ setRemove (params_of_builtin_res res) A) ∨
        (x ∈ params_of_builtin_res res ∧ y ∈ setOfList (params_of_builtin_res res)) ∨
        (∃ m ∈ destroyed_by_builtin ext, x = machineIndex m ∧ y ∈ setRemove (params_of_builtin_res res) A) ∨
        (∃ text sg clobbers, ext = .EF_inline_asm text sg clobbers ∧
          ∃ m ∈ destroyed_by_clobber clobbers, x = machineIndex m ∧
            y ∈ setOfList (params_of_builtin_args args ++ params_of_builtin_res res))
  | .cond c _ _ _, A, x, y => ∃ m ∈ destroyed_by_cond c, x = machineIndex m ∧ y ∈ A
  | .jumptable _ _, A, x, y => ∃ m ∈ destroyed_by_jumptable, x = machineIndex m ∧ y ∈ A
  | _, _, _, _ => False

/-- `Foot` grows with the live set. -/
theorem foot_mono (cfg : Config.CompilerConfig) (f : XFunction) (ins : XInstruction)
    {A B : IndexSet} (hAB : LivenessSound.Sub A B) {x y : Nat} (h : Foot cfg f ins A x y) :
    Foot cfg f ins B x y := by
  have e : ∀ k z, z ∈ A.erase k → z ∈ B.erase k := fun k z hz =>
    LivenessSound.mem_erase'.2 ⟨(LivenessSound.mem_erase'.1 hz).1, hAB z (LivenessSound.mem_erase'.1 hz).2⟩
  have r : ∀ l z, z ∈ setRemove l A → z ∈ setRemove l B := fun l z hz => by
    rw [LivenessSound.mem_setRemove] at hz ⊢; exact ⟨hAB z hz.1, hz.2⟩
  have u : ∀ l z, z ∈ addUses l A → z ∈ addUses l B := fun l z hz => by
    rw [LivenessSound.mem_addUses] at hz ⊢; exact hz.imp_left (hAB z)
  cases ins <;> simp only [Foot] at h ⊢
  case move | reload | spill => exact h.imp (fun h => ⟨h.1, e _ _ h.2⟩) fun h => ⟨h.1, h.2.1, hAB _ h.2.2⟩
  case parmove srcs ds it ft =>
    rcases h with h | h | h | h
    · exact .inl ⟨h.1, r _ _ h.2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h.1, h.2.1, ?_⟩))
      rw [LivenessSound.mem_addUses] at h ⊢
      exact h.2.2.imp_left (r _ _)
  case op =>
    rcases h with h | ⟨h1, s, rest, h2, h3, h4⟩ | ⟨m, hm, h1, h2⟩
    · exact .inl ⟨h.1, hAB _ h.2⟩
    · refine .inr (.inl ⟨h1, s, rest, h2, h3, ?_⟩)
      have := LivenessSound.mem_erase'.1 h4
      exact LivenessSound.mem_erase'.2 ⟨this.1, u _ _ this.2⟩
    · exact .inr (.inr ⟨m, hm, h1, e _ _ h2⟩)
  case load =>
    exact h.imp (fun h => ⟨h.1, hAB _ h.2⟩) fun ⟨m, hm, h1, h2⟩ => ⟨m, hm, h1, e _ _ h2⟩
  case store | cond | jumptable =>
    obtain ⟨m, hm, h1, h2⟩ := h; exact ⟨m, hm, h1, hAB _ h2⟩
  case call =>
    exact h.imp (fun ⟨m, hm, h1, h2⟩ => ⟨m, hm, h1, r _ _ h2⟩) id
  case tailcall => exact h
  case builtin =>
    rcases h with h | h | ⟨m, hm, h1, h2⟩ | h
    · exact .inl ⟨h.1, r _ _ h.2⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨m, hm, h1, r _ _ h2⟩))
    · exact .inr (.inr (.inr h))

section
variable {R : Nat → Nat → Prop} (hsym : ∀ x y, R x y → R y x)
include hsym

theorem destroyed_R' (regs : List mreg) (S : IndexSet) (G : Interference)
    (hm : ∀ m ∈ regs, ∀ o ∈ S, R (machineIndex m) o) (h : EdgesR R G) :
    EdgesR R (graphDestroyed regs S G) :=
  foldl_R regs (fun m g => graphLive (machineIndex m) S g)
    (fun m hm' _ hH => live_R hsym _ _ _ (hm m hm') hH) G h

theorem instr_foot (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction) (A : IndexSet)
    (hi : ∀ x y, Foot cfg f i A x y → R x y) (G : Interference) (h : EdgesR R G) :
    EdgesR R (instructionInterference cfg f i A G) := by
  have hc := costs_R f i G h
  cases i <;> simp only [Foot] at hi <;>
    simp only [instructionInterference, Id.run, bind, pure, forIn_id_yield]
  all_goals
    repeat (first | with_reducible exact hc | assumption |
      with_reducible apply live_R hsym | with_reducible apply preference_R |
      with_reducible apply destroyed_R' hsym | with_reducible apply pairwise_R hsym |
      (with_reducible apply foldl_R; intro _ _ _ _) | split |
      (intro m hm o ho; apply hi; grind) | (intro o ho; apply hi; grind))

theorem block_foot (cfg : Config.CompilerConfig) (f : XFunction) (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference),
      (∀ pre ins post, is = pre ++ ins :: post →
        ∀ x y, Foot cfg f ins (post.foldr (liveBefore f) A0) x y → R x y) →
      EdgesR R G0 →
      EdgesR R (is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2
  | [], _, _, h => h
  | i :: rest, G0, hi, h => by
      rw [List.foldr_cons]
      have e := (block_sound cfg f A0 rest G0).1
      simp only at e ⊢
      rw [e]
      refine instr_foot hsym cfg f i _ (hi [] i rest rfl) _ ?_
      exact block_foot cfg f A0 rest G0 (fun pre ins post hs => hi (i :: pre) ins post (by simp [hs])) h

/-- Every edge of the interference graph satisfies `R`, given that `R` holds for the entry
edges and for the pairs `Foot` lists at each instruction. -/
theorem buildInterference_foot_R (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (hentry : ∀ m ∈ destroyed_at_function_entry, ∀ o ∈ L.before[f.entry]?.getD ({} : IndexSet),
      R (machineIndex m) o)
    (hblk : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b →
      ∀ (pre : List XInstruction) (ins : XInstruction) post, b.instructions = pre ++ ins :: post →
      ∀ x y, Foot cfg f ins (post.foldr (liveBefore f) (L.after[i]?.getD {})) x y → R x y) :
    EdgesR R (buildInterference cfg f L) := by
  let step : Nat → Interference → Interference := fun index graph =>
    match f.blocks[index]? with
    | some block => (block.instructions.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
        (L.after[index]?.getD {}, graph)).2
    | none => graph
  let G0 : Interference := ⟨Array.replicate f.variables.size (∅ : IndexSet),
    Array.replicate f.variables.size (∅ : IndexSet), Array.replicate f.variables.size ({} : SpillCost), ∅⟩
  have hstep : ∀ k G, EdgesR R G → EdgesR R (step k G) := by
    intro k G hG
    simp only [step]
    split
    · rename_i block hb
      exact block_foot hsym cfg f _ block.instructions G (hblk k block hb) hG
    · exact hG
  have hfold : ∀ (l : List Nat) G, EdgesR R G → EdgesR R (l.foldl (fun G index => step index G) G) := by
    intro l
    induction l with
    | nil => intro G h; exact h
    | cons a l ih => intro G h; exact ih _ (hstep a G h)
  have h0 : EdgesR R G0 := by
    intro x y h
    unfold Adj at h
    simp only [G0] at h
    rw [Array.getElem?_replicate] at h
    split at h <;> simp at h
  have hloop : buildInterference cfg f L = graphDestroyed destroyed_at_function_entry
      (L.before[f.entry]?.getD {}) ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0) := by
    unfold buildInterference
    simp only [Id.run]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_eq_foldl_of _ _ _ step (fun index g => by
      simp only [step]
      cases f.blocks[index]? <;> rfl)]
    have hr : [:f.blocks.size].start = 0 ∧ [:f.blocks.size].size = f.blocks.size ∧
        [:f.blocks.size].step = 1 := by simp [Std.Legacy.Range.size]
    rw [hr.1, hr.2.1, hr.2.2]
    rfl
  rw [hloop]
  exact destroyed_R' hsym _ _ _ hentry (hfold _ G0 h0)

end

/-- An edge `buildInterference` may add, read in one direction: a register destroyed at function
entry against the entry live-in set, or a `Foot` pair at an instruction of a block, with the
instruction's live-out set. -/
def FootEdge (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) (x y : Nat) : Prop :=
  (∃ m ∈ destroyed_at_function_entry, x = machineIndex m ∧
    y ∈ L.before[f.entry]?.getD ({} : IndexSet)) ∨
  ∃ (i : Nat) (b : XBlock) (pre : List XInstruction) (ins : XInstruction) (post : List XInstruction),
    f.blocks[i]? = some b ∧ b.instructions = pre ++ ins :: post ∧
    Foot cfg f ins (post.foldr (liveBefore f) (L.after[i]?.getD {})) x y

/-- **F1.** Every interference edge is a `FootEdge` in one of its two directions. -/
theorem buildInterference_foot (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    {x y : Nat} (h : Adj (buildInterference cfg f L) x y) :
    FootEdge cfg f L x y ∨ FootEdge cfg f L y x :=
  buildInterference_foot_R (R := fun x y => FootEdge cfg f L x y ∨ FootEdge cfg f L y x)
    (fun _ _ h => h.symm) cfg f L
    (fun m hm o ho => .inl (.inl ⟨m, hm, rfl, ho⟩))
    (fun i b hb pre ins post hs x y hf => .inl (.inr ⟨i, b, pre, ins, post, hb, hs, hf⟩)) x y h

end CompCert4Lean.Allocator.Complete.InterferenceFootprint
