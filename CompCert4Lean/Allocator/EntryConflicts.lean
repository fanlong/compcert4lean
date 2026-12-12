import CompCert4Lean.Allocator.TraceConflicts

set_option autoImplicit false

/-!
# Parallel-move conflicts beyond `requiredEdges` (completeness plan §5.8)

`requiredEdges` records the conflicts the validator's transfer function needs at every
instruction. The entry moves also need two more that `instructionInterference` adds for a parallel
move (`extraEdges`): its destinations pairwise, and, when a source is an incoming slot, the
frame-access register `AX` (`temp_for_parent_frame`, destroyed by `Lgetstack Incoming`) against
the destinations and what lives across. `trace_extra` turns them into `Loc.diff` of the final
coloring. The graph-building argument is `interference_sound`'s, over an arbitrary edge function
(`covers_all`).
-/

namespace CompCert4Lean.Allocator.EntryConflicts
open CompCert4Lean.Allocator ColoringProper ColoringSound InterferenceSound LivenessSound XTLFixed
open TraceConflicts BudgetAnnotation
open Common.AST Backend.Locations X86.Machregs

/-- The parallel-move edges `instructionInterference` adds besides `requiredEdges`. -/
def extraEdges (f : XFunction) : XInstruction → IndexSet → List (Nat × IndexSet)
  | .parmove ss ds _ _, A => ds.map (fun d => (d, setOfList ds)) ++
      (if ss.any (incoming f) then
        [(machineIndex temp_for_parent_frame, addUses ds (setRemove ds A))] else [])
  | _, _ => []

theorem instr_extra (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction)
    (A : IndexSet) (G : Interference) :
    Covers (instructionInterference cfg f i A G) (extraEdges f i A) := by
  cases i with
  | parmove ss ds it ft =>
      have hc := costs_grows f (.parmove ss ds it ft) G
      simp only [instructionInterference, Id.run, extraEdges, bind, pure, forIn_id_yield]
      have h1 := chain0 (start hc) (foldl_grows (ss.zip ds) (fun x s => graphPreference x.1 x.2 s)
        (fun _ _ => preference_grows _ _ _) _)
      have h2 := chain0 h1 (foldLive_sound (fun d => d) (fun _ => setRemove ds A) (it :: ft :: ds) _).1
      have h3 := chain0 (chain h2 (pairwise_sound ds _))
        ((live_cov it (setOfList (ss ++ ds)) _).1.trans (live_cov ft (setOfList (ss ++ ds)) _).1)
      split
      · have h4 := chain h3 (live_cov (machineIndex temp_for_parent_frame) (addUses ds (setRemove ds A)) _)
        simpa only [List.nil_append] using h4.2
      · simpa only [List.nil_append, List.append_nil] using h3.2
  | _ => intro p hp; simp [extraEdges] at hp

/-! ## The graph covers any per-instruction edge function -/

section Generic

variable (cfg : Config.CompilerConfig) (f : XFunction)
  (R : XInstruction → IndexSet → List (Nat × IndexSet))
  (hR : ∀ i A G, Covers (instructionInterference cfg f i A G) (R i A))

include hR in
theorem block_covers (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference),
      let res := is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)
      res.1 = is.foldr (liveBefore f) A0 ∧ Grows G0 res.2 ∧
      ∀ pre ins post, is = pre ++ ins :: post → Covers res.2 (R ins (post.foldr (liveBefore f) A0))
  | [], G0 => ⟨rfl, Grows.refl G0, fun pre _ _ h => by cases pre <;> cases h⟩
  | i :: rest, G0 => by
      obtain ⟨h1, h2, h3⟩ := block_covers A0 rest G0
      dsimp only at h1 h2 h3 ⊢
      rw [List.foldr_cons]
      dsimp only
      rw [h1]
      have hg := (instr_sound cfg f i (rest.foldr (liveBefore f) A0)
        (rest.foldr (fun instruction (live, graph) =>
          (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2).1
      have hi := hR i (rest.foldr (liveBefore f) A0)
        (rest.foldr (fun instruction (live, graph) =>
          (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2
      refine ⟨rfl, h2.trans hg, fun pre ins post h => ?_⟩
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hi
      | cons p pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact (h3 pre ins post h.2).grow hg

include hR in
theorem covers_all (L : Liveness) :
    ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ pre ins post, b.instructions = pre ++ ins :: post →
      Covers (buildInterference cfg f L) (R ins (post.foldr (liveBefore f) (L.after[i]?.getD {}))) := by
  let step : Nat → Interference → Interference := fun index graph =>
    match f.blocks[index]? with
    | some block => (block.instructions.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
        (L.after[index]?.getD {}, graph)).2
    | none => graph
  let G0 : Interference := ⟨Array.replicate f.variables.size (∅ : IndexSet),
    Array.replicate f.variables.size (∅ : IndexSet), Array.replicate f.variables.size ({} : SpillCost), ∅⟩
  let I : Nat → Interference → Prop := fun k G =>
    ∀ (i : Nat) (b : XBlock), i < k → f.blocks[i]? = some b → ∀ pre ins post, b.instructions = pre ++ ins :: post →
      Covers G (R ins (post.foldr (liveBefore f) (L.after[i]?.getD {})))
  have hstep : ∀ k G, I k G → Grows G (step k G) ∧ I (k + 1) (step k G) := by
    intro k G hI
    simp only [step]
    split
    · rename_i block hblock
      obtain ⟨_, hg, hc⟩ := block_covers cfg f R hR (L.after[k]?.getD {}) block.instructions G
      refine ⟨hg, fun i b hi hb pre ins post h => ?_⟩
      by_cases hik : i = k
      · subst hik
        rw [hblock] at hb; cases hb
        exact hc pre ins post h
      · exact (hI i b (by omega) hb pre ins post h).grow hg
    · rename_i hnone
      refine ⟨Grows.refl G, fun i b hi hb pre ins post h => ?_⟩
      by_cases hik : i = k
      · subst hik; exact absurd hb (by rw [hnone]; simp)
      · exact hI i b (by omega) hb pre ins post h
  have hfold : ∀ n k G, I k G → I (k + n) ((List.range' k n).foldl (fun G index => step index G) G) := by
    intro n
    induction n with
    | zero => intro k G h; simpa using h
    | succ n ih =>
        intro k G h
        rw [List.range'_succ, List.foldl_cons]
        have := ih (k + 1) _ (hstep k G h).2
        rwa [Nat.add_assoc, Nat.add_comm 1 n] at this
  have hI : I f.blocks.size ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0) := by
    have := hfold f.blocks.size 0 G0 (fun i b hi => by omega)
    simpa using this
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
  obtain ⟨hg, _⟩ := destroyed_sound destroyed_at_function_entry (L.before[f.entry]?.getD {})
    ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0)
  exact fun i b hb pre ins post h => (hI i b (Array.getElem?_eq_some_iff.mp hb).1 hb pre ins post h).grow hg

end Generic

/-! ## In the final coloring -/

theorem extraEdges_fst (f : XFunction) (ins : XInstruction) (A : IndexSet) (p : Nat × IndexSet)
    (hp : p ∈ extraEdges f ins A) : p.1 ∈ instrVars ins ∨ ∃ m, p.1 = machineIndex m := by
  cases ins with
  | parmove ss ds it ft =>
      simp only [extraEdges, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨d, hd, rfl⟩ | hp
      · exact .inl (by simp [instrVars, hd])
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp; exact .inr ⟨_, rfl⟩
        · simp at hp
  | _ => simp [extraEdges] at hp

theorem extraEdges_snd (f : XFunction) (ins : XInstruction) (A : IndexSet) (p : Nat × IndexSet)
    (hp : p ∈ extraEdges f ins A) : ∀ y ∈ p.2, y ∈ instrVars ins ∨ y ∈ A := by
  intro y hy
  cases ins with
  | parmove ss ds it ft =>
      simp only [extraEdges, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨d, hd, rfl⟩ | hp
      · exact .inl (by simp [instrVars, (mem_setOfList _ _).1 hy])
      · split at hp
        · simp only [List.mem_singleton] at hp; subst hp
          rcases (mem_addUses _ _ _).1 hy with h | h
          · exact .inr ((mem_setRemove _ _ _).1 h).1
          · exact .inl (by simp [instrVars, h])
        · simp at hp
  | _ => simp [extraEdges] at hp

/-- At every instruction of the final round, the parallel-move edges hold in the coloring. -/
theorem trace_extra {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    (hslot : SlotEdgesSeparated (buildInterference cfg t.function t.liveness) t.function)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) (pre : List XInstruction)
    (ins : XInstruction) (post : List XInstruction) (hsplit : b.instructions = pre ++ ins :: post) :
    ∀ p ∈ extraEdges t.function ins (post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})),
      ∀ y ∈ p.2, p.1 ≠ y → Loc.diff (locOf t.coloring p.1) (locOf t.coloring y) := by
  obtain ⟨hsz, hp, _, _⟩ := trace_coloring_of h hslot
  obtain ⟨hins, hA⟩ := trace_live_bnd h i b hb pre ins post hsplit
  intro p hp' y hy hne
  have h1 : p.1 < t.function.variables.size := by
    rcases extraEdges_fst _ ins _ p hp' with hv | ⟨m, hm⟩
    · exact hins.1 _ hv
    · rw [hm]; exact ((trace_fixedV h).2 m).1
  have h2 : y < t.function.variables.size := by
    rcases extraEdges_snd _ ins _ p hp' y hy with hv | hv
    · exact hins.1 _ hv
    · exact hA y hv
  have hsize : t.coloring.locations.size = (buildInterference cfg t.function t.liveness).adjacency.size :=
    hsz.trans (buildInterference_good ..).2.symm
  have h1' : p.1 < t.coloring.locations.size := hsz ▸ h1
  have h2' : y < t.coloring.locations.size := hsz ▸ h2
  have hc := covers_all cfg t.function (extraEdges t.function) (instr_extra cfg t.function) t.liveness
    i b hb pre ins post hsplit p hp' y hy hne (hsize ▸ h1') (hsize ▸ h2')
  exact diff_of_locDisjoint (hp _ _ hc.1 hne h1' h2')

end CompCert4Lean.Allocator.EntryConflicts
