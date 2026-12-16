import CompCert4Lean.Allocator.Complete.ColoringProper
import CompCert4Lean.Allocator.Complete.WellFormed

/-!
# The emitter's interference edges

`buildInterference_emitEdges`: the graph `buildInterference` builds has the two kinds of edge the
LTL emitter relies on (`EmitEdges`): each parallel move's integer and float temporaries against
every source and destination, and a two-address operation's result against its other arguments.
`instructionInterference` adds both directly; building the graph only adds edges, so they survive
(same structure as `InterferenceSound.interference_sound`).
-/

namespace CompCert4Lean.Allocator.Complete.LTLReady

open InterferenceSound LivenessSound Common.AST X86.Machregs

/-- Interference edges the emitter relies on. -/
def InsEdges (G : Interference) : XInstruction → Prop
  | .parmove sources destinations integerTemp floatTemp =>
      ∀ x ∈ sources ++ destinations, Adj G integerTemp x ∧ Adj G floatTemp x
  | .op operation (source :: rest) result =>
      twoAddress operation = true → ∀ x ∈ rest, x ≠ source → x ≠ result → Adj G result x
  | _ => True

def EmitEdges (G : Interference) (f : XFunction) : Prop :=
  ∀ block ∈ f.blocks.toList, ∀ instruction ∈ block.instructions, InsEdges G instruction


/-- The emitter's edges for one instruction with live-out set `A`. -/
def emitPairs : XInstruction → IndexSet → List (Nat × IndexSet)
  | .parmove sources destinations integerTemp floatTemp, _ =>
      [(integerTemp, setOfList (sources ++ destinations)),
        (floatTemp, setOfList (sources ++ destinations))]
  | .op operation (source :: rest) result, A =>
      if twoAddress operation then [(result, (addUses rest A).erase source)] else []
  | _, _ => []

theorem instr_emit (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction) (A : IndexSet)
    (G : Interference) :
    Grows G (instructionInterference cfg f i A G) ∧
    Covers (instructionInterference cfg f i A G) (emitPairs i A) := by
  have hg := (instr_sound cfg f i A G).1
  have hc := costs_grows f i G
  have none : emitPairs i A = [] → Covers (instructionInterference cfg f i A G) (emitPairs i A) :=
    fun h p hp => by rw [h] at hp; cases hp
  cases i with
  | parmove ss ds it ft =>
      refine ⟨hg, ?_⟩
      simp only [instructionInterference, Id.run, emitPairs, bind, pure, forIn_id_yield]
      have h1 := chain0 (start hc) (foldl_grows (ss.zip ds) (fun x s => graphPreference x.1 x.2 s)
        (fun _ _ => preference_grows _ _ _) _)
      have h2 := chain0 h1 ((foldLive_sound (fun d => d) (fun _ => setRemove ds A)
        (it :: ft :: ds) _).1.trans (pairwise_sound ds _).1)
      have h3 := chain (chain h2 (live_cov it (setOfList (ss ++ ds)) _))
        (live_cov ft (setOfList (ss ++ ds)) _)
      split
      · exact (chain0 h3 (live_cov _ _ _).1).2
      · exact h3.2
  | op o args r =>
      refine ⟨hg, ?_⟩
      cases args with
      | nil => exact none rfl
      | cons s rest =>
          simp only [instructionInterference, Id.run, emitPairs, pure]
          have h1 := chain0 (start hc) (live_cov r A _).1
          by_cases ht : twoAddress o = true
          · simp only [ht, ↓reduceIte]
            exact (chain0 (chain (chain0 h1 (preference_grows _ _ _)) (live_cov _ _ _))
              (destroyed_sound _ _ _).1).2
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]
            exact (chain0 h1 (destroyed_sound _ _ _).1).2
  | _ => exact ⟨hg, none rfl⟩

theorem block_emit (cfg : Config.CompilerConfig) (f : XFunction) (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference),
      let res := is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)
      res.1 = is.foldr (liveBefore f) A0 ∧ Grows G0 res.2 ∧
      ∀ pre ins post, is = pre ++ ins :: post →
        Covers res.2 (emitPairs ins (post.foldr (liveBefore f) A0))
  | [], G0 => ⟨rfl, Grows.refl G0, fun pre _ _ h => by cases pre <;> cases h⟩
  | i :: rest, G0 => by
      obtain ⟨h1, h2, h3⟩ := block_emit cfg f A0 rest G0
      dsimp only at h1 h2 h3 ⊢
      rw [List.foldr_cons]
      dsimp only
      rw [h1]
      have hi := instr_emit cfg f i (rest.foldr (liveBefore f) A0)
        (rest.foldr (fun instruction (live, graph) =>
          (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2
      refine ⟨rfl, h2.trans hi.1, fun pre ins post h => ?_⟩
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hi.2
      | cons p pre =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact (h3 pre ins post h.2).grow hi.1

theorem interference_emit (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) :
    ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ pre ins post, b.instructions = pre ++ ins :: post →
      Covers (buildInterference cfg f L)
        (emitPairs ins (post.foldr (liveBefore f) (L.after[i]?.getD {}))) := by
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
      Covers G (emitPairs ins (post.foldr (liveBefore f) (L.after[i]?.getD {})))
  have hstep : ∀ k G, I k G → Grows G (step k G) ∧ I (k + 1) (step k G) := by
    intro k G hI
    simp only [step]
    split
    · rename_i block hblock
      obtain ⟨_, hg, hc⟩ := block_emit cfg f (L.after[k]?.getD {}) block.instructions G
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
  have hg := (destroyed_sound destroyed_at_function_entry (L.before[f.entry]?.getD {})
    ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0)).1
  exact fun i b hb pre ins post h => (hI i b (Array.getElem?_eq_some_iff.mp hb).1 hb pre ins post h).grow hg

/-- **Emitter edges.** On a well-formed function of emitter shape, the interference graph has the
parallel-move temporary and two-address edges the emitter needs. -/
theorem buildInterference_emitEdges (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness)
    (hwf : XWellFormed f) (hshape : EmitShape f) : EmitEdges (buildInterference cfg f L) f := by
  intro block hblock instruction hinstruction
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hblock
  have hb : f.blocks[i]? = some block := by
    rw [Array.getElem?_eq_getElem (by simpa using hi)]; simp [← hbi]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hinstruction
  have hcov := interference_emit cfg f L i block hb pre instruction post hsplit
  have hsize := (buildInterference_good cfg f L).2
  have hbound : ∀ x ∈ instrVars instruction, x < (buildInterference cfg f L).adjacency.size :=
    fun x hx => hsize ▸ ((hwf.2 block hblock).2 instruction hinstruction).1 x hx
  have hsh := hshape block hblock instruction hinstruction
  cases instruction with
  | parmove ss ds it ft =>
      obtain ⟨-, -, hni, hnf, -⟩ := hsh
      intro x hx
      have hxs : x ∈ setOfList (ss ++ ds) := (mem_setOfList _ _).2 hx
      have hxb := hbound x (by
        simp only [instrVars, List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h])
      constructor
      · exact (hcov (it, setOfList (ss ++ ds)) (by simp [emitPairs]) x hxs
          (fun h => hni ((show it = x from h) ▸ hx)) (hbound _ (by simp [instrVars])) hxb).1
      · exact (hcov (ft, setOfList (ss ++ ds)) (by simp [emitPairs]) x hxs
          (fun h => hnf ((show ft = x from h) ▸ hx)) (hbound _ (by simp [instrVars])) hxb).1
  | op o args r =>
      cases args with
      | nil => trivial
      | cons s rest =>
          intro ht x hx hxs hxr
          have hmem : x ∈ (addUses rest (post.foldr (liveBefore f) (L.after[i]?.getD {}))).erase s :=
            mem_erase'.2 ⟨hxs, (mem_addUses _ _ _).2 (Or.inr hx)⟩
          exact (hcov (r, (addUses rest (post.foldr (liveBefore f) (L.after[i]?.getD {}))).erase s)
            (by simp [emitPairs, ht]) x hmem (Ne.symm hxr)
            (hbound _ (by simp [instrVars])) (hbound _ (by simp [instrVars, hx]))).1
  | _ => trivial

end CompCert4Lean.Allocator.Complete.LTLReady
