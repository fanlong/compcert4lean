import CompCert4Lean.Allocator.Complete.LivenessSound

/-!
# Interference soundness (completeness plan §5.2)

`interference_sound`: the graph `buildInterference` builds from a liveness
`L` contains every edge in `requiredEdges` for every instruction, at that
instruction's live-out set (`post.foldr liveBefore` of the block's live-out
set). Those are the edges the validator's register conflicts need: each
defined variable against what lives across it, and each register killed by
the validator's own `destroyed_by_*`, `destroyed_at_call` and
`destroyed_by_builtin` against what lives across. Entry-live values interfere
with `destroyed_at_function_entry`. Building the graph only adds edges
(`Grows`), so each instruction's edges survive the rest of the pass
(`instr_sound`, `block_sound`).

Edges are recorded in both adjacency directions (`AdjBoth`) for in-bounds
indices; every XTL variable index is in bounds, since adjacency has one entry
per variable.
-/

namespace CompCert4Lean.Allocator.Complete.InterferenceSound
open LivenessSound
open Common.AST X86.Machregs

/-- `y` is recorded as interfering with `x`. -/
def Adj (G : Interference) (x y : Nat) : Prop := y ∈ G.adjacency[x]?.getD {}

/-- `G'` keeps every edge of `G` and its adjacency size. -/
def Grows (G G' : Interference) : Prop :=
  G'.adjacency.size = G.adjacency.size ∧ ∀ x y, Adj G x y → Adj G' x y

theorem Grows.refl (G : Interference) : Grows G G := ⟨rfl, fun _ _ h => h⟩
theorem Grows.trans {G1 G2 G3 : Interference} (h1 : Grows G1 G2) (h2 : Grows G2 G3) : Grows G1 G3 :=
  ⟨h2.1.trans h1.1, fun x y h => h2.2 x y (h1.2 x y h)⟩

theorem grows_of_adjacency {G G' : Interference} (h : G'.adjacency = G.adjacency) : Grows G G' :=
  ⟨by rw [h], fun x y hxy => by unfold Adj; rw [h]; exact hxy⟩

theorem getD_modify (a : Array IndexSet) (i j : Nat) (g : IndexSet → IndexSet) :
    (a.modify i g)[j]?.getD {} = if i = j ∧ j < a.size then g (a[j]?.getD {}) else a[j]?.getD {} := by
  rw [Array.getElem?_modify]
  by_cases h : i = j
  · subst h
    by_cases hj : i < a.size
    · simp [hj, Array.getElem?_eq_getElem hj]
    · simp [hj, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]
  · simp [h]

theorem edge_adjacency (l r : Nat) (G : Interference) (hl : l < G.adjacency.size)
    (hr : r < G.adjacency.size) (hne : l ≠ r) :
    Grows G (graphEdgeFromTouched l r G) ∧ Adj (graphEdgeFromTouched l r G) l r ∧
      Adj (graphEdgeFromTouched l r G) r l := by
  have hres : (graphEdgeFromTouched l r G).adjacency =
      (G.adjacency.modify l (·.insert r)).modify r (·.insert l) := by
    obtain ⟨adj, pref, costs, present⟩ := G
    simp only at hl hr
    simp [graphEdgeFromTouched, graphTouch, hne, hl, hr]
  have hget : ∀ x, (graphEdgeFromTouched l r G).adjacency[x]?.getD {} =
      if x = r then ((if x = l then (G.adjacency[x]?.getD {}).insert r else G.adjacency[x]?.getD {})).insert l
      else if x = l then (G.adjacency[x]?.getD {}).insert r else G.adjacency[x]?.getD {} := by
    intro x
    rw [hres, getD_modify, getD_modify, Array.size_modify]
    by_cases hxr : x = r
    · subst hxr; simp [hr, hne, Ne.symm hne]
    · by_cases hxl : x = l
      · subst hxl; simp [hxr, hl, Ne.symm hxr]
      · simp [hxr, hxl, Ne.symm hxr, Ne.symm hxl]
  refine ⟨⟨by rw [hres]; simp, fun x y h => ?_⟩, ?_, ?_⟩
  · unfold Adj at h ⊢
    rw [hget]
    split <;> (try split) <;> simp_all [mem_insert']
  · unfold Adj; rw [hget, if_neg hne, if_pos rfl]; exact mem_insert'.2 (Or.inl rfl)
  · unfold Adj; rw [hget, if_pos rfl]; exact mem_insert'.2 (Or.inl rfl)

theorem getD_setIfInBounds' (a : Array IndexSet) (i j : Nat) (v : IndexSet) :
    (a.setIfInBounds i v)[j]?.getD {} = if i = j ∧ j < a.size then v else a[j]?.getD {} := by
  rw [Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases hj : i < a.size <;> simp [hj]
  · simp [h]

theorem edge_grows (l r : Nat) (G : Interference) : Grows G (graphEdgeFromTouched l r G) := by
  by_cases hne : l = r
  · subst hne
    exact grows_of_adjacency (by simp [graphEdgeFromTouched, graphTouch])
  by_cases hb : l < G.adjacency.size ∧ r < G.adjacency.size
  · exact (edge_adjacency l r G hb.1 hb.2 hne).1
  have hres : (graphEdgeFromTouched l r G).adjacency =
      (G.adjacency.setIfInBounds l ((G.adjacency[l]?.getD {}).insert r)).setIfInBounds r
        ((G.adjacency[r]?.getD {}).insert l) := by
    obtain ⟨adj, pref, costs, present⟩ := G
    simp only at hb
    have : ¬ (l < adj.size ∧ r < adj.size) := hb
    simp only [graphEdgeFromTouched, graphTouch]
    simp [hne, this]
    intro h1 h2; exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ this
  refine ⟨by rw [hres]; simp, fun x y h => ?_⟩
  unfold Adj at h ⊢
  rw [hres, getD_setIfInBounds', getD_setIfInBounds', Array.size_setIfInBounds]
  split
  · rename_i hx; obtain ⟨rfl, _⟩ := hx; exact mem_insert'.2 (Or.inr h)
  · split
    · rename_i hx; obtain ⟨rfl, _⟩ := hx; exact mem_insert'.2 (Or.inr h)
    · exact h

theorem touch_grows (i : Nat) (G : Interference) : Grows G (graphTouch i G) :=
  grows_of_adjacency rfl

theorem preference_grows (l r : Nat) (G : Interference) : Grows G (graphPreference l r G) := by
  apply grows_of_adjacency
  unfold graphPreference graphTouch
  split <;> rfl

theorem charge_grows (l : List Nat) (a b : Nat) (u st : Bool) (G : Interference) :
    Grows G (charge l a b u st G) := by
  unfold charge
  induction l generalizing G with
  | nil => exact Grows.refl G
  | cons x l ih => exact (grows_of_adjacency rfl).trans (ih _)

theorem costs_grows (f : XFunction) (i : XInstruction) (G : Interference) :
    Grows G (instructionCosts f i G) := by
  unfold instructionCosts
  repeat (first | exact Grows.refl _ | exact charge_grows .. | exact (charge_grows ..).trans (charge_grows ..) | split)

/-- `graphLive index live` adds an edge between `index` and every in-bounds member of `live`. -/
theorem live_sound (index : Nat) (live : IndexSet) (G : Interference) :
    Grows G (graphLive index live G) ∧ ∀ y ∈ live, index ≠ y → index < G.adjacency.size →
      y < G.adjacency.size → Adj (graphLive index live G) index y ∧ Adj (graphLive index live G) y index := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have gen : ∀ (l : List Nat) (H : Interference),
      Grows H (l.foldl (fun graph other => graphEdgeFromTouched index other graph) H) ∧
      ∀ y ∈ l, index ≠ y → index < H.adjacency.size → y < H.adjacency.size →
        Adj (l.foldl (fun graph other => graphEdgeFromTouched index other graph) H) index y ∧
        Adj (l.foldl (fun graph other => graphEdgeFromTouched index other graph) H) y index := by
    intro l
    induction l with
    | nil => intro H; exact ⟨Grows.refl H, fun _ h => by cases h⟩
    | cons o l ih =>
        intro H
        obtain ⟨hg, hy⟩ := ih (graphEdgeFromTouched index o H)
        have he := edge_grows index o H
        refine ⟨he.trans hg, fun y hy' hne hi hyb => ?_⟩
        rcases List.mem_cons.1 hy' with rfl | hy'
        · obtain ⟨_, ha, hb⟩ := edge_adjacency index y H hi hyb hne
          exact ⟨hg.2 _ _ ha, hg.2 _ _ hb⟩
        · exact hy y hy' hne (he.1 ▸ hi) (he.1 ▸ hyb)
  obtain ⟨hg, hy⟩ := gen live.toList (graphTouch index G)
  exact ⟨(touch_grows index G).trans hg,
    fun y hy' hne hi hyb => hy y (Std.TreeSet.mem_toList.2 hy') hne hi hyb⟩

/-- `x` and `y` interfere in both adjacency directions. -/
def AdjBoth (G : Interference) (x y : Nat) : Prop := Adj G x y ∧ Adj G y x

theorem Grows.both {G G' : Interference} (h : Grows G G') {x y : Nat} (hxy : AdjBoth G x y) :
    AdjBoth G' x y := ⟨h.2 _ _ hxy.1, h.2 _ _ hxy.2⟩

/-- Every pair `(x, live)` asks for `x` to interfere with each in-bounds member of `live`. -/
def Covers (G : Interference) (pairs : List (Nat × IndexSet)) : Prop :=
  ∀ p ∈ pairs, ∀ y ∈ p.2, p.1 ≠ y → p.1 < G.adjacency.size → y < G.adjacency.size → AdjBoth G p.1 y

theorem Covers.grow {G G' : Interference} (h : Grows G G') {pairs : List (Nat × IndexSet)}
    (hc : Covers G pairs) : Covers G' pairs :=
  fun p hp y hy hne h1 h2 => h.both (hc p hp y hy hne (h.1 ▸ h1) (h.1 ▸ h2))

theorem Covers.append {G : Interference} {a b : List (Nat × IndexSet)} (ha : Covers G a)
    (hb : Covers G b) : Covers G (a ++ b) := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact ha p hp
  · exact hb p hp

theorem foldLive_sound {α : Type} (idx : α → Nat) (S : α → IndexSet) :
    ∀ (l : List α) (G : Interference),
      Grows G (l.foldl (fun g a => graphLive (idx a) (S a) g) G) ∧
      Covers (l.foldl (fun g a => graphLive (idx a) (S a) g) G) (l.map fun a => (idx a, S a))
  | [], G => ⟨Grows.refl G, fun _ h => by cases h⟩
  | a :: l, G => by
      obtain ⟨hg1, hc1⟩ := live_sound (idx a) (S a) G
      obtain ⟨hg2, hc2⟩ := foldLive_sound idx S l (graphLive (idx a) (S a) G)
      refine ⟨hg1.trans hg2, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · intro y hy hne h1 h2
        exact hg2.both (hc1 y hy hne (hg2.1.trans hg1.1 ▸ h1) (hg2.1.trans hg1.1 ▸ h2))
      · exact hc2 p hp

theorem destroyed_sound (regs : List mreg) (live : IndexSet) (G : Interference) :
    Grows G (graphDestroyed regs live G) ∧
    Covers (graphDestroyed regs live G) (regs.map fun m => (machineIndex m, live)) :=
  foldLive_sound (fun m => machineIndex m) (fun _ => live) regs G

theorem pairwise_sound (indices : List Nat) (G : Interference) :
    Grows G (graphPairwise indices G) ∧
    Covers (graphPairwise indices G) (indices.map fun i => (i, setOfList indices)) :=
  foldLive_sound id (fun _ => setOfList indices) indices G

/-- The edges the allocator records for one instruction whose live-out set is
`A`: each defined variable against what lives across it, and each register
the validator kills there (`destroyed_by_*`, `destroyed_at_call`) against
what lives across. -/
def requiredEdges (cfg : Config.CompilerConfig) : XInstruction → IndexSet → List (Nat × IndexSet)
  | .move s d, A | .reload s d, A | .spill s d, A => [(d, A.erase s)]
  | .parmove _ ds it ft, A => (it :: ft :: ds).map fun d => (d, setRemove ds A)
  | .op o _ r, A => (r, A) :: (destroyed_by_op o).map fun m => (machineIndex m, A.erase r)
  | .load c a _ r, A => (r, A) :: (destroyed_by_load c a).map fun m => (machineIndex m, A.erase r)
  | .store c a _ _, A => (destroyed_by_store c a).map fun m => (machineIndex m, A)
  | .call _ _ _ res, A =>
      (X86.Conventions1.destroyed_at_call cfg).map fun m => (machineIndex m, setRemove res A)
  | .tailcall _ tgt _, _ =>
      (.AX :: integerRemaining).map fun m => (machineIndex m, setOfList (targetUses tgt))
  | .builtin e _ res, A =>
      (params_of_builtin_res res).map (fun r => (r, setRemove (params_of_builtin_res res) A)) ++
      (destroyed_by_builtin e).map fun m => (machineIndex m, setRemove (params_of_builtin_res res) A)
  | .cond c _ _ _, A => (destroyed_by_cond c).map fun m => (machineIndex m, A)
  | .jumptable _ _, A => destroyed_by_jumptable.map fun m => (machineIndex m, A)
  | _, _ => []

theorem live_cov (i : Nat) (S : IndexSet) (H : Interference) :
    Grows H (graphLive i S H) ∧ Covers (graphLive i S H) [(i, S)] :=
  foldLive_sound (fun _ => i) (fun _ => S) [()] H

/-- Chain a step that adds edges after one that established some. -/
theorem chain {G H X : Interference} {r1 r2 : List (Nat × IndexSet)}
    (h1 : Grows G H ∧ Covers H r1) (h2 : Grows H X ∧ Covers X r2) :
    Grows G X ∧ Covers X (r1 ++ r2) :=
  ⟨h1.1.trans h2.1, (h1.2.grow h2.1).append h2.2⟩

theorem chain0 {G H X : Interference} {r : List (Nat × IndexSet)}
    (h1 : Grows G H ∧ Covers H r) (h2 : Grows H X) : Grows G X ∧ Covers X r :=
  ⟨h1.1.trans h2, h1.2.grow h2⟩

theorem start {G H : Interference} (h : Grows G H) : Grows G H ∧ Covers H [] :=
  ⟨h, fun _ h => by cases h⟩

theorem forIn_id_yield {α β : Type} (l : List α) (init : β) (g : α → β → β) :
    (forIn (m := Id) l init fun x s => ForInStep.yield (g x s)) = l.foldl (fun s x => g x s) init :=
  List.forIn_pure_yield_eq_foldl _ _

theorem foldl_grows {α : Type} (l : List α) (g : α → Interference → Interference)
    (hg : ∀ a H, Grows H (g a H)) : ∀ G, Grows G (l.foldl (fun s x => g x s) G) := by
  induction l with
  | nil => exact Grows.refl
  | cons a l ih => intro G; exact (hg a G).trans (ih _)

theorem instr_sound (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction) (A : IndexSet)
    (G : Interference) :
    Grows G (instructionInterference cfg f i A G) ∧
    Covers (instructionInterference cfg f i A G) (requiredEdges cfg i A) := by
  have hc := costs_grows f i G
  cases i with
  | move s d | reload s d | spill s d =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      have h := chain0 (start hc) (preference_grows s d _)
      have h2 := chain h (live_cov d (A.erase s) _)
      split
      · exact chain0 h2 (live_cov _ _ _).1
      · exact h2
  | parmove ss ds it ft =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure, forIn_id_yield]
      have h1 := chain0 (start hc) (foldl_grows (ss.zip ds) (fun x s => graphPreference x.1 x.2 s)
        (fun _ _ => preference_grows _ _ _) _)
      have h2 := chain h1 (foldLive_sound (fun d => d) (fun _ => setRemove ds A) (it :: ft :: ds) _)
      have h3 := chain0 h2 ((pairwise_sound ds _).1.trans ((live_cov it (setOfList (ss ++ ds)) _).1.trans
        (live_cov ft (setOfList (ss ++ ds)) _).1))
      split
      · exact chain0 h3 (live_cov _ _ _).1
      · exact h3
  | op o args r =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      have h1 := chain (start hc) (live_cov r A _)
      split
      · split
        · exact chain (chain0 h1 ((preference_grows _ _ _).trans (live_cov _ _ _).1))
            (destroyed_sound _ _ _)
        · exact chain h1 (destroyed_sound _ _ _)
      · exact chain h1 (destroyed_sound _ _ _)
  | load c a args r =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain (chain (start hc) (live_cov r A _)) (destroyed_sound _ _ _)
  | store c a args src =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain (start hc) (destroyed_sound _ _ _)
  | call sg tgt args res =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain0 (chain (start hc) (destroyed_sound _ _ _)) (destroyed_sound _ _ _).1
  | tailcall sg tgt args =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain (start hc) (destroyed_sound _ _ _)
  | builtin e args res =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure, forIn_id_yield]
      have h1 := chain (start hc) (foldLive_sound (fun d => d)
        (fun _ => setRemove (params_of_builtin_res res) A) (params_of_builtin_res res) _)
      have h2 := chain (chain0 h1 (pairwise_sound (params_of_builtin_res res) _).1)
        (destroyed_sound (destroyed_by_builtin e) (setRemove (params_of_builtin_res res) A) _)
      split
      · exact chain0 h2 (preference_grows _ _ _)
      · exact chain0 h2 (destroyed_sound _ _ _).1
      · exact h2
  | cond c args t e =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain (start hc) (destroyed_sound _ _ _)
  | jumptable a ts =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact chain (start hc) (destroyed_sound _ _ _)
  | branch s =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact start hc
  | ret args =>
      simp only [instructionInterference, Id.run, requiredEdges, bind, pure]
      exact start hc

theorem block_sound (cfg : Config.CompilerConfig) (f : XFunction) (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference),
      let res := is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)
      res.1 = is.foldr (liveBefore f) A0 ∧ Grows G0 res.2 ∧
      ∀ pre ins post, is = pre ++ ins :: post →
        Covers res.2 (requiredEdges cfg ins (post.foldr (liveBefore f) A0))
  | [], G0 => ⟨rfl, Grows.refl G0, fun pre _ _ h => by cases pre <;> cases h⟩
  | i :: rest, G0 => by
      obtain ⟨h1, h2, h3⟩ := block_sound cfg f A0 rest G0
      dsimp only at h1 h2 h3 ⊢
      rw [List.foldr_cons]
      dsimp only
      rw [h1]
      have hi := instr_sound cfg f i (rest.foldr (liveBefore f) A0)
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

/-- **Interference soundness.** In the graph built from liveness `L`, every
instruction's defined variables interfere with what lives across them, and
every register the validator kills there interferes with what lives across
(`requiredEdges`, which uses the validator's own `destroyed_by_*` and
`destroyed_at_call`). Entry-live values interfere with
`destroyed_at_function_entry`. -/
theorem interference_sound (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) :
    (∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ pre ins post, b.instructions = pre ++ ins :: post →
      Covers (buildInterference cfg f L)
        (requiredEdges cfg ins (post.foldr (liveBefore f) (L.after[i]?.getD {})))) ∧
    Covers (buildInterference cfg f L)
      (destroyed_at_function_entry.map fun m => (machineIndex m, L.before[f.entry]?.getD {})) := by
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
      Covers G (requiredEdges cfg ins (post.foldr (liveBefore f) (L.after[i]?.getD {})))
  have hstep : ∀ k G, I k G → Grows G (step k G) ∧ I (k + 1) (step k G) := by
    intro k G hI
    simp only [step]
    split
    · rename_i block hblock
      obtain ⟨_, hg, hc⟩ := block_sound cfg f (L.after[k]?.getD {}) block.instructions G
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
  obtain ⟨hg, hc⟩ := destroyed_sound destroyed_at_function_entry (L.before[f.entry]?.getD {})
    ((List.range' 0 f.blocks.size).foldl (fun G index => step index G) G0)
  refine ⟨fun i b hb pre ins post h => (hI i b ?_ hb pre ins post h).grow hg, hc⟩
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-! ## Well-formed graphs -/

/-- Every edge starts at a present node, and in-bounds edges are recorded in both directions. -/
def Good (G : Interference) : Prop :=
  (∀ x y, Adj G x y → x ∈ G.present) ∧ (∀ x y, Adj G x y → y < G.adjacency.size → Adj G y x)

theorem adj_lt {G : Interference} {x y : Nat} (h : Adj G x y) : x < G.adjacency.size := by
  unfold Adj at h
  rcases Nat.lt_or_ge x G.adjacency.size with hx | hx
  · exact hx
  · rw [Array.getElem?_eq_none hx] at h; simp at h

theorem good_of {G G' : Interference} (ha : G'.adjacency = G.adjacency)
    (hp : ∀ x ∈ G.present, x ∈ G'.present) (h : Good G) : Good G' := by
  refine ⟨fun x y hxy => hp _ (h.1 x y (by unfold Adj at hxy ⊢; rwa [ha] at hxy)), fun x y hxy hy => ?_⟩
  unfold Adj at hxy ⊢; rw [ha] at hxy ⊢; rw [ha] at hy; exact h.2 x y hxy hy

theorem edge_present (l r : Nat) (G : Interference) :
    (graphEdgeFromTouched l r G).present = G.present.insert r := by
  obtain ⟨adj, pref, costs, present⟩ := G
  simp only [graphEdgeFromTouched, graphTouch]
  split <;> rfl

theorem edge_cases {l r : Nat} {G : Interference} {x y : Nat}
    (h : Adj (graphEdgeFromTouched l r G) x y) :
    Adj G x y ∨ (x = l ∧ y = r) ∨ (x = r ∧ y = l) := by
  by_cases hne : l = r
  · subst hne; left; unfold Adj at h ⊢; simpa [graphEdgeFromTouched, graphTouch] using h
  by_cases hb : l < G.adjacency.size ∧ r < G.adjacency.size
  · have hres : (graphEdgeFromTouched l r G).adjacency =
        (G.adjacency.modify l (·.insert r)).modify r (·.insert l) := by
      obtain ⟨adj, pref, costs, present⟩ := G
      simp only at hb
      simp [graphEdgeFromTouched, graphTouch, hne, hb.1, hb.2]
    unfold Adj at h ⊢
    rw [hres, getD_modify, getD_modify, Array.size_modify] at h
    by_cases hxr : x = r
    · subst hxr
      rw [ite_eq_left ⟨rfl, hb.2⟩, mem_insert'] at h
      rcases h with h | h
      · exact .inr (.inr ⟨rfl, h⟩)
      · rw [ite_eq_right (fun e => hne e.1)] at h; exact .inl h
    · rw [ite_eq_right (fun e => hxr e.1.symm)] at h
      by_cases hxl : x = l
      · subst hxl
        rw [ite_eq_left ⟨rfl, hb.1⟩, mem_insert'] at h
        rcases h with h | h
        · exact .inr (.inl ⟨rfl, h⟩)
        · exact .inl h
      · rw [ite_eq_right (fun e => hxl e.1.symm)] at h; exact .inl h
  · have hres : (graphEdgeFromTouched l r G).adjacency =
        (G.adjacency.setIfInBounds l ((G.adjacency[l]?.getD {}).insert r)).setIfInBounds r
          ((G.adjacency[r]?.getD {}).insert l) := by
      obtain ⟨adj, pref, costs, present⟩ := G
      simp only at hb
      have : ¬ (l < adj.size ∧ r < adj.size) := hb
      simp only [graphEdgeFromTouched, graphTouch]
      simp [hne]
      intro h1 h2; exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ this
    unfold Adj at h ⊢
    rw [hres, getD_setIfInBounds', getD_setIfInBounds', Array.size_setIfInBounds] at h
    by_cases hxr : x = r
    · subst hxr
      by_cases hs : x < G.adjacency.size
      · rw [ite_eq_left ⟨rfl, hs⟩, mem_insert'] at h
        rcases h with h | h
        · exact .inr (.inr ⟨rfl, h⟩)
        · exact .inl h
      · simp [hs] at h
    · rw [ite_eq_right (fun e => hxr e.1.symm)] at h
      by_cases hxl : x = l
      · subst hxl
        by_cases hs : x < G.adjacency.size
        · rw [ite_eq_left ⟨rfl, hs⟩, mem_insert'] at h
          rcases h with h | h
          · exact .inr (.inl ⟨rfl, h⟩)
          · exact .inl h
        · rw [ite_eq_right (fun e => hs e.2)] at h; exact .inl h
      · rw [ite_eq_right (fun e => hxl e.1.symm)] at h; exact .inl h

theorem edge_good (l r : Nat) (G : Interference) (h : Good G) (hl : l ∈ G.present) :
    Good (graphEdgeFromTouched l r G) := by
  have hg := edge_grows l r G
  have hp : ∀ x ∈ G.present, x ∈ (graphEdgeFromTouched l r G).present := fun x hx => by
    rw [edge_present, mem_insert']; exact .inr hx
  refine ⟨fun x y hxy => ?_, fun x y hxy hy => ?_⟩
  · rcases edge_cases hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp _ (h.1 x y h')
    · exact hp _ hl
    · rw [edge_present, mem_insert']; exact .inl rfl
  · rcases edge_cases hxy with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hg.2 _ _ (h.2 x y h' (hg.1 ▸ hy))
    · have hx := adj_lt hxy
      rw [hg.1] at hx hy
      by_cases hne : x = y
      · subst hne; exact hxy
      · exact (edge_adjacency x y G hx hy hne).2.2
    · have hx := adj_lt hxy
      rw [hg.1] at hx hy
      by_cases hne : y = x
      · subst hne; exact hxy
      · exact (edge_adjacency y x G hy hx hne).2.1

theorem touch_good (i : Nat) (G : Interference) (h : Good G) : Good (graphTouch i G) :=
  good_of (G := G) rfl (fun _ hx => mem_insert'.2 (.inr hx)) h

theorem live_good (index : Nat) (live : IndexSet) (G : Interference) (h : Good G) :
    Good (graphLive index live G) := by
  unfold graphLive
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have gen : ∀ (l : List Nat) (H : Interference), Good H → index ∈ H.present →
      Good (l.foldl (fun graph other => graphEdgeFromTouched index other graph) H) := by
    intro l
    induction l with
    | nil => intro H h _; exact h
    | cons o l ih =>
        intro H h hi
        exact ih _ (edge_good index o H h hi) (by rw [edge_present, mem_insert']; exact .inr hi)
  exact gen _ _ (touch_good index G h) (mem_insert'.2 (.inl rfl))

theorem foldl_good {α : Type} (l : List α) (g : α → Interference → Interference)
    (hg : ∀ a H, Good H → Good (g a H)) : ∀ G, Good G → Good (l.foldl (fun s x => g x s) G) := by
  induction l with
  | nil => intro G h; exact h
  | cons a l ih => intro G h; exact ih _ (hg a G h)

theorem destroyed_good (regs : List mreg) (live : IndexSet) (G : Interference) (h : Good G) :
    Good (graphDestroyed regs live G) :=
  foldl_good regs (fun m g => graphLive (machineIndex m) live g) (fun _ _ => live_good _ _ _) G h

theorem pairwise_good (indices : List Nat) (G : Interference) (h : Good G) :
    Good (graphPairwise indices G) :=
  foldl_good indices (fun i g => graphLive i (setOfList indices) g) (fun _ _ => live_good _ _ _) G h

theorem preference_good (l r : Nat) (G : Interference) (h : Good G) :
    Good (graphPreference l r G) := by
  obtain ⟨adj, pref, costs, present⟩ := G
  refine good_of (G := ⟨adj, pref, costs, present⟩) ?_ ?_ h <;>
    simp only [graphPreference, graphTouch] <;> split
  all_goals first | rfl | (intro x hx; simp [hx])

theorem charge_good (l : List Nat) (a b : Nat) (u st : Bool) (G : Interference) (h : Good G) :
    Good (charge l a b u st G) := by
  unfold charge
  induction l generalizing G with
  | nil => exact h
  | cons x l ih => exact ih _ (good_of (G := G) rfl (fun y hy => mem_insert'.2 (.inr hy)) h)

theorem costs_good (f : XFunction) (i : XInstruction) (G : Interference) (h : Good G) :
    Good (instructionCosts f i G) := by
  unfold instructionCosts
  repeat (first | with_reducible exact h | with_reducible exact charge_good _ _ _ _ _ _ h |
    with_reducible exact charge_good _ _ _ _ _ _ (charge_good _ _ _ _ _ _ h) | split)

theorem instr_good (cfg : Config.CompilerConfig) (f : XFunction) (i : XInstruction) (A : IndexSet)
    (G : Interference) (h : Good G) : Good (instructionInterference cfg f i A G) := by
  have hc := costs_good f i G h
  cases i <;>
    simp only [instructionInterference, Id.run, bind, pure, forIn_id_yield] <;>
    repeat (first | with_reducible exact hc | with_reducible apply live_good |
      with_reducible apply preference_good | with_reducible apply destroyed_good |
      with_reducible apply pairwise_good |
      with_reducible apply foldl_good _ _ (fun _ _ => live_good _ _ _) |
      with_reducible apply foldl_good _ _ (fun _ _ => preference_good _ _ _) | split)

theorem block_good (cfg : Config.CompilerConfig) (f : XFunction) (A0 : IndexSet) :
    ∀ (is : List XInstruction) (G0 : Interference), Good G0 →
      Good (is.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph)) (A0, G0)).2
  | [], _, h => h
  | i :: rest, G0, h => by
      rw [List.foldr_cons]
      exact instr_good cfg f i _ _ (block_good cfg f A0 rest G0 h)

/-- The built graph is `Good` and has one adjacency entry per variable. -/
theorem buildInterference_good (cfg : Config.CompilerConfig) (f : XFunction) (L : Liveness) :
    Good (buildInterference cfg f L) ∧ (buildInterference cfg f L).adjacency.size = f.variables.size := by
  let step : Nat → Interference → Interference := fun index graph =>
    match f.blocks[index]? with
    | some block => (block.instructions.foldr (fun instruction (live, graph) =>
        (liveBefore f instruction live, instructionInterference cfg f instruction live graph))
        (L.after[index]?.getD {}, graph)).2
    | none => graph
  let G0 : Interference := ⟨Array.replicate f.variables.size (∅ : IndexSet),
    Array.replicate f.variables.size (∅ : IndexSet), Array.replicate f.variables.size ({} : SpillCost), ∅⟩
  let P : Interference → Prop := fun G => Good G ∧ G.adjacency.size = f.variables.size
  have hstep : ∀ k G, P G → P (step k G) := by
    intro k G hP
    simp only [step]
    split
    · rename_i block _
      exact ⟨block_good cfg f _ block.instructions G hP.1,
        ((block_sound cfg f (L.after[k]?.getD {}) block.instructions G).2.1.1).trans hP.2⟩
    · exact hP
  have hfold : ∀ (l : List Nat) G, P G → P (l.foldl (fun G index => step index G) G) := by
    intro l
    induction l with
    | nil => intro G h; exact h
    | cons a l ih => intro G h; exact ih _ (hstep a G h)
  have h0 : P G0 := by
    refine ⟨⟨fun x y h => ?_, fun x y h => ?_⟩, by simp [G0]⟩ <;>
    · unfold Adj at h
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
  have hP := hfold (List.range' 0 f.blocks.size) G0 h0
  exact ⟨destroyed_good _ _ _ hP.1, (destroyed_sound _ _ _).1.1.trans hP.2⟩

end CompCert4Lean.Allocator.Complete.InterferenceSound
