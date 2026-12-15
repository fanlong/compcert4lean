import CompCert4Lean.Allocator.Complete.Analyses

/-!
# Liveness and dead-code elimination soundness (completeness plan §5.3)

`liveBefore` is monotone (`liveBefore_mono`), and dead-code elimination never
enlarges liveness: the eliminated code of an instruction needs no more live
variables than the instruction (`eliminate_sub`), and likewise for a block
(`eliminateBlock_sub`). Hence a liveness post-fixpoint of a function is still
one after its blocks are eliminated against it (`PostFixpoint`,
`postFixpoint_eliminate`). Only moves, operations, loads and parallel-move
components with dead destinations are removed (`eliminate_removes`), which is
why only `BSopdead`/`BSloaddead` shapes arise on the validator side.

`analyzeLiveness_post`: the worklist returns a post-fixpoint whenever
successors are mirrored in predecessors (`PredWF`). `eliminateDeadCode_blocks`:
the elimination loop is `eliminatedBlock` on every block.

`livenessProblems` and `predWFProblems` check `PostFixpoint` and `PredWF`
executably; the allocator tests and `--allocator-report` run them.
-/

namespace CompCert4Lean.Allocator.Complete.LivenessSound

open Common.AST

def Sub (A B : IndexSet) : Prop := ∀ x, x ∈ A → x ∈ B

theorem Sub.refl (A : IndexSet) : Sub A A := fun _ h => h
theorem Sub.trans {A B C : IndexSet} (h1 : Sub A B) (h2 : Sub B C) : Sub A C :=
  fun x h => h2 x (h1 x h)

theorem mem_insert' {A : IndexSet} {k x : Nat} : x ∈ A.insert k ↔ x = k ∨ x ∈ A := by
  rw [Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq]
  exact or_congr_left eq_comm

theorem mem_erase' {A : IndexSet} {k x : Nat} : x ∈ A.erase k ↔ x ≠ k ∧ x ∈ A := by
  rw [Std.TreeSet.mem_erase, Ne, Std.LawfulEqOrd.compare_eq_iff_eq]
  exact and_congr_left fun _ => not_congr eq_comm

theorem contains_iff {A : IndexSet} {x : Nat} : A.contains x = true ↔ x ∈ A :=
  Std.TreeSet.contains_iff_mem

theorem mem_addUses (l : List Nat) (A : IndexSet) (x : Nat) :
    x ∈ addUses l A ↔ x ∈ A ∨ x ∈ l := by
  unfold addUses
  induction l generalizing A with
  | nil => simp
  | cons y l ih =>
      simp only [List.foldl_cons, ih, mem_insert', List.mem_cons]
      rw [or_assoc, or_left_comm]

theorem mem_setRemove (l : List Nat) (A : IndexSet) (x : Nat) :
    x ∈ setRemove l A ↔ x ∈ A ∧ x ∉ l := by
  unfold setRemove
  induction l generalizing A with
  | nil => simp
  | cons y l ih =>
      simp only [List.foldl_cons, ih, mem_erase', List.mem_cons, not_or]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem mem_setOfList (l : List Nat) (x : Nat) : x ∈ setOfList l ↔ x ∈ l := by
  have := mem_addUses l {} x
  simp only [addUses] at this
  simp [setOfList, this]

theorem addUses_mono (l : List Nat) {A B : IndexSet} (h : Sub A B) :
    Sub (addUses l A) (addUses l B) := by
  intro x hx
  rw [mem_addUses] at hx ⊢
  exact hx.imp_left (h x)

theorem setRemove_mono (l : List Nat) {A B : IndexSet} (h : Sub A B) :
    Sub (setRemove l A) (setRemove l B) := by
  intro x hx
  rw [mem_setRemove] at hx ⊢
  exact ⟨h x hx.1, hx.2⟩

/-- The shared shape of `liveBefore` for a move-like or defining instruction. -/
theorem guarded_mono {A B : IndexSet} (h : Sub A B) (d : Nat) (c : Bool) (g : IndexSet → IndexSet)
    (hg : ∀ {A B : IndexSet}, Sub A B → Sub (g (A.erase d)) (g (B.erase d)))
    (hgA : ∀ {A : IndexSet}, Sub (A.erase d) (g (A.erase d))) :
    Sub (if A.contains d || c then g (A.erase d) else A)
      (if B.contains d || c then g (B.erase d) else B) := by
  intro x hx
  by_cases hA : (A.contains d || c) = true
  · have hB : (B.contains d || c) = true := by
      simp only [Bool.or_eq_true, contains_iff] at hA ⊢
      exact hA.imp_left (h d)
    rw [if_pos hA] at hx; rw [if_pos hB]
    exact hg h x hx
  · rw [if_neg hA] at hx
    by_cases hB : (B.contains d || c) = true
    · rw [if_pos hB]
      apply hgA
      refine mem_erase'.2 ⟨?_, h x hx⟩
      rintro rfl
      exact hA (by simp [contains_iff.2 hx])
    · rw [if_neg hB]; exact h x hx

theorem liveBefore_mono (f : XFunction) (i : XInstruction) {A B : IndexSet} (h : Sub A B) :
    Sub (liveBefore f i A) (liveBefore f i B) := by
  cases i with
  | move s d | reload s d | spill s d =>
      exact guarded_mono h d _ (fun A => A.insert s)
        (fun h x hx => by
          rw [mem_insert'] at hx ⊢
          exact hx.imp_right fun hx => mem_erase'.2 ⟨(mem_erase'.1 hx).1, h x (mem_erase'.1 hx).2⟩)
        (fun x hx => mem_insert'.2 (Or.inr hx))
  | op _ args d | load _ _ args d =>
      have := guarded_mono h d false (addUses args)
        (fun h => addUses_mono args fun x hx =>
          mem_erase'.2 ⟨(mem_erase'.1 hx).1, h x (mem_erase'.1 hx).2⟩)
        (fun x hx => (mem_addUses _ _ x).2 (Or.inl hx))
      simpa [liveBefore] using this
  | parmove srcs dsts _ _ => exact addUses_mono srcs (setRemove_mono dsts h)
  | store _ _ args s =>
      refine addUses_mono args fun x hx => ?_
      rw [mem_insert'] at hx ⊢
      exact hx.imp_right (h x)
  | call _ tgt args res => exact addUses_mono _ (setRemove_mono res h)
  | tailcall => exact Sub.refl _
  | builtin ef args res =>
      cases ef <;> first
        | exact setRemove_mono _ h
        | exact addUses_mono _ (setRemove_mono _ h)
  | branch => exact h
  | cond _ args _ _ => exact addUses_mono args h
  | jumptable a _ =>
      intro x hx
      simp only [liveBefore] at hx ⊢
      rw [mem_insert'] at hx ⊢
      exact hx.imp_right (h x)
  | ret => exact Sub.refl _

theorem foldr_liveBefore_mono (f : XFunction) (is : List XInstruction) {A B : IndexSet}
    (h : Sub A B) : Sub (is.foldr (liveBefore f) A) (is.foldr (liveBefore f) B) := by
  induction is with
  | nil => exact h
  | cons i is ih => exact liveBefore_mono f i ih

/-! ## Dead-code elimination -/

/-- Parallel moves pair each source with a destination (true of `buildXTL`). -/
def ParmoveWF : XInstruction → Prop
  | .parmove sources destinations _ _ => sources.length = destinations.length
  | _ => True

/-- The instructions dead-code elimination may delete. -/
def Removable : XInstruction → Prop
  | .move .. | .op .. | .load .. | .parmove .. => True
  | _ => False

theorem eliminate_nil {f : XFunction} {i : XInstruction} {A : IndexSet}
    (h : eliminateInstruction f i A = []) : Removable i := by
  cases i <;> simp only [Removable]
  all_goals first
    | trivial
    | (simp only [eliminateInstruction] at h; done)
    | (rename_i ef _ _; cases ef <;> simp [eliminateInstruction] at h)

theorem exists_mem_zip_of_mem_right {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β} {b : β}, l₁.length = l₂.length → b ∈ l₂ →
      ∃ a, (a, b) ∈ l₁.zip l₂
  | [], [], _, _, h => by cases h
  | a :: l₁, b' :: l₂, b, hl, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, by simp⟩
      · obtain ⟨a', ha'⟩ := exists_mem_zip_of_mem_right (by simpa using hl) h
        exact ⟨a', by simp [ha']⟩

theorem eliminate_parmove_sub (f : XFunction) (srcs dsts : List Nat) (t1 t2 : Nat) (A : IndexSet)
    (hl : srcs.length = dsts.length) :
    Sub ((eliminateInstruction f (.parmove srcs dsts t1 t2) A).foldr (liveBefore f) A)
      (liveBefore f (.parmove srcs dsts t1 t2) A) := by
  let p := fun (pair : Nat × Nat) => A.contains pair.2 || fixedStack f pair.1
  let P := (srcs.zip dsts).filter p
  have hP : ∀ pair ∈ P, pair.1 ∈ srcs ∧ p pair = true := fun pair h => by
    have h' := List.mem_filter.1 h
    exact ⟨(List.of_mem_zip h'.1).1, h'.2⟩
  have hD : ∀ x, x ∈ A → x ∈ dsts → ∃ s, (s, x) ∈ P := fun x hx hd => by
    obtain ⟨s, hs⟩ := exists_mem_zip_of_mem_right hl hd
    exact ⟨s, List.mem_filter.2 ⟨hs, by simp [p, contains_iff.2 hx]⟩⟩
  have target : ∀ x, x ∈ liveBefore f (.parmove srcs dsts t1 t2) A ↔
      (x ∈ A ∧ x ∉ dsts) ∨ x ∈ srcs := fun x => by
    simp only [liveBefore, mem_addUses, mem_setRemove]
  have hsrc : ∀ x, x ∈ srcs → x ∈ liveBefore f (.parmove srcs dsts t1 t2) A :=
    fun x hx => (target x).2 (Or.inr hx)
  have hlive : ∀ x, x ∈ A → (∀ s, (s, x) ∉ P) →
      x ∈ liveBefore f (.parmove srcs dsts t1 t2) A := fun x hx hn =>
    (target x).2 (Or.inl ⟨hx, fun hd => by
      obtain ⟨s, hs⟩ := hD x hx hd
      exact hn s hs⟩)
  show Sub ((match P with
      | [] => []
      | [(source, destination)] => [XInstruction.move source destination]
      | _ => [XInstruction.parmove (P.map Prod.fst) (P.map Prod.snd) t1 t2]).foldr
        (liveBefore f) A) _
  generalize hPeq : P = Q at hP hlive
  match Q, hP, hlive with
  | [], _, hlive =>
      intro x hx
      exact hlive x hx (fun s h => by cases h)
  | [(s, d)], hP, hlive =>
      intro x hx
      have hc := (hP (s, d) (by simp)).2
      have hx' : x ∈ liveBefore f (XInstruction.move s d) A := hx
      have hm : liveBefore f (XInstruction.move s d) A = (A.erase d).insert s := by
        simp only [liveBefore]; exact if_pos hc
      rw [hm] at hx'
      rcases mem_insert'.1 hx' with rfl | hx
      · exact hsrc _ (hP (x, d) (by simp)).1
      · obtain ⟨hne, hx⟩ := mem_erase'.1 hx
        exact hlive x hx fun s' h => hne (by simp at h; exact h.2)
  | q1 :: q2 :: rest, hP, hlive =>
      intro x hx
      simp only [List.foldr_cons, List.foldr_nil, liveBefore, mem_addUses, mem_setRemove] at hx
      rcases hx with ⟨hx, hn⟩ | hx
      · exact hlive x hx fun s h => hn (List.mem_map.2 ⟨(s, x), h, rfl⟩)
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.1 hx
        exact hsrc _ (hP pair hpair).1

theorem eliminate_sub (f : XFunction) (i : XInstruction) (A : IndexSet) (hwf : ParmoveWF i) :
    Sub ((eliminateInstruction f i A).foldr (liveBefore f) A) (liveBefore f i A) := by
  cases i with
  | parmove srcs dsts t1 t2 => exact eliminate_parmove_sub f srcs dsts t1 t2 A hwf
  | move s d =>
      simp only [eliminateInstruction]
      by_cases hc : (A.contains d || fixedStack f s) = true
      · rw [if_pos hc]; exact Sub.refl _
      · rw [if_neg hc]
        simp only [List.foldr_nil, liveBefore]
        rw [if_neg hc]; exact Sub.refl _
  | op o args d =>
      simp only [eliminateInstruction]
      by_cases hc : A.contains d = true
      · rw [if_pos hc]; exact Sub.refl _
      · rw [if_neg hc]
        simp only [List.foldr_nil, liveBefore]
        rw [if_neg hc]; exact Sub.refl _
  | load c ad args d =>
      simp only [eliminateInstruction]
      by_cases hc : A.contains d = true
      · rw [if_pos hc]; exact Sub.refl _
      · rw [if_neg hc]
        simp only [List.foldr_nil, liveBefore]
        rw [if_neg hc]; exact Sub.refl _
  | builtin ef args res =>
      cases ef <;> exact Sub.refl _
  | _ => exact Sub.refl _

/-- One block of `eliminateDeadCode`. -/
def eliminateBlock (f : XFunction) (is : List XInstruction) (A : IndexSet) : List XInstruction :=
  (is.foldr (fun instruction (after, code) =>
    (liveBefore f instruction after, eliminateInstruction f instruction after ++ code)) (A, [])).2

theorem eliminateBlock_fst (f : XFunction) (is : List XInstruction) (A : IndexSet) :
    (is.foldr (fun instruction (after, code) =>
      (liveBefore f instruction after, eliminateInstruction f instruction after ++ code)) (A, [])).1 =
      is.foldr (liveBefore f) A := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.foldr_cons, ih]

theorem eliminateBlock_sub (f : XFunction) (is : List XInstruction) (A : IndexSet)
    (hwf : ∀ i ∈ is, ParmoveWF i) :
    Sub ((eliminateBlock f is A).foldr (liveBefore f) A) (is.foldr (liveBefore f) A) := by
  induction is with
  | nil => exact Sub.refl _
  | cons i is ih =>
      have hcode : eliminateBlock f (i :: is) A =
          eliminateInstruction f i (is.foldr (liveBefore f) A) ++ eliminateBlock f is A := by
        simp only [eliminateBlock, List.foldr_cons, eliminateBlock_fst]
      rw [hcode, List.foldr_append]
      exact (foldr_liveBefore_mono f _ (ih fun j hj => hwf j (by simp [hj]))).trans
        (eliminate_sub f i _ (hwf i (by simp)))

theorem liveBefore_variables {f f' : XFunction} (h : f.variables = f'.variables) :
    liveBefore f = liveBefore f' := by
  have hs : fixedStack f = fixedStack f' := by
    funext index; simp [fixedStack, variableInfo, h]
  funext i A
  cases i <;> simp only [liveBefore, hs]

/-! ## Post-fixpoints -/

/-- `L` over-approximates liveness of `f`: each block's live-out set covers
its successors' live-in sets, and its live-in set covers the backward
transfer of its live-out set. -/
def PostFixpoint (f : XFunction) (L : Liveness) : Prop :=
  ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b →
    (∀ (s : Nat), s ∈ b.successors → Sub (L.before[s]?.getD {}) (L.after[i]?.getD {})) ∧
    Sub (b.instructions.foldr (liveBefore f) (L.after[i]?.getD {})) (L.before[i]?.getD {})

/-- Eliminating each block against `L` keeps `L` a post-fixpoint. -/
theorem postFixpoint_eliminate {f f' : XFunction} {L : Liveness} (hL : PostFixpoint f L)
    (hvars : f'.variables = f.variables)
    (hwf : ∀ (i : Nat) (b : XBlock), f.blocks[i]? = some b → ∀ j ∈ b.instructions, ParmoveWF j)
    (hblocks : ∀ (i : Nat) (b' : XBlock), f'.blocks[i]? = some b' → ∃ b, f.blocks[i]? = some b ∧
      b'.successors = b.successors ∧
      b'.instructions = eliminateBlock f b.instructions (L.after[i]?.getD {})) :
    PostFixpoint f' L := by
  intro i b' hb'
  obtain ⟨b, hb, hsucc, hinstr⟩ := hblocks i b' hb'
  obtain ⟨hedge, hblock⟩ := hL i b hb
  refine ⟨hsucc ▸ hedge, ?_⟩
  rw [liveBefore_variables hvars, hinstr]
  exact (eliminateBlock_sub f _ _ (hwf i b hb)).trans hblock

/-- Executable check of `PostFixpoint`. -/
def livenessProblems (f : XFunction) (L : Liveness) : List String := Id.run do
  let mut problems := []
  for index in [:f.blocks.size] do
    let some block := f.blocks[index]? | continue
    let after := L.after[index]?.getD {}
    let before := L.before[index]?.getD {}
    for successor in block.successors do
      unless (L.before[successor]?.getD {}).toList.all after.contains do
        problems := s!"liveness: block {index} live-out misses successor {successor}" :: problems
    unless (block.instructions.foldr (liveBefore f) after).toList.all before.contains do
      problems := s!"liveness: block {index} live-in misses its transfer" :: problems
  return problems.reverse


/-! ## The liveness worklist returns a post-fixpoint -/

/-- Successor lists are mirrored by predecessor lists (true of `buildXTL`, and
kept by dead-code elimination and spilling). -/
def PredWF (f : XFunction) : Prop :=
  ∀ (j : Nat) (b : XBlock), f.blocks[j]? = some b → ∀ s ∈ b.successors,
    ∀ bs : XBlock, f.blocks[s]? = some bs → j ∈ bs.predecessors

/-- Block `j` satisfies the post-fixpoint inequalities in `L`. -/
def Good (f : XFunction) (L : Liveness) (j : Nat) (b : XBlock) : Prop :=
  (∀ (s : Nat), s ∈ b.successors → Sub (L.before[s]?.getD {}) (L.after[j]?.getD {})) ∧
  Sub (b.instructions.foldr (liveBefore f) (L.after[j]?.getD {})) (L.before[j]?.getD {})

/-- Worklist invariant: every queued block is pending, and every block not
queued satisfies its inequalities. -/
def WorkInv (f : XFunction) (pending : List Nat) (queued : IndexSet) (L : Liveness) : Prop :=
  L.after.size = f.blocks.size ∧ (∀ j, j ∈ queued → j ∈ pending) ∧
  ∀ (j : Nat) (b : XBlock), f.blocks[j]? = some b → j ∉ queued → Good f L j b

theorem mem_of_sameIndexSet {l r : IndexSet} (h : sameIndexSet l r = true) (x : Nat) :
    x ∈ l ↔ x ∈ r := by
  unfold sameIndexSet withPtrEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← Std.TreeSet.mem_toList, h.2, Std.TreeSet.mem_toList]

theorem mem_setUnion {l r : IndexSet} {x : Nat} : x ∈ setUnion l r ↔ x ∈ l ∨ x ∈ r := by
  rw [← contains_iff, contains_setUnion, Bool.or_eq_true, contains_iff, contains_iff]

theorem sub_successorsLive (b : XBlock) (before : Array IndexSet) (s : Nat)
    (hs : s ∈ b.successors) : Sub (before[s]?.getD {}) (successorsLive b before) := by
  unfold successorsLive
  have gen : ∀ (l : List Nat) (r : IndexSet),
      Sub r (l.foldl (fun result successor => setUnion result (before[successor]?.getD {})) r) ∧
      (s ∈ l → Sub (before[s]?.getD {})
        (l.foldl (fun result successor => setUnion result (before[successor]?.getD {})) r)) := by
    intro l
    induction l with
    | nil => intro r; exact ⟨Sub.refl r, fun h => by cases h⟩
    | cons t l ih =>
        intro r
        have h1 := (ih (setUnion r (before[t]?.getD {}))).1
        refine ⟨fun x hx => h1 x (mem_setUnion.2 (Or.inl hx)), fun hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact fun x hx => h1 x (mem_setUnion.2 (Or.inr hx))
        · exact (ih _).2 hm
  exact (gen _ _).2 hs

/-- The predecessor-queueing fold of `livenessWorklist`. -/
theorem queue_fold (F : List Nat × IndexSet → Nat → List Nat × IndexSet)
    (hF : ∀ p q x, F (p, q) x = if q.contains x = true then (p, q) else (x :: p, q.insert x)) :
    ∀ (preds p0 : List Nat) (q0 : IndexSet),
      (∀ j, j ∈ (preds.foldl F (p0, q0)).2 → j ∈ q0 ∨ j ∈ (preds.foldl F (p0, q0)).1) ∧
      (∀ j, j ∈ p0 → j ∈ (preds.foldl F (p0, q0)).1) ∧
      (∀ j, j ∈ q0 → j ∈ (preds.foldl F (p0, q0)).2) ∧
      (∀ x, x ∈ preds → x ∈ (preds.foldl F (p0, q0)).2)
  | [], p0, q0 => ⟨fun j h => Or.inl h, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩
  | x :: preds, p0, q0 => by
      simp only [List.foldl_cons, hF]
      by_cases hx : q0.contains x = true
      · rw [if_pos hx]
        obtain ⟨a, b, c, d⟩ := queue_fold F hF preds p0 q0
        refine ⟨a, b, c, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact c _ (contains_iff.1 hx)
        · exact d y hy
      · rw [if_neg hx]
        obtain ⟨a, b, c, d⟩ := queue_fold F hF preds (x :: p0) (q0.insert x)
        refine ⟨fun j hj => ?_, fun j hj => b j (List.mem_cons_of_mem _ hj),
          fun j hj => c j (mem_insert'.2 (Or.inr hj)), fun y hy => ?_⟩
        · rcases a j hj with hj | hj
          · rcases mem_insert'.1 hj with rfl | hj
            · exact Or.inr (b _ (by simp))
            · exact Or.inl hj
          · exact Or.inr hj
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact c _ (mem_insert'.2 (Or.inl rfl))
          · exact d y hy

theorem step_inv (f : XFunction) (hpred : PredWF f) (state : Liveness) (hinv : LiveInv f state)
    (index : Nat) (pend : List Nat) (queued : IndexSet) (block : XBlock)
    (hblock : f.blocks[index]? = some block)
    (hw : WorkInv f (index :: pend) queued state) (p' : List Nat) (q' : IndexSet)
    (H1 : ∀ j, j ∈ q' → j ∈ queued.erase index ∨ j ∈ p')
    (H2 : ∀ j, j ∈ pend → j ∈ p')
    (H3 : ∀ j, j ∈ queued.erase index → j ∈ q')
    (H4 : (∀ x, x ∈ setUnion (state.before[index]?.getD {})
            (block.instructions.foldr (liveBefore f) (successorsLive block state.before)) ↔
          x ∈ state.before[index]?.getD {}) ∨ (∀ x, x ∈ block.predecessors → x ∈ q')) :
    WorkInv f p' q' (liveUpdate state index (setUnion (state.before[index]?.getD {})
      (block.instructions.foldr (liveBefore f) (successorsLive block state.before)))
      (successorsLive block state.before)) := by
  have hlt : index < f.blocks.size := (Array.getElem?_eq_some_iff.mp hblock).1
  have hb := liveUpdate_getD f state hinv index block hblock
    (setUnion (state.before[index]?.getD {})
      (block.instructions.foldr (liveBefore f) (successorsLive block state.before)))
    (successorsLive block state.before)
  have ha : ∀ q, (liveUpdate state index (setUnion (state.before[index]?.getD {})
      (block.instructions.foldr (liveBefore f) (successorsLive block state.before)))
      (successorsLive block state.before)).after[q]?.getD {} =
        if index = q then successorsLive block state.before else state.after[q]?.getD {} :=
    fun q => Measures.getD_setIfInBounds _ _ _ _ _ (hw.1 ▸ hlt)
  refine ⟨by simp [liveUpdate, hw.1], fun j hj => ?_, fun j bj hbj hjq => ?_⟩
  · rcases H1 j hj with hj | hj
    · obtain ⟨hne, hj⟩ := mem_erase'.1 hj
      rcases List.mem_cons.1 (hw.2.1 j hj) with rfl | hj
      · exact absurd rfl hne
      · exact H2 j hj
    · exact hj
  have hjq1 : j ∉ queued.erase index := fun h => hjq (H3 j h)
  by_cases hji : j = index
  · subst hji
    have hbe : bj = block := Option.some.inj (hbj.symm.trans hblock)
    subst hbe
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hb, ha, if_pos rfl]
      by_cases hsi : j = s
      · subst hsi
        rw [if_pos rfl]
        rcases H4 with H4 | H4
        · exact fun x hx => sub_successorsLive _ _ _ hs x ((H4 x).1 hx)
        · exact absurd (H4 j (hpred j bj hbj j hs bj hbj)) hjq
      · rw [if_neg hsi]; exact sub_successorsLive _ _ _ hs
    · rw [hb, ha, if_pos rfl, if_pos rfl]
      exact fun x hx => mem_setUnion.2 (Or.inr hx)
  · have hjq0 : j ∉ queued := fun h => hjq1 (mem_erase'.2 ⟨hji, h⟩)
    obtain ⟨hsucc, htr⟩ := hw.2.2 j bj hbj hjq0
    have hij : index ≠ j := fun h => hji h.symm
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [hb, ha, if_neg hij]
      by_cases hsi : index = s
      · subst hsi
        rw [if_pos rfl]
        rcases H4 with H4 | H4
        · exact fun x hx => hsucc index hs x ((H4 x).1 hx)
        · exact absurd (H4 j (hpred j bj hbj index hs block hblock)) hjq
      · rw [if_neg hsi]; exact hsucc s hs
    · rw [hb, ha, if_neg hij, if_neg hij]; exact htr

theorem queue_fold' (F : List Nat × IndexSet → Nat → List Nat × IndexSet)
    (hF : ∀ p q x, F (p, q) x = if q.contains x = true then (p, q) else (x :: p, q.insert x))
    (preds p0 : List Nat) (q0 : IndexSet) (p1 : List Nat) (q1 : IndexSet)
    (h : preds.foldl F (p0, q0) = (p1, q1)) :
    (∀ j, j ∈ q1 → j ∈ q0 ∨ j ∈ p1) ∧ (∀ j, j ∈ p0 → j ∈ p1) ∧
      (∀ j, j ∈ q0 → j ∈ q1) ∧ (∀ x, x ∈ preds → x ∈ q1) := by
  have := queue_fold F hF preds p0 q0
  rw [h] at this
  exact this

theorem livenessWorklist_post (f : XFunction) (hpred : PredWF f) (pending : List Nat)
    (queued : IndexSet) (L : Liveness) (hinv : LiveInv f L) (L' : Liveness)
    (hw : WorkInv f pending queued L) (hr : livenessWorklist f pending queued L hinv = .ok L') :
    PostFixpoint f L' := by
  fun_induction livenessWorklist f pending queued L hinv generalizing L'
  case case1 =>
    cases hr
    intro j b hb
    exact hw.2.2 j b hb fun hq => by cases hw.2.1 j hq
  case case2 => cases hr
  case case3 queued state hinvS index pend block hblock after previous before next hnext q1 hsame ih =>
    exact ih L' (step_inv f hpred state hinvS index pend queued block hblock hw pend q1
      (fun j h => Or.inl h) (fun _ h => h) (fun _ h => h)
      (Or.inl (mem_of_sameIndexSet hsame))) hr
  case case4 queued state hinvS index pend block hblock after previous before next hnext q1 hsame
      p' q' hfold ih =>
    obtain ⟨a, b, c, d⟩ := queue_fold' _ (fun _ _ _ => by dsimp only; split <;> rfl) _ _ _ _ _ hfold
    exact ih L' (step_inv f hpred state hinvS index pend queued block hblock hw p' q'
      a b c (Or.inr d)) hr

theorem analyzeLiveness_post (f : XFunction) (hpred : PredWF f) (L : Liveness)
    (hr : analyzeLiveness f = .ok L) : PostFixpoint f L := by
  unfold analyzeLiveness at hr
  refine livenessWorklist_post f hpred _ _ _ _ L ⟨by simp, fun j hj => ?_, fun j b hb hj => ?_⟩ hr
  · exact (mem_setOfList _ j).1 hj
  · exfalso; apply hj
    rw [mem_setOfList]
    simp [(Array.getElem?_eq_some_iff.mp hb).1]



/-- Block `i` after dead-code elimination against `L`. -/
def eliminatedBlock (f : XFunction) (L : Liveness) (i : Nat) (b : XBlock) : XBlock :=
  { b with instructions := eliminateBlock f b.instructions (L.after[i]?.getD {}) }

theorem getElem?_setIfInBounds_eq {α : Type} (a : Array α) (k i : Nat) (v : α) :
    (a.setIfInBounds k v)[i]? = if k = i then (if k < a.size then some v else none) else a[i]? := by
  rw [Array.getElem?_setIfInBounds]

theorem forIn_eq_foldl_of {β : Type} (l : List Nat) (init : β) (body : Nat → β → Id (ForInStep β))
    (step : Nat → β → β) (h : ∀ i s, body i s = pure (.yield (step i s))) :
    forIn l init body = pure (l.foldl (fun s i => step i s) init) := by
  have : body = fun i s => pure (.yield (step i s)) := funext fun i => funext fun s => h i s
  subst this
  exact List.forIn_pure_yield_eq_foldl _ _

/-- `eliminateDeadCode` is `eliminatedBlock` on every block. -/
theorem eliminateDeadCode_blocks (f : XFunction) (L : Liveness) (i : Nat) :
    (eliminateDeadCode f L).1.blocks[i]? = (f.blocks[i]?).map (eliminatedBlock f L i) := by
  let I : Nat → Array XBlock → Prop := fun k arr => arr.size = f.blocks.size ∧
    ∀ i, arr[i]? = if i < k then (f.blocks[i]?).map (eliminatedBlock f L i) else f.blocks[i]?
  let step : Nat → Array XBlock × Nat → Array XBlock × Nat := fun index s =>
    match s.1[index]? with
    | some block =>
        (s.1.set! index (eliminatedBlock f L index block),
          s.2 + block.instructions.length - (eliminatedBlock f L index block).instructions.length)
    | none => (s.1, s.2)
  have hstep : ∀ k s, I k s.1 → I (k + 1) (step k s).1 := by
    intro k s ⟨hsize, hget⟩
    have hk := hget k
    rw [if_neg (Nat.lt_irrefl k)] at hk
    simp only [step]
    split
    · rename_i block hb
      rw [hb] at hk
      refine ⟨by simp [hsize], fun i => ?_⟩
      show (s.1.setIfInBounds k _)[i]? = _
      rw [getElem?_setIfInBounds_eq, hget i]
      by_cases hki : k = i
      · subst hki
        have hlt : k < s.1.size := by
          rw [hsize]; exact (Array.getElem?_eq_some_iff.mp hk.symm).1
        simp [hlt, ← hk]
      · rw [if_neg hki]
        by_cases hik : i < k
        · rw [if_pos hik, if_pos (by omega)]
        · rw [if_neg hik, if_neg (by omega)]
    · rename_i hb
      refine ⟨hsize, fun i => ?_⟩
      rw [hget i]
      by_cases hik : i < k
      · rw [if_pos hik, if_pos (by omega)]
      · by_cases hki : k = i
        · subst hki
          rw [if_neg hik, if_pos (Nat.lt_succ_self k), ← hk, hb]; rfl
        · rw [if_neg hik, if_neg (by omega)]
  have hfold : ∀ n k s, I k s.1 → I (k + n) ((List.range' k n).foldl (fun s index => step index s) s).1 := by
    intro n
    induction n with
    | zero => intro k s h; simpa using h
    | succ n ih =>
        intro k s h
        rw [List.range'_succ, List.foldl_cons]
        have := ih (k + 1) _ (hstep k s h)
        rwa [Nat.add_assoc, Nat.add_comm 1 n] at this
  have hinit : I 0 f.blocks := ⟨rfl, fun i => by simp⟩
  have := hfold f.blocks.size 0 (f.blocks, 0) hinit
  unfold eliminateDeadCode
  simp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_eq_foldl_of _ _ _ step (fun index s => by
    rcases s with ⟨arr, n⟩
    simp only [step]
    cases h : arr[index]? <;> simp only [h] <;> rfl)]
  have hr : [:f.blocks.size].start = 0 ∧ [:f.blocks.size].size = f.blocks.size ∧
      [:f.blocks.size].step = 1 := by simp [Std.Legacy.Range.size]
  rw [hr.1, hr.2.1, hr.2.2]
  have h := (this.2 i)
  simp only [Nat.zero_add] at h
  show ((List.range' 0 f.blocks.size).foldl (fun s index => step index s) (f.blocks, 0)).1[i]? = _
  rw [h]
  split
  · rfl
  · rename_i hi
    have : f.blocks[i]? = none := Array.getElem?_eq_none (by omega)
    rw [this]; rfl


/-- Executable check of `PredWF`. -/
def predWFProblems (f : XFunction) : List String := Id.run do
  let mut problems := []
  for index in [:f.blocks.size] do
    let some block := f.blocks[index]? | continue
    for successor in block.successors do
      if let some next := f.blocks[successor]? then
        unless next.predecessors.contains index do
          problems := s!"cfg: block {index} is not a predecessor of its successor {successor}" :: problems
  return problems.reverse

end CompCert4Lean.Allocator.Complete.LivenessSound
