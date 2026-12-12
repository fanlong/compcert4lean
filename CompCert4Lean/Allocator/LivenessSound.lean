import CompCert4Lean.Allocator.Analyses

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

`livenessProblems` checks `PostFixpoint` executably; the allocator tests and
`--allocator-report` run it on the final round's liveness.
-/

namespace CompCert4Lean.Allocator.LivenessSound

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

end CompCert4Lean.Allocator.LivenessSound
