import CompCert4Lean.Allocator.KeyTraceProof
import CompCert4Lean.Allocator.AnnotationEdges

set_option autoImplicit false

/-!
# Block-end holds of the annotation, as seen through `holdsOf`

Monotonicity of the annotation's block step: if every key `holdsOf` reports for one `Holds`
is reported for another, the same is true after `holdsStep` and `holdsClose`. With
`AnnotationEdges.holdsAtBlocks_close` this bounds the recorded block-end holds by
`blockHolds` from the recorded block-start holds.
-/

namespace CompCert4Lean.Allocator.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Allocator BudgetAnnotation

/-- Every key `holdsOf` reports for `h` it reports for `h'`. -/
def HSub (origin : Array (List Nat)) (h h' : Holds) : Prop :=
  ∀ z k, k ∈ holdsOf origin h z → k ∈ holdsOf origin h' z

theorem hsub_refl (origin : Array (List Nat)) (h : Holds) : HSub origin h h := fun _ _ hk => hk

theorem getD_map_nil {f : Nat → List Nat → List Nat} (hf : ∀ z, f z [] = []) (h : Holds) (z : Nat) :
    (h.map f).getD z [] = f z (h.getD z []) := by
  rw [Std.TreeMap.getD_map]
  cases hz : h[z]? with
  | none => simp [Std.TreeMap.getD_eq_getD_getElem?, hz, hf]
  | some v => simp [Std.TreeMap.getD_eq_getD_getElem?, hz]

/-- `holdsOf` in terms of the root test. -/
theorem holdsOf_eq (origin : Array (List Nat)) (h : Holds) (z : Nat) :
    holdsOf origin h z = if (origin[z]?.getD []) = [] then h.getD z [] else origin[z]?.getD [] := by
  unfold holdsOf
  cases hz : origin[z]? with
  | none => simp
  | some l => cases l <;> simp

theorem setHolds_root {origin : Array (List Nat)} {x : Nat} (keys : List Nat) (h : Holds)
    (hx : origin[x]?.getD [] ≠ []) :
    setHolds origin x keys h = h.map fun _ held => held.filter (!(origin[x]?.getD []).contains ·) := by
  unfold setHolds
  cases h1 : origin[x]? with
  | none => simp [h1] at hx
  | some l => cases l with
    | nil => simp [h1] at hx
    | cons a l => simp

theorem setHolds_nonroot {origin : Array (List Nat)} {x : Nat} (keys : List Nat) (h : Holds)
    (hx : origin[x]?.getD [] = []) : setHolds origin x keys h = h.insert x keys := by
  unfold setHolds
  cases h1 : origin[x]? with
  | none => simp
  | some l => cases l with
    | nil => simp
    | cons a l => simp [h1] at hx

theorem hsub_empty (origin : Array (List Nat)) (h : Holds) : HSub origin {} h := by
  intro z k hk
  rw [holdsOf_eq] at hk ⊢
  split at hk
  · simp at hk
  · simp_all

theorem getD_insert_ne {x z : Nat} {keys : List Nat} {h : Holds} (hzx : z ≠ x) :
    (h.insert x keys).getD z [] = h.getD z [] := by
  rw [Std.TreeMap.getD_insert]
  have : compare x z ≠ .eq := fun e => hzx (Nat.compare_eq_eq.mp e).symm
  simp [this]

theorem mem_setHolds {origin : Array (List Nat)} {x : Nat} {keys : List Nat} {h : Holds} {z k : Nat}
    (hk : k ∈ holdsOf origin (setHolds origin x keys h) z) :
    (origin[z]?.getD [] ≠ [] ∧ k ∈ origin[z]?.getD []) ∨
      (origin[z]?.getD [] = [] ∧
        ((origin[x]?.getD [] ≠ [] ∧ k ∈ h.getD z [] ∧ k ∉ origin[x]?.getD []) ∨
         (origin[x]?.getD [] = [] ∧ z = x ∧ k ∈ keys) ∨
         (origin[x]?.getD [] = [] ∧ z ≠ x ∧ k ∈ h.getD z []))) := by
  rw [holdsOf_eq] at hk
  split at hk
  · rename_i hz
    right; refine ⟨hz, ?_⟩
    by_cases hx : origin[x]?.getD [] = []
    · rw [setHolds_nonroot _ _ hx] at hk
      by_cases hzx : z = x
      · subst hzx; simp at hk; exact Or.inr (Or.inl ⟨hx, rfl, hk⟩)
      · rw [getD_insert_ne hzx] at hk; exact Or.inr (Or.inr ⟨hx, hzx, hk⟩)
    · rw [setHolds_root _ _ hx, getD_map_nil (by simp)] at hk
      simp only [List.mem_filter] at hk
      exact Or.inl ⟨hx, hk.1, by simpa using hk.2⟩
  · rename_i hz
    exact Or.inl ⟨hz, hk⟩

theorem getD_of_hsub {origin : Array (List Nat)} {h h' : Holds} (hh : HSub origin h h') {z k : Nat}
    (hz : origin[z]?.getD [] = []) (hk : k ∈ h.getD z []) : k ∈ h'.getD z [] := by
  have := hh z k (by rw [holdsOf_eq, if_pos hz]; exact hk)
  rwa [holdsOf_eq, if_pos hz] at this

/-- `setHolds` is monotone in the holds and in the keys. -/
theorem hsub_setHolds {origin : Array (List Nat)} {x : Nat} {keys keys' : List Nat} {h h' : Holds}
    (hh : HSub origin h h') (hkeys : ∀ k ∈ keys, k ∈ keys') :
    HSub origin (setHolds origin x keys h) (setHolds origin x keys' h') := by
  intro z k hk
  have hz0 := mem_setHolds hk
  rw [holdsOf_eq]
  rcases hz0 with ⟨hz, hk⟩ | ⟨hz, ⟨hx, hk, hnot⟩ | ⟨hx, rfl, hk'⟩ | ⟨hx, hzx, hk⟩⟩
  · simp [hz, hk]
  · rw [if_pos hz, setHolds_root _ _ hx, getD_map_nil (by simp)]
    simp only [List.mem_filter]
    exact ⟨getD_of_hsub hh hz hk, by simpa using hnot⟩
  · rw [if_pos hz, setHolds_nonroot _ _ hx]; simp [hkeys k hk']
  · rw [if_pos hz, setHolds_nonroot _ _ hx, getD_insert_ne hzx]
    exact getD_of_hsub hh hz hk

theorem hsub_holdsOf {origin : Array (List Nat)} {h h' : Holds} (hh : HSub origin h h') (z : Nat) :
    ∀ k ∈ holdsOf origin h z, k ∈ holdsOf origin h' z := hh z

theorem hsub_foldl_nil {origin : Array (List Nat)} :
    ∀ (ds : List Nat) {h h' : Holds}, HSub origin h h' →
      HSub origin (ds.foldl (fun holds d => setHolds origin d [] holds) h)
        (ds.foldl (fun holds d => setHolds origin d [] holds) h')
  | [], _, _, hh => hh
  | _ :: ds, _, _, hh => hsub_foldl_nil ds (hsub_setHolds hh (fun _ hk => hk))

theorem hsub_foldl_zip {origin : Array (List Nat)} {h h' : Holds} (hh : HSub origin h h') :
    ∀ (ds ss : List Nat) {a a' : Holds}, HSub origin a a' →
      HSub origin ((ds.zip (ss.map (holdsOf origin h))).foldl
          (fun holds (d, keys) => setHolds origin d keys holds) a)
        ((ds.zip (ss.map (holdsOf origin h'))).foldl
          (fun holds (d, keys) => setHolds origin d keys holds) a')
  | [], _, _, _, ha => by simpa using ha
  | _ :: _, [], _, _, ha => by simpa using ha
  | d :: ds, s :: ss, _, _, ha => by
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      exact hsub_foldl_zip hh ds ss (hsub_setHolds ha (hh s))

/-- The annotation's instruction step is monotone. -/
theorem hsub_holdsStep {origin : Array (List Nat)} {h h' : Holds} (hh : HSub origin h h') :
    ∀ x : XInstruction, HSub origin (holdsStep origin h x) (holdsStep origin h' x)
  | .move s d | .reload s d => hsub_setHolds hh (hh s)
  | .spill t v => by
      simp only [holdsStep]
      have h1 : HSub origin (setHolds origin v [] h) (setHolds origin v [] h') :=
        hsub_setHolds hh (fun _ hk => hk)
      refine hsub_setHolds h1 fun k hk => ?_
      simp only [List.mem_append, List.mem_filter] at hk ⊢
      rcases hk with hk | ⟨hk, -⟩
      · exact Or.inl (h1 t k hk)
      · by_cases hc : k ∈ holdsOf origin (setHolds origin v [] h') t
        · exact Or.inl hc
        · exact Or.inr ⟨h1 v k hk, by simpa using hc⟩
  | .parmove ss ds _ _ => by
      simp only [holdsStep]
      exact hsub_foldl_zip hh ds ss hh
  | .op _ _ _ | .load _ _ _ _ => hsub_setHolds hh (fun _ hk => hk)
  | .call _ _ _ res => hsub_foldl_nil res hh
  | .builtin _ _ res => hsub_foldl_nil _ hh
  | .store .. | .cond .. | .jumptable .. | .branch _ | .ret _ | .tailcall .. => hh

theorem hsub_foldl_step {origin : Array (List Nat)} :
    ∀ (xs : List XInstruction) {h h' : Holds}, HSub origin h h' →
      HSub origin (xs.foldl (holdsStep origin) h) (xs.foldl (holdsStep origin) h')
  | [], _, _, hh => hh
  | x :: xs, _, _, hh => hsub_foldl_step xs (hsub_holdsStep hh x)

/-- The annotation's block-end filter is monotone. -/
theorem hsub_holdsClose (t : Trace) {origin : Array (List Nat)} (b : XBlock) {h h' : Holds}
    (hh : HSub origin h h') : HSub origin (holdsClose t origin b h) (holdsClose t origin b h') := by
  unfold holdsClose
  split
  · exact hh
  · intro z k hk
    rw [holdsOf_eq] at hk ⊢
    split at hk
    · rename_i hz
      rw [if_pos hz]
      rw [getD_map_nil (by intro z; split <;> simp)] at hk ⊢
      rw [if_pos (by simpa using hz)] at hk ⊢
      simp only [List.mem_filter] at hk ⊢
      exact ⟨getD_of_hsub hh hz hk.1, hk.2⟩
    · rename_i hz; rwa [if_neg hz]

theorem hsub_blockHolds (t : Trace) {origin : Array (List Nat)} (b : XBlock) {h h' : Holds}
    (hh : HSub origin h h') :
    HSub origin (blockHolds (holdsStep origin) (holdsClose t origin) b h)
      (blockHolds (holdsStep origin) (holdsClose t origin) b h') :=
  hsub_holdsClose t b (hsub_foldl_step _ hh)

/-- The recorded block-end holds are bounded by the block step from the recorded block-start
holds. -/
theorem finish_hsub (t : Trace) (origin : Array (List Nat)) (hpred : LivenessSound.PredWF t.function)
    (i : Nat) (b : XBlock) (hb : t.function.blocks[i]? = some b) :
    HSub origin ((holdsAtBlocks t origin).2[i]?.getD {})
      (blockHolds (holdsStep origin) (holdsClose t origin) b ((holdsAtBlocks t origin).1[i]?.getD {})) := by
  rcases AnnotationEdges.holdsAtBlocks_close t origin hpred i b hb with h | h | h <;> rw [h]
  · exact fun z k hk => by
      have : k ∈ holdsOf origin (blockHolds (holdsStep origin) (holdsClose t origin) b {}) z :=
        hsub_empty origin _ z k hk
      exact hsub_blockHolds t b (hsub_empty origin _) z k this
  · exact hsub_refl _ _
  · exact hsub_blockHolds t b (hsub_empty origin _)

end CompCert4Lean.Allocator.KeyFinish
