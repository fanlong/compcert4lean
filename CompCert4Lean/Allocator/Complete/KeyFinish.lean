import CompCert4Lean.Allocator.Complete.KeyFinishPremises
import CompCert4Lean.Allocator.Complete.RangeTypes
import CompCert4Lean.Allocator.Complete.AnnotationEdges

set_option autoImplicit false

/-!
# Block-end holds of the annotation, as seen through `holdsOf`

Monotonicity of the annotation's block step: if every key `holdsOf` reports for one `Holds`
is reported for another, the same is true after `holdsStep` and `holdsClose`. With
`AnnotationEdges.holdsAtBlocks_close` this bounds the recorded block-end holds by
`blockHolds` from the recorded block-start holds.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Allocator.Complete BudgetAnnotation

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



/-! ## Liveness through one instruction -/

section Live
open LivenessSound

theorem live_keep (f : XFunction) (x : XInstruction) (A : IndexSet) (z : Nat) (hz : z ∈ A)
    (hd : z ∉ xtlDefs x) (hr : ∀ a, x ≠ .ret a) (ht : ∀ sg tg a, x ≠ .tailcall sg tg a) :
    z ∈ liveBefore f x A := by
  cases x with
  | move s d | reload s d | spill s d =>
      simp only [xtlDefs, List.mem_singleton] at hd
      simp only [liveBefore]
      split
      · exact mem_insert'.2 (.inr (mem_erase'.2 ⟨hd, hz⟩))
      · exact hz
  | parmove ss ds _ _ =>
      simp only [xtlDefs] at hd
      exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hz, hd⟩))
  | op _ args d | load _ _ args d =>
      simp only [xtlDefs, List.mem_singleton] at hd
      simp only [liveBefore]
      split
      · exact (mem_addUses _ _ _).2 (.inl (mem_erase'.2 ⟨hd, hz⟩))
      · exact hz
  | store _ _ args s => exact (mem_addUses _ _ _).2 (.inl (mem_insert'.2 (.inr hz)))
  | call _ tg args rs =>
      simp only [xtlDefs] at hd
      exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hz, hd⟩))
  | tailcall sg tg a => exact absurd rfl (ht sg tg a)
  | builtin ef args res =>
      simp only [xtlDefs] at hd
      cases ef <;> simp only [liveBefore] <;>
        first
        | exact (mem_setRemove _ _ _).2 ⟨hz, hd⟩
        | exact (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hz, hd⟩))
  | branch _ => exact hz
  | cond _ args _ _ => exact (mem_addUses _ _ _).2 (.inl hz)
  | jumptable a _ => exact mem_insert'.2 (.inr hz)
  | ret a => exact absurd rfl (hr a)

theorem live_src (f : XFunction) (s d : Nat) (A : IndexSet) (hd : d ∈ A)
    (x : XInstruction) (hx : x = .move s d ∨ x = .reload s d ∨ x = .spill s d) :
    s ∈ liveBefore f x A := by
  have hc : A.contains d = true := Std.TreeSet.contains_iff_mem.2 hd
  rcases hx with rfl | rfl | rfl <;> simp only [liveBefore, hc, Bool.true_or, ite_true] <;>
    exact mem_insert'.2 (.inl rfl)

theorem live_parmove_src (f : XFunction) (ss ds : List Nat) (a b : Nat) (A : IndexSet) (s : Nat)
    (hs : s ∈ ss) : s ∈ liveBefore f (.parmove ss ds a b) A :=
  (mem_addUses _ _ _).2 (.inr hs)

theorem live_parmove_keep (f : XFunction) (ss ds : List Nat) (a b : Nat) (A : IndexSet) (z : Nat)
    (hz : z ∈ A) (hd : z ∉ ds) : z ∈ liveBefore f (.parmove ss ds a b) A :=
  (mem_addUses _ _ _).2 (.inl ((mem_setRemove _ _ _).2 ⟨hz, hd⟩))

end Live
/-! ## Parallel moves -/

/-- The source a parallel move copies into `z`, if any. -/
def parSrc (ss ds : List Nat) (z : Nat) : Option Nat :=
  match ds.findIdx? (· == z) with
  | some j => ss[j]?
  | none => none

theorem flowSrc_parmove (ss ds : List Nat) (a b z : Nat) :
    ShapeKeys.flowSrc (.parmove ss ds a b) z = (parSrc ss ds z).getD z := by
  simp only [ShapeKeys.flowSrc, parSrc]
  split <;> rename_i h <;> simp [h]

theorem parSrc_cons (s : Nat) (ss : List Nat) (d : Nat) (ds : List Nat) (z : Nat) :
    parSrc (s :: ss) (d :: ds) z = if d = z then some s else parSrc ss ds z := by
  unfold parSrc
  rw [List.findIdx?_cons]
  by_cases h : d = z
  · subst h; simp
  · have : (d == z) = false := by simpa using h
    simp only [this, if_neg h, Bool.false_eq_true, ite_false]
    cases List.findIdx? (· == z) ds <;> simp

theorem parSrc_nil_left (ds : List Nat) (z : Nat) : parSrc [] ds z = none := by
  unfold parSrc; split <;> simp

theorem parSrc_nil_right (ss : List Nat) (z : Nat) : parSrc ss [] z = none := by
  simp [parSrc]

theorem parSrc_mem {ss ds : List Nat} {z s : Nat} (h : parSrc ss ds z = some s) : s ∈ ss := by
  unfold parSrc at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem parSrc_none {ss ds : List Nat} {z : Nat} (hl : ss.length = ds.length)
    (h : parSrc ss ds z = none) : z ∉ ds := by
  intro hz
  unfold parSrc at h
  split at h
  · rename_i j hj
    obtain ⟨hj', -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    rw [List.getElem?_eq_none_iff] at h
    omega
  · rename_i hj
    have := List.findIdx?_eq_none_iff.1 hj z hz
    simp at this

/-- What the annotation's parallel-move fold leaves in a non-root `z`. -/
theorem mem_parmove_fold {origin : Array (List Nat)} (V : Nat → List Nat) :
    ∀ (ss ds : List Nat), ds.Nodup → ∀ (a : Holds) (z k : Nat), origin[z]?.getD [] = [] →
      k ∈ ((ds.zip (ss.map V)).foldl (fun holds (d, keys) => setHolds origin d keys holds) a).getD z [] →
      (∃ s, parSrc ss ds z = some s ∧ k ∈ V s) ∨ (parSrc ss ds z = none ∧ k ∈ a.getD z [])
  | [], ds, _, a, z, k, _, hk => by simp at hk; exact .inr ⟨parSrc_nil_left ds z, hk⟩
  | _ :: _, [], _, a, z, k, _, hk => by simp at hk; exact .inr ⟨parSrc_nil_right _ z, hk⟩
  | s :: ss, d :: ds, hnd, a, z, k, hz, hk => by
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons] at hk
      have hnd' := (List.nodup_cons.1 hnd)
      rw [parSrc_cons]
      rcases mem_parmove_fold V ss ds hnd'.2 _ z k hz hk with ⟨s', hs', hk'⟩ | ⟨hnone, hk'⟩
      · by_cases hdz : d = z
        · subst hdz
          refine absurd ?_ hnd'.1
          unfold parSrc at hs'; split at hs' <;> rename_i j hj
          · obtain ⟨hj', hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
            have : ds[j] = d := by simpa using hp
            exact this ▸ List.getElem_mem hj'
          · cases hs'
        · rw [if_neg hdz]; exact .inl ⟨s', hs', hk'⟩
      · have hmem : k ∈ holdsOf origin (setHolds origin d (V s) a) z := by
          rw [holdsOf_eq, if_pos hz]; exact hk'
        rcases mem_setHolds hmem with ⟨h1, -⟩ | ⟨-, ⟨hd, hk2, -⟩ | ⟨hd, rfl, hk2⟩ | ⟨hd, hzd, hk2⟩⟩
        · exact absurd hz h1
        · have hdz : d ≠ z := fun e => hd (e ▸ hz)
          rw [if_neg hdz]; exact .inr ⟨hnone, hk2⟩
        · rw [if_pos rfl]; exact .inl ⟨s, rfl, hk2⟩
        · rw [if_neg (Ne.symm hzd)]; exact .inr ⟨hnone, hk2⟩

theorem parSrc_of_not_mem {ss ds : List Nat} {z : Nat} (h : z ∉ ds) : parSrc ss ds z = none := by
  unfold parSrc
  have : ds.findIdx? (· == z) = none :=
    List.findIdx?_eq_none_iff.2 fun y hy => by
      simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact h hy
  rw [this]

/-- What a fold of `setHolds · []` leaves. -/
theorem mem_setNil_fold {origin : Array (List Nat)} :
    ∀ (D : List Nat) (h : Holds) (z k : Nat),
      k ∈ holdsOf origin (D.foldl (fun holds d => setHolds origin d [] holds) h) z →
      (z ∉ D → k ∈ holdsOf origin h z) ∧ (z ∈ D → origin[z]?.getD [] ≠ [] ∧ k ∈ origin[z]?.getD [])
  | [], h, z, k, hk => ⟨fun _ => hk, fun hz => absurd hz (List.not_mem_nil)⟩
  | d :: D, h, z, k, hk => by
      simp only [List.foldl_cons] at hk
      obtain ⟨h1, h2⟩ := mem_setNil_fold D _ z k hk
      by_cases hzD : z ∈ D
      · obtain ⟨hr, hko⟩ := h2 hzD
        refine ⟨fun hz => absurd (List.mem_cons_of_mem _ hzD) hz, fun _ => ⟨hr, hko⟩⟩
      · have hk1 := h1 hzD
        rcases mem_setHolds hk1 with ⟨hr, hko⟩ | ⟨hz, ⟨hd, hk2, -⟩ | ⟨hd, rfl, hk2⟩ | ⟨hd, hzd, hk2⟩⟩
        · have hko' : k ∈ holdsOf origin h z := by rw [holdsOf_eq, if_neg hr]; exact hko
          exact ⟨fun _ => hko', fun _ => ⟨hr, hko⟩⟩
        · have hzd : z ≠ d := fun e => hd (e ▸ hz)
          refine ⟨fun _ => by rw [holdsOf_eq, if_pos hz]; exact hk2, fun hm => ?_⟩
          rcases List.mem_cons.1 hm with e | e
          · exact absurd e hzd
          · exact absurd e hzD
        · simp at hk2
        · refine ⟨fun _ => by rw [holdsOf_eq, if_pos hz]; exact hk2, fun hm => ?_⟩
          rcases List.mem_cons.1 hm with e | e
          · exact absurd e hzd
          · exact absurd e hzD

open KeyTraceProof in
theorem define_keep {key : Option reg} {d z : Nat} {K : Nat → List Nat} {k : Nat} (hz : z ≠ d)
    (hk : k ∈ K z) (hne : some k ≠ key.map regKey) (hpos : 0 < k) : k ∈ defineKeys key d K z := by
  simp only [defineKeys, if_neg hz]
  cases key with
  | none => exact hk
  | some r =>
      simp only [List.mem_filter, bne_iff_ne, ne_eq]
      refine ⟨hk, ?_⟩
      rw [ShapeMatching.regKey_of_nat hpos]
      intro e; exact hne (by simp [e])

/-! ## The step invariant

Through one instruction, a key the annotation reports for a live variable, other than the RTL
result's, is in the key trace. -/

section StepInv
open KeyTraceProof ShapeKeys
variable {cfg : Config.CompilerConfig} {t : Trace} {origin : Array (List Nat)}
  {ins : RTL.instruction}

theorem root_holds {h : Holds} {z : Nat} (hr : origin[z]?.getD [] ≠ []) {k : Nat}
    (hk : k ∈ origin[z]?.getD []) : k ∈ holdsOf origin h z := by
  rw [holdsOf_eq, if_neg hr]; exact hk

theorem nonroot_holds {h : Holds} {z : Nat} (hr : origin[z]?.getD [] = []) {k : Nat}
    (hk : k ∈ h.getD z []) : k ∈ holdsOf origin h z := by
  rw [holdsOf_eq, if_pos hr]; exact hk

theorem step_inv {x : XInstruction} {h : Holds} {K : Nat → List Nat} {A : IndexSet}
    (hroot : ∀ z ∈ xtlDefs x, ∀ k ∈ origin[z]?.getD [], some k = (resKey ins).map regKey)
    (hpm : ∀ ss ds a b, x = .parmove ss ds a b → ds.Nodup ∧ ss.length = ds.length)
    (hclob : ∀ z ∈ A,
      (∀ sg tgt args rs, x = .call sg tgt args rs → z ∉ rs → callClobbered cfg t z = false) ∧
      (∀ ef args res, x = .builtin ef args res → (∀ v, res = .BR v → z ≠ v) →
        builtinClobbered ef z = false))
    (hterm : ((∃ a, x = .ret a) ∨ ∃ sg tg a, x = .tailcall sg tg a) → ∀ z, z ∉ A)
    (hpos : ∀ z k, k ∈ holdsOf origin (holdsStep origin h x) z → 0 < k)
    (hinv : ∀ z ∈ liveBefore t.function x A, ∀ k ∈ holdsOf origin h z,
      some k ≠ (resKey ins).map regKey → k ∈ K z) :
    ∀ z ∈ A, ∀ k ∈ holdsOf origin (holdsStep origin h x) z,
      some k ≠ (resKey ins).map regKey → k ∈ keyStep cfg t ins K x z := by
  intro z hz k hk hne
  have hpk := hpos z k hk
  have hnr : ∀ a, x ≠ .ret a := fun a e => hterm (.inl ⟨a, e⟩) z hz
  have hnt : ∀ sg tg a, x ≠ .tailcall sg tg a := fun sg tg a e => hterm (.inr ⟨sg, tg, a, e⟩) z hz
  -- an instruction that does not define `z` passes the invariant at `z`
  have keep : z ∉ xtlDefs x → k ∈ holdsOf origin h z → k ∈ K z := fun hd hk' =>
    hinv z (KeyFinish.live_keep _ x A z hz hd hnr hnt) k hk' hne
  have noroot : z ∈ xtlDefs x → origin[z]?.getD [] ≠ [] → k ∈ origin[z]?.getD [] → False :=
    fun hd _ hko => hne (hroot z hd k hko)
  -- the definition-like instructions: a fold of `setHolds · []` over `D = xtlDefs x`
  have defs : ∀ D, D = xtlDefs x →
      k ∈ holdsOf origin (D.foldl (fun holds d => setHolds origin d [] holds) h) z →
      z ∉ D ∧ k ∈ K z := by
    intro D hD hk'
    obtain ⟨h1, h2⟩ := mem_setNil_fold D h z k hk'
    by_cases hzD : z ∈ D
    · obtain ⟨hr, hko⟩ := h2 hzD
      exact absurd (noroot (hD ▸ hzD) hr hko) id
    · exact ⟨hzD, keep (hD ▸ hzD) (h1 hzD)⟩
  cases x with
  | move s d | reload s d =>
      simp only [holdsStep] at hk
      simp only [keyStep, flowSrc]
      rcases mem_setHolds hk with ⟨hr, hko⟩ | ⟨hzr, ⟨hd, hk2, -⟩ | ⟨hd, rfl, hk2⟩ | ⟨hd, hzd, hk2⟩⟩
      · by_cases hzd : z = d
        · exact absurd (noroot (by simp [xtlDefs, hzd]) hr hko) id
        · rw [if_neg hzd]; exact keep (by simp [xtlDefs, hzd]) (root_holds hr hko)
      · have hzd : z ≠ d := fun e => hd (e ▸ hzr)
        rw [if_neg hzd]; exact keep (by simp [xtlDefs, hzd]) (nonroot_holds hzr hk2)
      · rw [if_pos rfl]
        exact hinv s (KeyFinish.live_src _ s z A hz _ (by simp)) k hk2 hne
      · rw [if_neg hzd]; exact keep (by simp [xtlDefs, hzd]) (nonroot_holds hzr hk2)
  | spill tm v =>
      simp only [holdsStep] at hk
      simp only [keyStep, flowSrc]
      -- the inner `setHolds v []`
      have inner : ∀ w, origin[w]?.getD [] = [] →
          k ∈ (setHolds origin v [] h).getD w [] → w ≠ v ∧ k ∈ holdsOf origin h w := by
        intro w hw hkw
        rcases mem_setHolds (nonroot_holds (h := setHolds origin v [] h) hw hkw) with
          ⟨h1, -⟩ | ⟨-, ⟨hd, hk2, -⟩ | ⟨hd, rfl, hk2⟩ | ⟨hd, hzd, hk2⟩⟩
        · exact absurd hw h1
        · exact ⟨fun e => hd (e ▸ hw), nonroot_holds hw hk2⟩
        · simp at hk2
        · exact ⟨hzd, nonroot_holds hw hk2⟩
      rcases mem_setHolds hk with ⟨hr, hko⟩ | ⟨hzr, ⟨-, hk2, -⟩ | ⟨-, rfl, hk2⟩ | ⟨-, -, hk2⟩⟩
      · by_cases hzv : z = v
        · exact absurd (noroot (by simp [xtlDefs, hzv]) hr hko) id
        · rw [if_neg hzv]; exact keep (by simp [xtlDefs, hzv]) (root_holds hr hko)
      · obtain ⟨hzv, hk3⟩ := inner z hzr hk2
        rw [if_neg hzv]; exact keep (by simp [xtlDefs, hzv]) hk3
      · simp only [List.mem_append, List.mem_filter] at hk2
        rcases hk2 with hk2 | ⟨hk2, -⟩
        · rw [holdsOf_eq, if_pos hzr] at hk2
          obtain ⟨hzv, hk3⟩ := inner z hzr hk2
          rw [if_neg hzv]; exact keep (by simp [xtlDefs, hzv]) hk3
        · rcases mem_setHolds hk2 with ⟨hr, hko⟩ | ⟨hvr, ⟨hd, -, -⟩ | ⟨-, -, hk3⟩ | ⟨-, hne', -⟩⟩
          · exact absurd (hroot v (by simp [xtlDefs]) k hko) hne
          · exact absurd hvr hd
          · simp at hk3
          · exact absurd rfl hne'
      · obtain ⟨hzv, hk3⟩ := inner z hzr hk2
        rw [if_neg hzv]; exact keep (by simp [xtlDefs, hzv]) hk3
  | parmove ss ds ia fa =>
      obtain ⟨hnd, hlen⟩ := hpm ss ds ia fa rfl
      simp only [holdsStep] at hk
      simp only [keyStep]
      rw [KeyFinish.flowSrc_parmove]
      by_cases hzr : origin[z]?.getD [] = []
      · rw [holdsOf_eq, if_pos hzr] at hk
        rcases mem_parmove_fold (holdsOf origin h) ss ds hnd h z k hzr hk with
          ⟨s, hs, hk2⟩ | ⟨hs, hk2⟩
        · rw [hs]
          exact hinv s (KeyFinish.live_parmove_src _ ss ds ia fa A s (parSrc_mem hs)) k hk2 hne
        · rw [hs]
          exact hinv z (KeyFinish.live_parmove_keep _ ss ds ia fa A z hz (parSrc_none hlen hs)) k
            (nonroot_holds hzr hk2) hne
      · rw [holdsOf_eq, if_neg hzr] at hk
        by_cases hzd : z ∈ ds
        · exact absurd (noroot (by simpa [xtlDefs] using hzd) hzr hk) id
        · rw [parSrc_of_not_mem hzd]
          exact hinv z (KeyFinish.live_parmove_keep _ ss ds ia fa A z hz hzd) k (root_holds hzr hk) hne
  | op _ _ d | load _ _ _ d =>
      simp only [holdsStep] at hk
      obtain ⟨hzd, hk2⟩ := defs [d] rfl (by simpa using hk)
      simp only [keyStep]
      exact define_keep (by simpa using hzd) hk2 hne hpk
  | call sg tg args rs =>
      simp only [holdsStep] at hk
      obtain ⟨hzd, hk2⟩ := defs rs rfl hk
      have hc := (hclob z hz).1 sg tg args rs rfl hzd
      match rs, hzd with
      | [r], hzd =>
          simp only [keyStep, clearKeys, hc]
          simp only [Bool.false_eq_true, and_false, ite_false]
          exact define_keep (by simpa using hzd) hk2 hne hpk
      | [], _ => simpa [keyStep] using hk2
      | _ :: _ :: _, _ => simpa [keyStep] using hk2
  | builtin ef args res =>
      simp only [holdsStep] at hk
      obtain ⟨hzd, hk2⟩ := defs _ rfl hk
      cases res with
      | BR v =>
          have hzv : z ≠ v := by simpa [xtlDefs, Common.AST.params_of_builtin_res] using hzd
          have hc := (hclob z hz).2 ef args _ rfl (fun v' e => by cases e; exact hzv)
          simp only [keyStep, clearKeys, hc, Bool.false_eq_true, and_false, ite_false]
          exact define_keep hzv hk2 hne hpk
      | BR_none =>
          have hc := (hclob z hz).2 ef args _ rfl (fun v' e => by cases e)
          simp only [keyStep, clearKeys, hc, Bool.false_eq_true, and_false, ite_false]
          exact hk2
      | BR_splitlong hi lo =>
          have hc := (hclob z hz).2 ef args _ rfl (fun v' e => by cases e)
          simp only [keyStep, clearKeys, hc, Bool.false_eq_true, and_false, ite_false]
          exact hk2
  | store _ _ _ _ => exact keep (by simp [xtlDefs]) (by simpa [holdsStep] using hk)
  | cond _ _ _ _ => exact keep (by simp [xtlDefs]) (by simpa [holdsStep] using hk)
  | jumptable _ _ => exact keep (by simp [xtlDefs]) (by simpa [holdsStep] using hk)
  | branch _ => exact keep (by simp [xtlDefs]) (by simpa [holdsStep] using hk)
  | ret a => exact absurd rfl (hnr a)
  | tailcall sg tg a => exact absurd rfl (hnt sg tg a)

end StepInv

/-! ## Through the block -/

section Block
open KeyTraceProof ShapeKeys
variable {cfg : Config.CompilerConfig} {t : Trace} {origin : Array (List Nat)}
  {ins : RTL.instruction} {i : Nat} {xs : List XInstruction}

/-- The annotation's holds before position `p`, from `h0`. -/
def holdsAt (origin : Array (List Nat)) (h0 : Holds) (xs : List XInstruction) (p : Nat) : Holds :=
  (xs.take p).foldl (holdsStep origin) h0

theorem holdsAt_succ (h0 : Holds) (p : Nat) (hp : p < xs.length) :
    holdsAt origin h0 xs (p + 1) = holdsStep origin (holdsAt origin h0 xs p) xs[p] := by
  unfold holdsAt
  rw [List.take_add_one, List.getElem?_eq_getElem hp, List.foldl_append]
  rfl

theorem liveAt_succ (p : Nat) (hp : p < xs.length) :
    liveAt t i xs p = liveBefore t.function xs[p] (liveAt t i xs (p + 1)) := by
  unfold liveAt
  rw [List.drop_eq_getElem_cons hp, List.foldr_cons]

theorem split_at (p : Nat) (hp : p < xs.length) :
    xs = xs.take p ++ xs[p] :: xs.drop (p + 1) ∧ (xs.take p).length = p := by
  refine ⟨?_, by simp; omega⟩
  conv => lhs; rw [← List.take_append_drop p xs]
  rw [List.drop_eq_getElem_cons hp]

/-- The block-level form of the facts `step_inv` needs. -/
structure InvFacts (cfg : Config.CompilerConfig) (t : Trace) (origin : Array (List Nat))
    (ins : RTL.instruction) (i : Nat) (xs : List XInstruction) (h0 : Holds) : Prop where
  root : ∀ x ∈ xs, ∀ z ∈ xtlDefs x, ∀ k ∈ origin[z]?.getD [], some k = (resKey ins).map regKey
  parmove : ∀ x ∈ xs, ∀ ss ds a b, x = .parmove ss ds a b → ds.Nodup ∧ ss.length = ds.length
  clob : ∀ pre x post, xs = pre ++ x :: post → ∀ z ∈ liveAt t i xs (pre.length + 1),
      (∀ sg tgt args rs, x = .call sg tgt args rs → z ∉ rs → callClobbered cfg t z = false) ∧
      (∀ ef args res, x = .builtin ef args res → (∀ v, res = .BR v → z ≠ v) →
        builtinClobbered ef z = false)
  term : ∀ pre x post, xs = pre ++ x :: post →
      ((∃ a, x = .ret a) ∨ ∃ sg tg a, x = .tailcall sg tg a) →
      ∀ z, z ∉ liveAt t i xs (pre.length + 1)
  pos : ∀ p z k, k ∈ holdsOf origin (holdsAt origin h0 xs p) z → 0 < k

/-- **The invariant.** Before every position, a key the annotation reports for a live variable,
other than the RTL result's, is in the raw key trace. -/
theorem inv_trace {h0 : Holds} (F : InvFacts cfg t origin ins i xs h0) :
    ∀ p ≤ xs.length, ∀ z ∈ liveAt t i xs p, ∀ k ∈ holdsOf origin (holdsAt origin h0 xs p) z,
      some k ≠ (resKey ins).map regKey → k ∈ rawKeys cfg t ins (holdsOf origin h0) xs p z := by
  intro p
  induction p with
  | zero => intro _ z _ k hk _; simpa [holdsAt, rawKeys] using hk
  | succ p ih =>
      intro hp z hz k hk hne
      have hp' : p < xs.length := by omega
      obtain ⟨hsplit, hlen⟩ := split_at p hp'
      have hx : xs[p] ∈ xs := List.getElem_mem hp'
      rw [rawKeys_succ _ _ _ _ _ _ hp']
      rw [holdsAt_succ _ _ hp'] at hk
      refine step_inv (F.root _ hx) (F.parmove _ hx) (fun z hz => ?_) (fun h z => ?_)
        (fun z k hk => ?_) (fun z hz k hk hne => ?_) z hz k hk hne
      · have := F.clob _ _ _ hsplit z (by rw [hlen]; exact hz); exact this
      · have := F.term _ _ _ hsplit h z; rwa [hlen] at this
      · have := F.pos (p + 1) z k (by rw [holdsAt_succ _ _ hp']; exact hk); exact this
      · rw [← liveAt_succ p hp'] at hz
        exact ih (by omega) z hz k hk hne

theorem mem_holdsClose {b : XBlock} {H : Holds} {z k : Nat}
    (hsrc : Lib.Maps.PTree.get b.source t.source.fn_code = some ins)
    (hk : k ∈ holdsOf origin (holdsClose t origin b H) z) :
    k ∈ holdsOf origin H z ∧
      (origin[z]?.getD [] = [] → k ∉ lost origin ins b.instructions) := by
  unfold holdsClose at hk
  rw [hsrc] at hk
  dsimp only at hk
  rw [holdsOf_eq] at hk
  split at hk
  · rename_i hz
    rw [getD_map_nil (by intro z; split <;> simp)] at hk
    rw [if_pos (by simpa using hz)] at hk
    simp only [List.mem_filter] at hk
    refine ⟨nonroot_holds hz hk.1, fun _ => ?_⟩
    simpa [lost] using hk.2
  · rename_i hz
    exact ⟨root_holds hz hk, fun h => absurd h hz⟩

theorem keyStep_flow {K : Nat → List Nat} {y : XInstruction}
    (hy : ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n) (w : Nat) :
    keyStep cfg t ins K y w = K (flowSrc y w) := by
  rcases hy with hy | ⟨n, rfl⟩
  · cases y <;> simp_all [ShapeMatching.xtok, keyStep]
  · rfl

/-- Moves and branches pass keys along `flowSrc`. -/
theorem foldl_chain : ∀ (ys : List XInstruction) (K : Nat → List Nat),
    (∀ y ∈ ys, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n) →
    ∀ z, ys.foldl (keyStep cfg t ins) K z = K (ys.foldr flowSrc z)
  | [], _, _, _ => rfl
  | y :: ys, K, hys, z => by
      simp only [List.foldl_cons, List.foldr_cons]
      rw [foldl_chain ys _ (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')) z,
        keyStep_flow (hys y List.mem_cons_self)]

/-- At the end of `pre ++ x :: post`, with `post` only moves and branches, the raw keys are
those just after `x`, along the chain. -/
theorem rawKeys_end (K0 : Nat → List Nat) {pre post : List XInstruction} {x : XInstruction}
    (hxs : xs = pre ++ x :: post) (hpost : ∀ y ∈ post, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n)
    (z : Nat) :
    rawKeys cfg t ins K0 xs xs.length z =
      keyStep cfg t ins (pre.foldl (keyStep cfg t ins) K0) x (post.foldr flowSrc z) := by
  unfold rawKeys
  rw [List.take_length, hxs, List.foldl_append, List.foldl_cons, foldl_chain post _ hpost]

theorem core_dest_keys {K : Nat → List Nat} {x : XInstruction} {d k : Nat}
    (hd : KeyFinish.coreDest x = some d) (hk : some k = (resKey ins).map regKey) :
    k ∈ keyStep cfg t ins K x d := by
  have hdef : k ∈ defineKeys (resKey ins) d K d := by
    simp only [defineKeys, ite_true]
    rw [← hk]; simp
  match x, hd with
  | .op _ _ d', hd => cases hd; exact hdef
  | .load _ _ _ d', hd => cases hd; exact hdef
  | .call _ _ _ [d'], hd =>
      cases hd; simp only [keyStep, clearKeys, ne_eq, not_true_eq_false, false_and, ite_false]
      exact hdef
  | .builtin _ _ (.BR d'), hd =>
      cases hd; simp only [keyStep, clearKeys, ne_eq, not_true_eq_false, false_and, ite_false]
      exact hdef
  | .move .., hd | .reload .., hd | .spill .., hd | .parmove .., hd | .store .., hd
  | .tailcall .., hd | .branch _, hd | .cond .., hd | .jumptable .., hd | .ret _, hd
  | .call _ _ _ [], hd | .call _ _ _ (_ :: _ :: _), hd
  | .builtin _ _ .BR_none, hd | .builtin _ _ (.BR_splitlong _ _), hd =>
      simp [KeyFinish.coreDest] at hd

/-- **`finish`, from the block facts.** -/
theorem finish_block {b : XBlock} (hb : t.function.blocks[i]? = some b)
    (hpred : LivenessSound.PredWF t.function)
    (hsrc : Lib.Maps.PTree.get b.source t.source.fn_code = some ins)
    (F : InvFacts cfg t origin ins i b.instructions ((holdsAtBlocks t origin).1[i]?.getD {}))
    (hchain : ∀ z ∈ t.liveness.after[i]?.getD {},
      ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
        some k = (resKey ins).map regKey →
        ∃ pre x post, b.instructions = pre ++ x :: post ∧
          KeyFinish.coreDest x = some (post.foldr flowSrc z) ∧
          ∀ y ∈ post, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n)
    (hdead : ∀ r, deadKey ins b.instructions = some r → ∀ z ∈ t.liveness.after[i]?.getD {},
      ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
        Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat k ≠ r) :
    ∀ z ∈ t.liveness.after[i]?.getD {},
      ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
        k ∈ keys cfg t origin ins i b.instructions b.instructions.length z := by
  intro z hz k hk
  have hk' := finish_hsub t origin hpred i b hb z k hk
  unfold blockHolds at hk'
  obtain ⟨hk1, hlost⟩ := mem_holdsClose hsrc hk'
  have hraw : k ∈ rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}))
      b.instructions b.instructions.length z := by
    by_cases hrk : some k = (resKey ins).map regKey
    · obtain ⟨pre, x, post, hxs, hd, hpost⟩ := hchain z hz k hk hrk
      rw [rawKeys_end _ hxs hpost]
      exact core_dest_keys hd hrk
    · refine inv_trace F _ (Nat.le_refl _) z ?_ k ?_ hrk
      · simpa [liveAt] using hz
      · simpa [holdsAt] using hk1
  have hC : k ∈ (if b.instructions.length = b.instructions.length ∧ b.instructions ≠ [] then
      closeKeys origin (lost origin ins b.instructions)
        (rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) b.instructions
          b.instructions.length)
      else rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})) b.instructions
        b.instructions.length) z := by
    split
    · simp only [closeKeys]
      split
      · rename_i hz0
        simp only [List.mem_filter]
        exact ⟨hraw, by simpa using hlost (by simpa using hz0)⟩
      · exact hraw
    · exact hraw
  unfold keys
  rw [if_pos rfl]
  unfold dropKey
  split
  · rename_i r hr
    simp only [List.mem_filter, bne_iff_ne, ne_eq]
    exact ⟨by simpa using hC, fun e => hdead r hr z hz k hk (RangeTypes.regKey_inj e)⟩
  · simpa using hC

end Block

end CompCert4Lean.Allocator.Complete.KeyFinish
