import CompCert4Lean.Allocator.Complete.WindowCounts
import CompCert4Lean.Allocator.Complete.BudgetAnnotation
import CompCert4Lean.Allocator.Complete.SpillPreserve

/-!
# What the rest of an original block reads after a core instruction

`makeBlock` emits moves into the operands, the core instruction, moves out of its results and
the branch. So after a core instruction (anything but a move or a parallel move) the rest of
the block reads only what the core defines (`CR`, `buildXTL_cr`). Dead-code elimination keeps
this (`eliminateBlock_cr`, `elim_cr`).

With `cut_registers`, a machine-register variable live just after a core instruction's spill
code is one of that instruction's results (`fixed_live_core`).
-/

namespace CompCert4Lean.Allocator.Complete.FixedRanges

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SlotSeparation XTLFixed SlotBuild
open BoundaryRegisters WindowCounts BudgetAnnotation
open Common.AST Backend Backend.Locations X86.Machregs

/-- Instructions other than (parallel) moves, reloads and spills. -/
def CoreI : XInstruction → Bool
  | .move .. | .reload .. | .spill .. | .parmove .. => false
  | _ => true

/-- After each core instruction, the rest of the code reads only what it defines. -/
def CR : List XInstruction → Prop
  | [] => True
  | J :: rest => (CoreI J = true → ∀ i ∈ rest, ∀ x, LUse i x → x ∈ xtlDefs J) ∧ CR rest

theorem cr_nc_append : ∀ {M c : List XInstruction}, (∀ i ∈ M, CoreI i = false) → CR c →
    CR (M ++ c)
  | [], _, _, h => h
  | i :: M, _, hM, h => ⟨fun hc => by simp [hM i List.mem_cons_self] at hc,
      cr_nc_append (fun k hk => hM k (List.mem_cons_of_mem _ hk)) h⟩

theorem cr_branch (s : RTL.node) : CR [.branch s] :=
  ⟨fun _ i hi => by simp at hi, trivial⟩

theorem cr_last (K : XInstruction) : CR [K] := ⟨fun _ i hi => by simp at hi, trivial⟩

/-- `CR` in positional form. -/
theorem cr_at : ∀ {pre : List XInstruction} {J : XInstruction} {rest : List XInstruction},
    CR (pre ++ J :: rest) → CoreI J = true → ∀ i ∈ rest, ∀ x, LUse i x → x ∈ xtlDefs J
  | [], _, _, h, hJ => h.1 hJ
  | _ :: pre, _, _, h, hJ => cr_at (pre := pre) h.2 hJ

/-! ## `makeBlock` -/

theorem nc_par {V : Array Variable} {srcs dsts : List Nat} {c : List XInstruction}
    (h : ParShape V srcs dsts c) : ∀ i ∈ c, CoreI i = false := by
  rcases h with ⟨rfl, -⟩ | ⟨s, d, rfl, -, -⟩ | ⟨it, ft, rfl, -⟩ <;> simp [CoreI]

theorem nc_moveList {srcs dsts : List Nat} {c : List XInstruction}
    (h : moveList srcs dsts = .ok c) : ∀ i ∈ c, CoreI i = false := fun i hi => by
  obtain ⟨s, d, rfl, -⟩ := (SlotBuild.moveList_ok h).2 i hi; rfl

/-- Move code: reads its sources, and is not core. -/
def MC (srcs dsts : List Nat) (c : List XInstruction) : Prop :=
  MoveCode srcs dsts c ∧ ∀ i ∈ c, CoreI i = false

theorem htm_par (P : Prop) (srcs dsts : List Nat) :
    HT (fun _ => P) (fun c _ => P ∧ MC srcs dsts c) (parallel srcs dsts) :=
  ht_mono (ht_parallel (Inv := fun _ => P) (fun _ _ h _ => h) srcs dsts) (fun _ h => h)
    fun _ _ h => ⟨h.1, moveCode_par h.2, nc_par h.2⟩

theorem htm_moves (P : Prop) (srcs dsts : List Nat) :
    HT (fun _ => P) (fun c _ => P ∧ MC srcs dsts c) (monadLift (moveList srcs dsts)) :=
  ht_lift fun _ hc _ hp => ⟨hp, moveCode_moveList hc, nc_moveList hc⟩

/-- Code `M1 ++ K :: M2 ++ [branch]` with move code around a core `K` whose results `M2` reads. -/
theorem cr_shape {M1 M2 : List XInstruction} {K : XInstruction} {s : RTL.node}
    (h1 : ∀ i ∈ M1, CoreI i = false) (h2 : ∀ i ∈ M2, CoreI i = false)
    (hK : ∀ i ∈ M2, ∀ x, LUse i x → x ∈ xtlDefs K) : CR (M1 ++ K :: (M2 ++ [.branch s])) :=
  cr_nc_append h1 ⟨fun _ i hi x hx => by
    rcases List.mem_append.1 hi with hi | hi
    · exact hK i hi x hx
    · simp only [List.mem_singleton] at hi; subst hi; exact absurd hx (lUse_branch _ _),
    cr_nc_append h2 (cr_branch s)⟩

theorem ht_makeBlock_cr (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction) :
    HT (fun _ => True) (fun code _ => CR code) (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  split
  all_goals
    dsimp only
    split
    rotate_left
    · exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
  case h_1.isTrue => exact ht_pure fun _ _ => cr_branch _
  case h_2.isTrue =>
    exact ht_bind (htm_moves True _ _) fun c => ht_pure fun _ hc => cr_nc_append hc.2.2 (cr_branch _)
  case h_4.isTrue =>
    exact ht_pure fun _ _ => ⟨fun _ i hi x hx => by
      simp only [List.mem_singleton] at hi; subst hi; exact absurd hx (lUse_branch _ _),
      cr_branch _⟩
  case h_5.isTrue =>
    exact ht_pure fun _ _ => ⟨fun _ i hi x hx => by
      simp only [List.mem_singleton] at hi; subst hi; exact absurd hx (lUse_branch _ _),
      cr_branch _⟩
  case h_9.isTrue => exact ht_pure fun _ _ => cr_last _
  case h_10.isTrue => exact ht_pure fun _ _ => cr_last _
  case h_11.isTrue => exact ht_pure fun _ _ => cr_last _
  case h_12.isTrue =>
    obtain ⟨m, hm'⟩ := resultLocation_eq sg
    rw [hm', pure_bind]
    exact ht_bind (htm_par True _ _) fun c => ht_pure fun _ hc => cr_nc_append hc.2.2 (cr_last _)
  case h_6.isTrue =>
    rename_i sg' callee args dst succ _
    obtain ⟨m, hm'⟩ := resultLocation_eq sg'
    refine ht_bind (ht_fixedPairs' True _) fun locs => ?_
    rw [hm', pure_bind]
    refine ht_bind (htm_par True _ _) fun c1 => ?_
    refine ht_bind (htm_par _ _ _) fun c2 => ht_pure fun _ h => ?_
    simp only [List.append_assoc, List.cons_append]
    exact cr_shape h.1.2.2 h.2.2 fun i hi x hx => by
      have := h.2.1.1 i hi x hx
      simpa [xtlDefs] using this
  case h_7.isTrue =>
    refine ht_bind (ht_fixedPairs' True _) fun locs => ?_
    exact ht_bind (htm_par True _ _) fun c1 => ht_pure fun _ h => cr_nc_append h.2.2 (cr_last _)
  case h_8.isTrue =>
    refine ht_bind (htm_moves True _ _) fun c1 => ?_
    refine ht_bind (htm_moves _ _ _) fun c2 => ht_pure fun _ h => ?_
    simp only [List.append_assoc, List.cons_append]
    exact cr_shape h.1.2.2 h.2.2 fun i hi x hx => by
      simpa [xtlDefs] using h.2.1.1 i hi x hx
  case h_3.isTrue =>
    rename_i op args dst succ _ _
    generalize operationConstraints op = oc
    obtain ⟨ac, rc⟩ := oc
    dsimp only
    have K : ∀ (aa : List Nat) (ar : Nat) (P : Prop),
        HT (fun _ => P) (fun code _ => CR code) (do
          let a ← (liftM (moveList (args.map fun r =>
            rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) aa) : BuildM _)
          let b ← (liftM (moveList [ar]
            [rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0)]) : BuildM _)
          pure (a ++ [XInstruction.op op aa ar] ++ b ++ [XInstruction.branch succ])) := by
      intro aa ar P
      refine ht_bind (htm_moves _ _ _) fun c1 => ?_
      refine ht_bind (htm_moves _ _ _) fun c2 => ht_pure fun _ h => ?_
      simp only [List.append_assoc, List.cons_append]
      exact cr_shape h.1.2.2 h.2.2 fun i hi x hx => by
        simpa [xtlDefs] using h.2.1.1 i hi x hx
    split
    · refine ht_bind (ht_fresh' True _) fun t => ?_
      rw [pure_bind]
      exact K _ t True
    · rw [pure_bind]
      exact K _ _ True

/-- Every block of `buildXTL`'s output satisfies `CR`. -/
theorem buildXTL_cr {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∀ b ∈ f.blocks.toList, CR b.instructions := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Inv : Array XBlock → Array Variable → Prop := fun bs _ => ∀ b ∈ bs.toList, CR b.instructions
  have hInv : ∀ bs, Mono (Inv bs) := fun _ _ _ h _ => h
  suffices H : BInv st ∧ Extends R.variables st.variables ∧ Inv blocks st.variables from H.2.2
  refine (?_ : HT (Inv #[]) Inv _) _ (binv_init hV) (by simp [Inv]) _ _ hx
  refine ht_bind (Q1 := Inv) ?_ fun bs => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ht_forIn' Inv _ _ _ fun i _ bs => ?_
    refine ht_bind (ht_mono (ht_frame (F := Inv bs) (ht_makeBlock_cr cfg src.fn_sig types R _ _)
      (hInv bs)) (fun V h => ⟨trivial, h⟩) (fun _ _ h => h)) fun code =>
        ht_pure fun V h => fun b hb => ?_
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.2 b hb
    · exact h.1
  · split
    · refine ht_bind (ht_fixedPairs _ (hInv bs)) fun locs => ?_
      refine ht_bind (ht_parallel (Inv := fun V => Inv bs V ∧ FixedList V _ locs)
        (fun V V' h he => ⟨hInv bs V V' h.1 he, fixedList_mono he h.2⟩) _ _) fun code => ?_
      refine ht_pure fun V h => fun b hb => ?_
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · rcases mem_modify hb with hb | ⟨b0, hb0, rfl⟩
        · exact h.1.1 b hb
        · exact h.1.1 b0 hb0
      · exact cr_nc_append (nc_par h.2) (cr_branch _)
    · exact ht_throw _

/-! ## Dead-code elimination -/

theorem elim_reads (f : XFunction) (i : XInstruction) (A : IndexSet) {y : XInstruction}
    (hy : y ∈ eliminateInstruction f i A) {x : Nat} (hx : LUse y x) : LUse i x := by
  cases i with
  | parmove ss ds it ft =>
      rcases SpillPreserve.eliminateInstruction_cases f _ A y hy with rfl | he |
        ⟨_, _, _, _, he, ⟨s, d, hsd, rfl⟩ | ⟨pairs, hsub, rfl⟩⟩
      · exact hx
      · cases y <;> simp [SpillPreserve.erase] at he
        obtain ⟨rfl, -⟩ := he
        exact hx
      · cases he
        simp only [LUse, instructionUses, List.mem_singleton] at hx ⊢
        subst hx; exact (List.of_mem_zip hsd).1
      · cases he
        simp only [LUse, instructionUses, List.mem_map] at hx ⊢
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
        exact (List.of_mem_zip (hsub.subset hab)).1
  | builtin e a r =>
      cases e <;> simp only [eliminateInstruction, List.mem_singleton] at hy <;> subst hy <;>
        first | exact hx | simp [LUse] at hx
  | _ =>
      simp only [eliminateInstruction] at hy
      repeat' split at hy
      all_goals simp_all

theorem elim_core (f : XFunction) (i : XInstruction) (A : IndexSet) :
    (CoreI i = false ∧ ∀ y ∈ eliminateInstruction f i A, CoreI y = false) ∨
      (CoreI i = true ∧ (eliminateInstruction f i A = [] ∨
        ∃ y, eliminateInstruction f i A = [y] ∧ xtlDefs y = xtlDefs i)) := by
  cases i with
  | parmove ss ds it ft =>
      refine .inl ⟨rfl, fun y hy => ?_⟩
      rcases SpillPreserve.eliminateInstruction_cases f _ A y hy with rfl | he |
        ⟨_, _, _, _, -, ⟨s, d, -, rfl⟩ | ⟨pairs, -, rfl⟩⟩
      · rfl
      · cases y <;> simp [SpillPreserve.erase] at he; rfl
      · rfl
      · rfl
  | move s d =>
      refine .inl ⟨rfl, fun y hy => ?_⟩
      simp only [eliminateInstruction] at hy
      split at hy <;> simp at hy; subst hy; rfl
  | reload | spill => exact .inl ⟨rfl, fun y hy => by simp [eliminateInstruction] at hy; subst hy; rfl⟩
  | op o a d | load c ad a d =>
      refine .inr ⟨rfl, ?_⟩
      simp only [eliminateInstruction]
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl rfl
  | builtin e a r =>
      refine .inr ⟨rfl, .inr ?_⟩
      cases e <;> exact ⟨_, rfl, rfl⟩
  | _ => exact .inr ⟨rfl, .inr ⟨_, rfl, rfl⟩⟩

theorem eliminateBlock_reads (f : XFunction) :
    ∀ (is : List XInstruction) (A : IndexSet), ∀ y ∈ eliminateBlock f is A, ∀ x, LUse y x →
      ∃ i ∈ is, LUse i x
  | [], _, y, hy, _, _ => by simp [eliminateBlock] at hy
  | i :: is, A, y, hy, x, hx => by
      rw [SlotShape.eliminateBlock_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨i, List.mem_cons_self, elim_reads f i _ hy hx⟩
      · obtain ⟨k, hk, hk'⟩ := eliminateBlock_reads f is A y hy x hx
        exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

/-- Dead-code elimination keeps `CR`. -/
theorem eliminateBlock_cr (f : XFunction) :
    ∀ (is : List XInstruction) (A : IndexSet), CR is → CR (eliminateBlock f is A)
  | [], _, _ => trivial
  | i :: is, A, h => by
      rw [SlotShape.eliminateBlock_cons]
      have ih := eliminateBlock_cr f is A h.2
      rcases elim_core f i (is.foldr (liveBefore f) A) with ⟨-, hnc⟩ | ⟨hc, he | ⟨y, he, hd⟩⟩
      · exact cr_nc_append hnc ih
      · rw [he]; exact ih
      · rw [he]
        refine ⟨fun _ k hk x hx => ?_, ih⟩
        obtain ⟨k', hk', hu⟩ := eliminateBlock_reads f is A k hk x hx
        rw [hd]; exact h.1 hc k' hk' x hu

/-! ## The original function -/

/-- Every block of the first round's function satisfies `CR`. -/
theorem original_cr {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction} (h : buildXTL cfg src types = .ok initial)
    (L0 : Liveness) {j : Nat} {b : XBlock} (hb : (eliminateDeadCode initial L0).1.blocks[j]? = some b) :
    CR b.instructions := by
  rw [eliminateDeadCode_blocks] at hb
  cases h0 : initial.blocks[j]? with
  | none => rw [h0] at hb; cases hb
  | some b0 =>
      rw [h0] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      exact eliminateBlock_cr initial _ _ (buildXTL_cr h b0 (Array.mem_toList_iff.2
        (Array.mem_of_getElem? h0)))

/-- **After a core instruction**, the rest of an original block reads only its results. -/
theorem core_rest_reads {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {initial : XFunction} (h : buildXTL cfg src types = .ok initial)
    (L0 : Liveness) {j : Nat} {b0 : XBlock} {pre rest : List XInstruction} {J : XInstruction}
    (hb : (eliminateDeadCode initial L0).1.blocks[j]? = some b0)
    (hs : b0.instructions = pre ++ J :: rest) (hJ : CoreI J = true) :
    ∀ i ∈ rest, ∀ x, LUse i x → x ∈ xtlDefs J :=
  cr_at (hs ▸ original_cr h L0 hb) hJ

/-- **A machine register live after a core instruction's code** is one of its results. -/
theorem fixed_live_core (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hF : RoundFn initial L0 F) (hL : analyzeLiveness F = .ok L)
    {j : Nat} {b0 : XBlock} {pre rest : List XInstruction} {J : XInstruction}
    (hb : (eliminateDeadCode initial L0).1.blocks[j]? = some b0)
    (hs : b0.instructions = pre ++ J :: rest) (hJ : CoreI J = true)
    {V : Nat} {Fpost : List XInstruction} (hseg : Segs V rest Fpost)
    {x : Nat} {r : mreg} (hx : (variableInfo F x).fixed = some (.R r)) (hxV : x < V)
    (hlive : x ∈ Fpost.foldr (liveBefore F) (L.after[j]?.getD {})) :
    x ∈ xtlDefs J := by
  obtain ⟨i, hi, hu⟩ := cut_registers htypes hinit hL0 hF hL hx hseg hxV j hlive
  exact core_rest_reads hinit L0 hb hs hJ i hi x hu

end CompCert4Lean.Allocator.Complete.FixedRanges
