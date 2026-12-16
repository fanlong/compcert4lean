import CompCert4Lean.Allocator.Complete.SlotBuild
import CompCert4Lean.Allocator.Complete.EntryBlockProof

/-!
# Machine-register variables are dead at block boundaries

`round_machine_dead`: in every allocation round's function `F` (`buildXTL`, then
`eliminateDeadCode`, then possibly `insertSpills`), a variable fixed to a machine register is in
no live-out set, and in no live-in set except the entry block's.

* Every block `buildXTL` builds from an RTL instruction defines each machine-register variable
  it reads before reading it: the reads are of the moves' and parallel moves' destinations, or of
  the results of the instruction itself (`makeBlock_closed`). What else it reads is a range
  variable, which is not fixed. So `foldr liveBefore` maps sets without machine-register
  variables to such sets (`BClosed`).
* Removing machine-register variables from every boundary set except the entry's live-in gives a
  post-fixpoint, because the entry block has no predecessors. So the least liveness has none
  (`buildXTL_machine_dead`, via `analyzeLiveness_least`).
* An original variable live in a later round was live in the first liveness; this is
  `SpillLiveness.trace_live_original`'s argument, stated for every round (`round_live_original`).
  Spill rounds add only unfixed variables.
-/

namespace CompCert4Lean.Allocator.Complete.BoundaryRegisters

open CompCert4Lean.Allocator.Complete LivenessSound SpillLiveness SlotSeparation XTLFixed SlotBuild
open Common.AST Backend Backend.Locations X86.Machregs

/-! ## Reads and kills of code -/

/-- A variable a code segment makes live is live after it and killed by none of its
instructions, or read by one of them. -/
theorem foldr_upper (g : XFunction) : ∀ (c : List XInstruction) (S : IndexSet) (x : Nat),
    x ∈ c.foldr (liveBefore g) S → (x ∈ S ∧ ∀ i ∈ c, ¬ LKill i x) ∨ ∃ i ∈ c, LUse i x
  | [], _, _, h => .inl ⟨h, by simp⟩
  | i :: c, T, x, h => by
      rcases liveBefore_upper g i _ x h with ⟨h, hk⟩ | hu
      · rcases foldr_upper g c T x h with ⟨h, hk'⟩ | ⟨j, hj, hu⟩
        · exact .inl ⟨h, fun j hj => by
            rcases List.mem_cons.1 hj with rfl | hj
            · exact hk
            · exact hk' j hj⟩
        · exact .inr ⟨j, List.mem_cons_of_mem _ hj, hu⟩
      · exact .inr ⟨i, List.mem_cons_self, hu⟩

/-- `c` makes live only what is live after it or satisfies `G`. -/
def BClosed (G : Nat → Prop) (c : List XInstruction) : Prop :=
  ∀ (g : XFunction) (S : IndexSet) (x : Nat), x ∈ c.foldr (liveBefore g) S → x ∈ S ∨ G x

/-- A code segment `c1 ++ ins :: c2` is closed if `c1` reads only `G`, `ins` reads `G` or what `c1`
kills, and `c2` reads `G` or what `ins` or `c1` kills. -/
theorem bclosed_shape {G : Nat → Prop} {c1 c2 : List XInstruction} {ins : XInstruction}
    (h1 : ∀ i ∈ c1, ∀ x, LUse i x → G x)
    (hI : ∀ x, LUse ins x → G x ∨ ∃ i ∈ c1, LKill i x)
    (h2 : ∀ i ∈ c2, ∀ x, LUse i x → G x ∨ LKill ins x ∨ ∃ j ∈ c1, LKill j x) :
    BClosed G (c1 ++ ins :: c2) := by
  intro g S x hx
  rw [List.foldr_append] at hx
  rcases foldr_upper g c1 _ x hx with ⟨hx, hk1⟩ | ⟨i, hi, hu⟩
  · rcases liveBefore_upper g ins _ x hx with ⟨hx, hki⟩ | hu
    · rcases foldr_upper g c2 S x hx with ⟨hx, _⟩ | ⟨i, hi, hu⟩
      · exact .inl hx
      · rcases h2 i hi x hu with h | h | ⟨j, hj, h⟩
        · exact .inr h
        · exact absurd h hki
        · exact absurd h (hk1 j hj)
    · rcases hI x hu with h | ⟨j, hj, h⟩
      · exact .inr h
      · exact absurd h (hk1 j hj)
  · exact .inr (h1 i hi x hu)

theorem bclosed_plain {G : Nat → Prop} {c : List XInstruction} (h : ∀ i ∈ c, ∀ x, LUse i x → G x) :
    BClosed G c := by
  intro g S x hx
  rcases foldr_upper g c S x hx with ⟨hx, _⟩ | ⟨i, hi, hu⟩
  · exact .inl hx
  · exact .inr (h i hi x hu)

/-! ## Moves -/

/-- The code a (parallel) move emits reads its sources, and kills each destination that is not
also a source. -/
def MoveCode (srcs dsts : List Nat) (c : List XInstruction) : Prop :=
  (∀ i ∈ c, ∀ x, LUse i x → x ∈ srcs) ∧ ∀ x ∈ dsts, x ∈ srcs ∨ ∃ i ∈ c, LKill i x

theorem moveCode_moveList {srcs dsts : List Nat} {c : List XInstruction}
    (h : moveList srcs dsts = .ok c) : MoveCode srcs dsts c := by
  have hok := SlotBuild.moveList_ok h
  refine ⟨fun i hi x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨s, d, rfl, hs, _⟩ := hok.2 i hi
    simp only [LUse, instructionUses, List.mem_singleton] at hx
    subst hx; exact hs
  · unfold moveList at h
    simp only [hok.1, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < srcs.length := by rw [hok.1]; exact hk
    by_cases he : srcs[k] = dsts[k]
    · exact .inl (he ▸ List.getElem_mem hk')
    · refine .inr ⟨.move srcs[k] dsts[k], ?_, rfl⟩
      refine List.mem_filterMap.2 ⟨(srcs[k], dsts[k]), ?_, by simp [he]⟩
      have : (srcs.zip dsts)[k]'(by simp; omega) = (srcs[k], dsts[k]) := by simp
      rw [← this]; exact List.getElem_mem _

theorem moveCode_par {V : Array Variable} {srcs dsts : List Nat} {c : List XInstruction}
    (h : ParShape V srcs dsts c) : MoveCode srcs dsts c := by
  rcases h with ⟨rfl, rfl⟩ | ⟨s, d, rfl, rfl, rfl⟩ | ⟨it, ft, rfl, _, _, _⟩
  · exact ⟨by simp, fun x hx => .inl hx⟩
  · refine ⟨fun i hi x hx => ?_, fun x hx => .inr ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [List.mem_singleton] at hi; subst hi
      simpa [LUse, instructionUses] using hx
    · simp only [List.mem_singleton] at hx; subst hx; rfl
  · refine ⟨fun i hi x hx => ?_, fun x hx => .inr ⟨_, List.mem_singleton_self _, hx⟩⟩
    simp only [List.mem_singleton] at hi; subst hi
    simpa [LUse, instructionUses] using hx

/-! ## The blocks `makeBlock` builds -/

/-- Unfixed variables of `V`. -/
def Unf (V : Array Variable) (x : Nat) : Prop := x < V.size ∧ fixedAt V x = none

theorem lUse_branch (s : RTL.node) (x : Nat) : ¬ LUse (.branch s) x := by
  simp [LUse, instructionUses]

theorem ht_par' (P : Prop) (srcs dsts : List Nat) :
    HT (fun _ => P) (fun c _ => P ∧ MoveCode srcs dsts c) (parallel srcs dsts) :=
  ht_mono (ht_parallel (Inv := fun _ => P) (fun _ _ h _ => h) srcs dsts) (fun _ h => h)
    fun _ _ h => ⟨h.1, moveCode_par h.2⟩

theorem ht_moves' (P : Prop) (srcs dsts : List Nat) :
    HT (fun _ => P) (fun c _ => P ∧ MoveCode srcs dsts c) (monadLift (moveList srcs dsts)) :=
  ht_lift fun _ hc _ hp => ⟨hp, moveCode_moveList hc⟩

theorem ht_true_parallel (srcs dsts : List Nat) :
    HT (fun _ => True) (fun c _ => MoveCode srcs dsts c) (parallel srcs dsts) :=
  ht_mono (ht_par' True srcs dsts) (fun _ h => h) fun _ _ h => h.2

theorem ht_true_moves (srcs dsts : List Nat) :
    HT (fun _ => True) (fun c _ => MoveCode srcs dsts c) (monadLift (moveList srcs dsts)) :=
  ht_mono (ht_moves' True srcs dsts) (fun _ h => h) fun _ _ h => h.2

theorem ht_fixedPairs' (P : Prop) (L : List (rpair loc)) :
    HT (fun _ => P) (fun _ _ => P) (fixedPairs L) :=
  ht_mono (ht_fixedPairs L (Inv := fun _ => P) (fun _ _ h _ => h)) (fun _ h => h) fun _ _ h => h.1

theorem ht_fresh' (P : Prop) (t : typ) : HT (fun _ => P) (fun _ _ => P) (fresh t) :=
  ht_mono (ht_fresh (Inv := fun _ => P) (fun _ _ h _ => h) t) (fun _ h => h) fun _ _ h => h.1

theorem lUse_builtin {e : external_function} {args : List (builtin_arg Nat)} {res : builtin_res Nat}
    {x : Nat} (h : LUse (.builtin e args res) x) : x ∈ params_of_builtin_args args := by
  cases e <;> simp_all [LUse, instructionUses]

theorem lKill_builtin {e : external_function} {args : List (builtin_arg Nat)} {res : builtin_res Nat}
    {x : Nat} (h : x ∈ params_of_builtin_res res) : LKill (.builtin e args res) x := h

/-- Each block `makeBlock` emits reads, before defining, only range variables it is given as
unfixed (`huse`). -/
theorem ht_makeBlock_closed (cfg : Config.CompilerConfig) (sg : signature) (types : RTLtyping.regenv)
    (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction) (G : Nat → Prop)
    (huse : ∀ r, info.before.contains (regKey r) = true →
      G (rangeRoot ranges.parents ((info.before[regKey r]?).getD 0))) :
    HT (fun _ => True) (fun code _ => BClosed G code) (makeBlock cfg sg types ranges info ins) := by
  unfold makeBlock
  split
  all_goals
    dsimp only
    split
    rotate_left
    · exact ht_bind (Q1 := fun _ _ => False) (ht_throw _) fun _ => ht_false
  all_goals
    rename_i hguard
    simp only [Bool.and_eq_true, List.all_eq_true] at hguard
    have hu := fun r hr => huse r (hguard.1 r hr)
    simp only [RTL.instr_uses] at hu
  case h_1.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_singleton] at hi; subst hi; exact absurd hx (lUse_branch _ _)
  case h_2.isTrue =>
    refine ht_bind (ht_true_moves _ _) fun c => ht_pure fun _ hc => bclosed_plain fun i hi x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · have := hc.1 i hi x hx
      simp only [List.mem_singleton] at this; subst this
      exact hu _ List.mem_cons_self
    · exact absurd hx (lUse_branch _ _)
  case h_4.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [LUse, instructionUses, List.mem_map] at hx
        obtain ⟨r, hr, rfl⟩ := hx; exact hu r hr
      · exact absurd hx (lUse_branch _ _)
  case h_5.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [LUse, instructionUses, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨r, hr, rfl⟩
        · exact hu _ List.mem_cons_self
        · exact hu r (List.mem_cons_of_mem _ hr)
      · exact absurd hx (lUse_branch _ _)
  case h_9.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp only [LUse, instructionUses, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx; exact hu r hr
  case h_10.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp only [LUse, instructionUses, List.mem_singleton] at hx
      subst hx; exact hu _ List.mem_cons_self
  case h_11.isTrue =>
    exact ht_pure fun _ _ => bclosed_plain fun i hi x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      simp [LUse, instructionUses] at hx
  case h_12.isTrue =>
    obtain ⟨m, hm'⟩ := resultLocation_eq sg
    rw [hm', pure_bind]
    refine ht_bind (ht_true_parallel _ _) fun c => ht_pure fun _ hc => ?_
    rw [← List.append_nil (c ++ _), List.append_assoc, List.singleton_append]
    refine bclosed_shape (fun i hi x hx => ?_) (fun x hx => ?_) (by simp)
    · have := hc.1 i hi x hx
      simp only [List.mem_singleton] at this; subst this
      exact hu _ List.mem_cons_self
    · simp only [LUse, instructionUses, List.mem_singleton] at hx
      subst hx
      rcases hc.2 _ (List.mem_singleton_self _) with h | h
      · simp only [List.mem_singleton] at h; rw [h]; exact .inl (hu _ List.mem_cons_self)
      · exact .inr h
  case h_6.isTrue =>
    rename_i sg' callee args dst succ
    obtain ⟨m, hm'⟩ := resultLocation_eq sg'
    refine ht_bind (ht_fixedPairs' True _) fun locs => ?_
    rw [hm', pure_bind]
    refine ht_bind (ht_true_parallel _ _) fun c1 => ?_
    refine ht_bind (ht_par' _ _ _) fun c2 => ht_pure fun _ h => ?_
    simp only [List.append_assoc, List.cons_append]
    refine bclosed_shape (fun i hi x hx => ?_) (fun x hx => ?_) (fun i hi x hx => ?_)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (h.1.1 i hi x hx)
      cases callee <;> simp only at hu
      · exact hu r (List.mem_cons_of_mem _ hr)
      · exact hu r hr
    · simp only [LUse, instructionUses, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases h.1.2 x hx with hx | hx
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          refine .inl ?_
          cases callee <;> simp only at hu
          · exact hu r (List.mem_cons_of_mem _ hr)
          · exact hu r hr
        · exact .inr hx
      · cases callee <;> simp only [targetUses, List.mem_singleton, List.not_mem_nil] at hx hu
        subst hx; exact .inl (hu _ List.mem_cons_self)
    · rcases (by simpa using hi : i ∈ c2 ∨ i = .branch succ) with hi | hi
      · have := h.2.1 i hi x hx
        simp only [List.mem_singleton] at this; subst this
        exact .inr (.inl (List.mem_singleton_self _))
      · subst hi; exact absurd hx (lUse_branch _ _)
  case h_7.isTrue =>
    rename_i sg' callee args
    refine ht_bind (ht_fixedPairs' True _) fun locs => ?_
    refine ht_bind (ht_true_parallel _ _) fun c1 => ht_pure fun _ h => ?_
    rw [← List.append_nil (c1 ++ _), List.append_assoc, List.singleton_append]
    refine bclosed_shape (fun i hi x hx => ?_) (fun x hx => ?_) (by simp)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (h.1 i hi x hx)
      cases callee <;> simp only at hu
      · exact hu r (List.mem_cons_of_mem _ hr)
      · exact hu r hr
    · simp only [LUse, instructionUses, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases h.2 x hx with hx | hx
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          refine .inl ?_
          cases callee <;> simp only at hu
          · exact hu r (List.mem_cons_of_mem _ hr)
          · exact hu r hr
        · exact .inr hx
      · cases callee <;> simp only [targetUses, List.mem_singleton, List.not_mem_nil] at hx hu
        subst hx; exact .inl (hu _ List.mem_cons_self)
  case h_8.isTrue =>
    rename_i e args res succ
    have hp := params_of_map_builtin_args
      (fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) args
    refine ht_bind (ht_true_moves _ _) fun c1 => ?_
    refine ht_bind (ht_moves' _ _ _) fun c2 => ht_pure fun _ h => ?_
    simp only [List.append_assoc, List.cons_append]
    have hsrc : ∀ x ∈ params_of_builtin_args (args.map (map_builtin_arg
        fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0))), G x := by
      intro x hx; rw [hp] at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact hu r hr
    refine bclosed_shape (fun i hi x hx => hsrc x (h.1.1 i hi x hx)) (fun x hx => ?_)
      (fun i hi x hx => ?_)
    · rcases h.1.2 x (lUse_builtin hx) with hx | hx
      · exact .inl (hsrc x hx)
      · exact .inr hx
    · rcases (by simpa using hi : i ∈ c2 ∨ i = .branch succ) with hi | hi
      · exact .inr (.inl (lKill_builtin (h.2.1 i hi x hx)))
      · subst hi; exact absurd hx (lUse_branch _ _)
  case h_3.isTrue =>
    rename_i op args dst succ _
    generalize operationConstraints op = oc
    obtain ⟨ac, rc⟩ := oc
    dsimp only
    have K : ∀ (aa : List Nat) (ar : Nat) (P : Prop),
        HT (fun _ => P) (fun code _ => BClosed G code) (do
          let a ← (liftM (moveList (args.map fun r =>
            rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)) aa) : BuildM _)
          let b ← (liftM (moveList [ar]
            [rangeRoot ranges.parents ((info.definitions[regKey dst]?).getD 0)]) : BuildM _)
          pure (a ++ [XInstruction.op op aa ar] ++ b ++ [XInstruction.branch succ])) := by
      intro aa ar P
      refine ht_bind (ht_moves' _ _ _) fun c1 => ?_
      refine ht_bind (ht_moves' _ _ _) fun c2 => ht_pure fun _ h => ?_
      simp only [List.append_assoc, List.cons_append]
      have hsrc : ∀ x ∈ args.map (fun r => rangeRoot ranges.parents ((info.before[regKey r]?).getD 0)),
          G x := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact hu r hr
      refine bclosed_shape (fun i hi x hx => hsrc x (h.1.2.1 i hi x hx)) (fun x hx => ?_)
        (fun i hi x hx => ?_)
      · simp only [LUse, instructionUses] at hx
        rcases h.1.2.2 x hx with hx | hx
        · exact .inl (hsrc x hx)
        · exact .inr hx
      · rcases (by simpa using hi : i ∈ c2 ∨ i = .branch succ) with hi | hi
        · have := h.2.1 i hi x hx
          simp only [List.mem_singleton] at this; subst this
          exact .inr (.inl rfl)
        · subst hi; exact absurd hx (lUse_branch _ _)
    split
    · refine ht_bind (ht_fresh' True _) fun t => ?_
      rw [pure_bind]
      exact K _ t True
    · rw [pure_bind]
      exact K _ _ True

/-! ## `buildXTL` -/

theorem unf_mono {a b : Array Variable} (he : Extends a b) {x : Nat} (h : Unf a x) : Unf b x :=
  ⟨Nat.lt_of_lt_of_le h.1 he.1, by unfold fixedAt; rw [he.2 x h.1]; exact h.2⟩

/-- `buildXTL`'s blocks are the closed blocks it builds from RTL instructions, then the entry
block, which has no predecessors. -/
theorem buildXTL_closed {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} (h : buildXTL cfg src types = .ok f) :
    ∃ (bs : Array XBlock) (E : XBlock), f.blocks = bs.push E ∧ E.predecessors = [] ∧
      f.entry = bs.size ∧ ∀ b ∈ bs.toList, BClosed (Unf f.variables) b.instructions := by
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  obtain ⟨owner, hown, -⟩ := RangeOrigins.splitLiveRanges_owned hr
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have huse : ∀ (j : Nat) (r : Registers.reg),
      ((R.entries[j]?.getD {}).before).contains (regKey r) = true →
      Unf R.variables (rangeRoot R.parents (((R.entries[j]?.getD {}).before[regKey r]?).getD 0)) := by
    intro j r hc
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc
    rw [hi, Option.getD_some]
    exact EntryBlockProof.root_unfixed hown ((hown.entries j).1 _ _ hi)
  let Inv : Array XBlock → Array Variable → Prop := fun bs _ =>
    ∀ b ∈ bs.toList, BClosed (Unf R.variables) b.instructions
  have hInv : ∀ bs, Mono (Inv bs) := fun _ _ _ h _ => h
  let Q : Array XBlock → Array Variable → Prop := fun bs _ => ∃ (bs' : Array XBlock) (E : XBlock),
    bs = bs'.push E ∧ E.predecessors = [] ∧ ∀ b ∈ bs'.toList, BClosed (Unf R.variables) b.instructions
  suffices H : BInv st ∧ Extends R.variables st.variables ∧ Q blocks st.variables by
    obtain ⟨-, hext, bs, E, hb, hE, hc⟩ := H
    refine ⟨bs, E, hb, hE, by simp [hb], fun b hbs g S x hx' => ?_⟩
    rcases hc b hbs g S x hx' with h | h
    · exact .inl h
    · exact .inr (unf_mono hext h)
  refine (?_ : HT (Inv #[]) Q _) _ (binv_init hV) (by simp [Inv]) _ _ hx
  refine ht_bind (Q1 := Inv) ?_ fun bs => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine ht_forIn' Inv _ _ _ fun i _ bs => ?_
    refine ht_bind (ht_mono (ht_frame (F := Inv bs) (ht_makeBlock_closed cfg src.fn_sig types R _ _ _
      (huse i)) (hInv bs)) (fun V h => ⟨trivial, h⟩) (fun _ _ h => h)) fun code =>
        ht_pure fun V h => fun b hb => ?_
    simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact h.2 b hb
    · exact h.1
  · split
    · refine ht_bind (ht_fixedPairs _ (hInv bs)) fun locs => ?_
      refine ht_bind (ht_parallel (Inv := fun V => Inv bs V ∧ FixedList V _ locs)
        (fun V V' h he => ⟨hInv bs V V' h.1 he, fixedList_mono he h.2⟩) _ _) fun code => ?_
      refine ht_pure fun V h => ⟨_, _, rfl, rfl, fun b hb => ?_⟩
      rcases mem_modify hb with hb | ⟨b0, hb0, rfl⟩
      · exact h.1.1 b hb
      · exact h.1.1 b0 hb0
    · exact ht_throw _

/-! ## The first liveness -/

/-- `x` is fixed to a machine register. -/
def machB (f : XFunction) (x : Nat) : Bool :=
  match fixedAt f.variables x with
  | some (.R _) => true
  | _ => false

def dropM (f : XFunction) (S : IndexSet) : IndexSet := setOfList (S.toList.filter fun x => !machB f x)

theorem mem_dropM {f : XFunction} {S : IndexSet} {x : Nat} :
    x ∈ dropM f S ↔ x ∈ S ∧ machB f x = false := by
  simp [dropM, mem_setOfList, Std.TreeSet.mem_toList]

theorem getD_map_dropM (f : XFunction) (a : Array IndexSet) (i : Nat) (x : Nat) :
    x ∈ (a.map (dropM f))[i]?.getD {} ↔ x ∈ a[i]?.getD {} ∧ machB f x = false := by
  rw [Array.getElem?_map]
  cases a[i]? with
  | none => simp
  | some S => simpa using mem_dropM

theorem getD_mapIdx_dropM (f : XFunction) (a : Array IndexSet) (e i : Nat) (x : Nat) :
    x ∈ (a.mapIdx fun k S => if k = e then S else dropM f S)[i]?.getD {} ↔
      x ∈ a[i]?.getD {} ∧ (i ≠ e → machB f x = false) := by
  rw [Array.getElem?_mapIdx]
  cases a[i]? with
  | none => simp
  | some S =>
      by_cases hi : i = e
      · simp [hi]
      · simpa [hi] using mem_dropM

theorem machB_unf {f : XFunction} {x : Nat} (h : Unf f.variables x) : machB f x = false := by
  unfold machB; rw [h.2]

/-- **The first round.** In `buildXTL`'s output, a machine-register variable is live at no block
end, and at no block start but the entry's. -/
theorem buildXTL_machine_dead {cfg : Config.CompilerConfig} {src : RTL.function}
    {types : RTLtyping.regenv} {f : XFunction} {L : Liveness} (h : buildXTL cfg src types = .ok f)
    (hpred : PredWF f) (hL : analyzeLiveness f = .ok L) {x : Nat} (hx : machB f x = true) (j : Nat) :
    x ∉ L.after[j]?.getD {} ∧ (j ≠ f.entry → x ∉ L.before[j]?.getD {}) := by
  obtain ⟨bs, E, hbs, hE, hentry, hcl⟩ := buildXTL_closed h
  have hpost := analyzeLiveness_post f hpred L hL
  let P : Liveness := ⟨L.before.mapIdx (fun k S => if k = f.entry then S else dropM f S),
    L.after.map (dropM f)⟩
  have hP : PostFixpoint f P := by
    intro k b hb
    obtain ⟨h1, h2⟩ := hpost k b hb
    refine ⟨fun s hs y hy => ?_, fun y hy => ?_⟩
    · rw [getD_mapIdx_dropM] at hy
      rw [getD_map_dropM]
      refine ⟨h1 s hs y hy.1, hy.2 fun he => ?_⟩
      rw [he] at hs
      have hEb : f.blocks[f.entry]? = some E := by rw [hbs, hentry]; simp
      have := hpred k b hb _ hs E hEb
      rw [hE] at this; cases this
    · rw [getD_mapIdx_dropM]
      have hsub : Sub (P.after[k]?.getD {}) (L.after[k]?.getD {}) :=
        fun z hz => ((getD_map_dropM f _ _ z).1 hz).1
      refine ⟨h2 y (foldr_liveBefore_mono f _ hsub y hy), fun hk => ?_⟩
      have hk' : k < bs.size := by
        have := (Array.getElem?_eq_some_iff.1 hb).1
        rw [hbs, Array.size_push] at this
        omega
      have hbk : bs[k]? = some b := by
        rw [hbs, Array.getElem?_push] at hb; simpa [show k ≠ bs.size by omega] using hb
      rcases hcl b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hbk)) f _ y hy with hy | hy
      · exact ((getD_map_dropM f _ _ y).1 hy).2
      · exact machB_unf hy
  have hb := analyzeLiveness_least hL hP j
  refine ⟨fun hm => ?_, fun hj hm => ?_⟩
  · have := ((getD_map_dropM f _ _ x).1 (hb.2 x hm)).2
    rw [hx] at this; cases this
  · have := ((getD_mapIdx_dropM f _ _ _ x).1 (hb.1 x hm)).2 hj
    rw [hx] at this; cases this

/-! ## Every round -/

section Rounds
open BudgetAnnotation TraceConflicts

variable {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
  {initial : XFunction} {L0 : Liveness} {F : XFunction} {L : Liveness}

/-- A round's function: dead-code elimination of the built XTL, possibly followed by a spill
round. -/
def RoundFn (initial : XFunction) (L0 : Liveness) (F : XFunction) : Prop :=
  F = (eliminateDeadCode initial L0).1 ∨
    ∃ sp rd n, insertSpills (eliminateDeadCode initial L0).1 sp rd = .ok (F, n)

/-- **Original variables live in a round were live in the first round.** The argument of
`SpillLiveness.trace_live_original`, for every round. -/
theorem round_live_original (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hF : RoundFn initial L0 F) (hL : analyzeLiveness F = .ok L)
    (i x : Nat) (hx : x < initial.variables.size) :
    (x ∈ L.before[i]?.getD {} → x ∈ L0.before[i]?.getD {}) ∧
      (x ∈ L.after[i]?.getD {} → x ∈ L0.after[i]?.getD {}) := by
  have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
  obtain ⟨hwf1, hno1, hvars1, -⟩ := eliminateDeadCode_wf initial L0 hwf0 hno0
  have hpost0 := analyzeLiveness_post _ hpred0 _ hL0
  have hcfg : SameCFG F.blocks initial.blocks := by
    rcases hF with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact sameCFG_eliminateDeadCode _ _
    · exact (sameCFG_insertSpills _ _ _ _ _ hs).trans (sameCFG_eliminateDeadCode _ _)
  have hwfg : XWellFormed F := by
    rcases hF with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact hwf1
    · exact (Outcome.of_ok (insertSpills_spec _ sp rd hwf1 hno1) hs).1
  have hseg : BlocksSeg (eliminateDeadCode initial L0).1 F.blocks ∧
      initial.variables.size ≤ F.variables.size := by
    rcases hF with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact ⟨fun j b hb => ⟨b, hb, Segs.refl _ _⟩, by rw [hvars1]; exact Nat.le_refl _⟩
    · refine ⟨insertSpills_segs hs, ?_⟩
      have := (insertSpills_ext hs).1
      rw [hvars1] at this; exact this
  obtain ⟨hseg, hVN⟩ := hseg
  have hbnd0 : ∀ j y, y ∈ L0.after[j]?.getD {} → y < initial.variables.size :=
    fun j y hy => universe_lt hwf0 ((analyzeLiveness_bound hL0).2 j y hy)
  let P := padded L0 F.blocks.size initial.variables.size F.variables.size
  have hP : PostFixpoint F P := by
    intro j b hb
    obtain ⟨b0', hb0', hsegb⟩ := hseg j b hb
    rw [eliminateDeadCode_blocks] at hb0'
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.1 hb0'
    have hj : j < F.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
    have hsucc : b.successors = b0.successors := by
      have := hcfg j
      rw [hb, hb0] at this
      simp only [Option.map_some, Option.some.injEq, blockShape, Prod.mk.injEq] at this
      exact this.2.1
    obtain ⟨hedge0, hbody0⟩ := hpost0 j b0 hb0
    refine ⟨fun s hs y hy => ?_, fun y hy => ?_⟩
    · rw [padded_before] at hy
      rw [padded_after]
      refine ⟨hj, hy.2.imp (fun hy => hedge0 s (hsucc ▸ hs) y hy) id⟩
    · rw [padded_before]
      refine ⟨hj, ?_⟩
      by_cases hyV : y < initial.variables.size
      · have hmem : b0 ∈ initial.blocks.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb0
        have hins : ∀ k ∈ b0.instructions, ParmoveWF k ∧ isSpillCode k = false := fun k hk =>
          ⟨parmoveWF_of_wf ((hwf0.2 b0 hmem).2 k hk), hno0 b0 hmem k hk⟩
        refine .inl (hbody0 y (block_lo initial F _ b0.instructions _ b.instructions _
          hins (by rw [hvars1] at hsegb; exact hsegb) (fun z hz hzV => ?_) y hy hyV))
        rw [padded_after] at hz
        exact hz.2.elim id fun h => absurd hzV (by omega)
      · have hbm : b ∈ F.blocks.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb
        have hb := foldr_bnd F b.instructions (fun k hk => (hwfg.2 b hbm).2 k hk)
          (S := P.after[j]?.getD {}) (fun z hz => by
            rw [padded_after] at hz
            rcases hz.2 with hz | hz
            · exact Nat.lt_of_lt_of_le (hbnd0 j z hz) hVN
            · exact hz.2)
        exact .inr ⟨by omega, hb y hy⟩
  have hbelow := SlotSeparation.analyzeLiveness_least hL hP i
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have := (padded_before).1 (hbelow.1 x hy)
    exact this.2.elim id fun h => absurd hx (by omega)
  · have := (padded_after).1 (hbelow.2 x hy)
    exact this.2.elim id fun h => absurd hx (by omega)

/-- **Machine-register variables are dead at block boundaries, in every round.** A variable fixed
to a machine register is live at no block end, and at no block start but the entry's. -/
theorem round_machine_dead (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) (hL0 : analyzeLiveness initial = .ok L0)
    (hF : RoundFn initial L0 F) (hL : analyzeLiveness F = .ok L)
    {x : Nat} {r : mreg} (hx : (variableInfo F x).fixed = some (.R r)) (j : Nat) :
    x ∉ L.after[j]?.getD {} ∧ (j ≠ F.entry → x ∉ L.before[j]?.getD {}) := by
  have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
  obtain ⟨-, -, hvars1, hentry1, -⟩ := eliminateDeadCode_wf initial L0 hwf0 hno0
  rw [SlotShape.fixed_eq_fixedAt] at hx
  obtain ⟨bs, E, hbs, -, hentry0, -⟩ := buildXTL_closed hinit
  -- The variable is an original one, with the same fixed location.
  have hext : Ext initial.variables F.variables ∧ F.entry = initial.entry := by
    rcases hF with e | ⟨sp, rd, n, hs⟩
    · rw [e, hvars1, hentry1]; exact ⟨Ext.refl _, rfl⟩
    · have hB : ∃ B, (eliminateDeadCode initial L0).1.blocks[(eliminateDeadCode initial L0).1.entry]? =
          some B := by
        rw [hentry1, eliminateDeadCode_blocks, hentry0, hbs]
        exact ⟨_, by simp; rfl⟩
      obtain ⟨B, hB⟩ := hB
      have := insertSpills_ext hs
      rw [hvars1] at this
      exact ⟨this, by rw [(EntryBlockProof.insertSpills_entry hB hs).1, hentry1]⟩
  obtain ⟨⟨-, hsame, hfresh⟩, hent⟩ := hext
  have hxV : x < initial.variables.size := by
    refine Decidable.byContradiction fun hge => ?_
    unfold fixedAt at hx
    cases hv : F.variables[x]? with
    | none => rw [hv] at hx; cases hx
    | some v =>
        rw [hv] at hx
        have := hfresh x v (by omega) hv
        simp only [Option.bind_some] at hx
        rw [this] at hx; cases hx
  have hx0 : machB initial x = true := by
    unfold machB fixedAt
    unfold fixedAt at hx
    rw [← hsame x hxV, hx]
  have hdead := buildXTL_machine_dead hinit hpred0 hL0 hx0 j
  have hlive := round_live_original htypes hinit hL0 hF hL j x hxV
  refine ⟨fun h => hdead.1 (hlive.2 h), fun hj h => hdead.2 (by rw [← hent]; exact hj) (hlive.1 h)⟩

end Rounds

open BudgetAnnotation TraceConflicts in
/-- The final round of a trace is a round. -/
theorem trace_machine_dead {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t)
    {x : Nat} {r : mreg} (hx : (variableInfo t.function x).fixed = some (.R r)) (j : Nat) :
    x ∉ t.liveness.after[j]?.getD {} ∧ (j ≠ t.function.entry → x ∉ t.liveness.before[j]?.getD {}) := by
  obtain ⟨types, htypes, hinit, hL0, -⟩ := SpillLiveness.trace_initial h
  have hfin := trace_final h
  exact round_machine_dead htypes hinit hL0 hfin.1 hfin.2.1 hx j

end CompCert4Lean.Allocator.Complete.BoundaryRegisters
