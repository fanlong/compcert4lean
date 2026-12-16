import CompCert4Lean.Allocator.Complete.KeyFinishLive
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.KeyStep

set_option autoImplicit false

/-!
# Proof of `KeyFinish.KilledDead`

A machine register a core instruction destroys is dead after it, unless it is the result.

* Machine registers are fixed in the final round, so they are original variables and are not live
  after any built block (`KeyFinishLive.initial_dead`).
* A store, condition or jump table is followed only by the block's branch (`tshaped_at`).
* An operation or load is the core of its block. Dead-code elimination either drops it, and then
  the block has no core token, or keeps it. Spilling then rewrites it to a core into `d'`,
  optionally followed by the spill of `d'` (`final_def`). After that come only rewritten moves of
  the core's destination into the root (`KeyFinishLive.tail_live`).
-/

namespace CompCert4Lean.Allocator.Complete.KilledDeadProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof
  EntryLiveRoots SpillLiveness SpillShape ShapeWebsProof
open ShapeMatching KeyFinish KeyFinishLive
open CompCert4Lean.Config (CompilerConfig)

/-! ## Tokens -/

/-- A move or branch token. -/
def MB (u : Tok) : Prop := u = .mv ∨ ∃ s, u = .branch s

/-- A token a core with a destination has. -/
def CoreTok : Tok → Prop
  | .op .. | .load .. | .call _ | .builtin _ => True
  | _ => False

theorem faithful_mb {t : Tok} {o : List Tok} (h : Faithful t o) (ht : MB t) : ∀ u ∈ o, MB u := by
  rcases ht with rfl | ⟨s, rfl⟩
  · exact fun u hu => .inl (h u hu)
  · simp only [Faithful] at h
    subst h
    intro u hu
    simp only [List.mem_singleton] at hu
    exact .inr ⟨s, hu⟩

theorem pieces_mb {ts o : List Tok} (h : Pieces ts o) (hts : ∀ u ∈ ts, MB u) : ∀ u ∈ o, MB u := by
  induction h with
  | nil => simp
  | cons hf _ ih =>
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact faithful_mb hf (hts _ List.mem_cons_self) u hu
      · exact ih (fun v hv => hts v (List.mem_cons_of_mem _ hv)) u hu

theorem elim_mb (F : XFunction) (xs : List XInstruction) (L : IndexSet)
    (h : ∀ u ∈ xs.map xtok, MB u) : ∀ u ∈ (eliminateBlock F xs L).map xtok, MB u :=
  pieces_mb (eliminate_foldr_pieces F xs L) h

theorem core_not_mb {y : XInstruction} {d : Nat} (h : coreDest y = some d) : ¬ MB (xtok y) := by
  unfold coreDest at h
  split at h <;> first | (cases h; done) | simp [MB, xtok]

/-- A token that is neither a move nor a branch sits where the block grammar puts its core. -/
theorem tok_pos' {A B : List XInstruction} {y : XInstruction} {ms rest : List Tok} {T : Tok}
    (hL : (A ++ y :: B).map xtok = ms ++ T :: rest) (hms : AllMv ms)
    (hr : ∀ u ∈ rest, MB u) (hy : ¬ MB (xtok y)) : A.length = ms.length := by
  rw [List.map_append, List.map_cons] at hL
  rcases List.append_eq_append_iff.mp hL with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil => rw [List.append_nil] at h1; rw [h1, List.length_map]
    | cons u a'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact (hy (.inl (hms _ (by rw [h1, ← h2.1]; simp)))).elim
  · cases c' with
    | nil => rw [List.append_nil] at h1; rw [← h1, List.length_map]
    | cons u c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact (hy (hr (xtok y) (by rw [h2.2]; simp))).elim

theorem mb_app {ms ms' : List Tok} (hms : AllMv ms) (hms' : AllMv ms') (s : RTL.node) :
    ∀ u ∈ ms ++ ms' ++ [Tok.branch s], MB u := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton] at hu
  rcases hu with (hu | hu) | rfl
  · exact .inl (hms u hu)
  · exact .inl (hms' u hu)
  · exact .inr ⟨s, rfl⟩

theorem mb_rest {ms' : List Tok} (hms' : AllMv ms') (s : RTL.node) :
    ∀ u ∈ ms' ++ [Tok.branch s], MB u := by
  intro u hu
  simp only [List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact .inl (hms' u hu)
  · exact .inr ⟨s, rfl⟩

/-- A block's tokens are moves and branches, or moves, one core token, and moves and branches
after it; after a core token without a destination there are only branches. -/
theorem tshaped_split {ins : RTL.instruction} {toks : List Tok} (h : TShaped ins toks) :
    (∀ u ∈ toks, MB u) ∨ ∃ ms T rest, toks = ms ++ T :: rest ∧ AllMv ms ∧ (∀ u ∈ rest, MB u) ∧
      (CoreTok T ∨ ∀ u ∈ rest, ∃ s, u = .branch s) := by
  cases ins with
  | Inop s =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inl (by simpa using mb_app hms allMv_nil s)
  | Iop op args d s =>
      obtain ⟨ms, ms', hms, hms', rfl | rfl⟩ := h
      · exact .inl (mb_app hms hms' s)
      · exact .inr ⟨ms, .op op args.length, ms' ++ [.branch s], by simp, hms, mb_rest hms' s,
          .inl trivial⟩
  | Iload chunk addr args d s =>
      obtain ⟨ms, ms', hms, hms', rfl | rfl⟩ := h
      · exact .inl (mb_app hms hms' s)
      · exact .inr ⟨ms, .load chunk addr, ms' ++ [.branch s], by simp, hms, mb_rest hms' s,
          .inl trivial⟩
  | Istore chunk addr args src s =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inr ⟨ms, _, [.branch s], rfl, hms, by simpa using mb_rest allMv_nil s,
        .inr (by simp)⟩
  | Icall sg ros args d s =>
      obtain ⟨ms, ms', hms, hms', rfl⟩ := h
      exact .inr ⟨ms, .call sg, ms' ++ [.branch s], by simp, hms, mb_rest hms' s, .inl trivial⟩
  | Itailcall sg ros args =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inr ⟨ms, _, [], rfl, hms, by simp, .inr (by simp)⟩
  | Ibuiltin ef args res s =>
      obtain ⟨ms, ms', hms, hms', rfl⟩ := h
      exact .inr ⟨ms, .builtin ef, ms' ++ [.branch s], by simp, hms, mb_rest hms' s, .inl trivial⟩
  | Icond c args s1 s2 =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inr ⟨ms, _, [], rfl, hms, by simp, .inr (by simp)⟩
  | Ijumptable a tbl =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inr ⟨ms, _, [], rfl, hms, by simp, .inr (by simp)⟩
  | Ireturn a =>
      obtain ⟨ms, hms, rfl⟩ := h
      exact .inr ⟨ms, _, [], rfl, hms, by simp, .inr (by simp)⟩

/-- What comes before and after a non-move, non-branch instruction of a shaped block. -/
theorem tshaped_at {ins : RTL.instruction} {pre post : List XInstruction} {x : XInstruction}
    (h : TShaped ins ((pre ++ x :: post).map xtok)) (hx : ¬ MB (xtok x)) :
    (∀ u ∈ pre.map xtok, u = .mv) ∧ (∀ u ∈ post.map xtok, MB u) ∧
      (CoreTok (xtok x) ∨ ∀ u ∈ post.map xtok, ∃ s, u = .branch s) := by
  rcases tshaped_split h with hall | ⟨ms, T, rest, e, hms, hr, hc⟩
  · exact (hx (hall _ (by simp))).elim
  have p := tok_pos' e hms hr hx
  rw [List.map_append, List.map_cons] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [p])
  simp only [List.cons.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rw [e1]
  exact ⟨hms, hr, hc⟩

/-- Two non-move, non-branch instructions of a shaped block are the same one. -/
theorem core_unique {ins : RTL.instruction} {pre post P Q : List XInstruction} {x y : XInstruction}
    (h : TShaped ins ((pre ++ x :: post).map xtok)) (he : pre ++ x :: post = P ++ y :: Q)
    (hx : ¬ MB (xtok x)) (hy : ¬ MB (xtok y)) : x = y ∧ post = Q := by
  rcases tshaped_split h with hall | ⟨ms, T, rest, e, hms, hr, -⟩
  · exact (hx (hall _ (by simp))).elim
  have p1 := tok_pos' e hms hr hx
  have p2 := tok_pos' (he ▸ e) hms hr hy
  obtain ⟨-, hxy, hpq⟩ := split_eq he (p1.trans p2.symm)
  exact ⟨hxy, hpq⟩

/-- Only operations and loads among the RTL instructions have operation or load core tokens. -/
theorem tshaped_res {ins : RTL.instruction} {A B : List Tok} {T : Tok}
    (h : TShaped ins (A ++ T :: B)) (hT : (∃ op n, T = .op op n) ∨ ∃ c a, T = .load c a) :
    ∃ res, KeyTraceProof.resKey ins = some res := by
  have hmem : T ∈ A ++ T :: B := by simp
  cases ins with
  | Iop _ _ d _ => exact ⟨d, rfl⟩
  | Iload _ _ _ d _ => exact ⟨d, rfl⟩
  | Inop | Itailcall | Ireturn | Icond | Ijumptable | Istore =>
    obtain ⟨ms, hms, e⟩ := h
    rw [e] at hmem
    exfalso
    rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        or_false] at hmem <;> exact nomatch hms _ hmem
  | Icall | Ibuiltin =>
    obtain ⟨ms, ms', hms, hms', e⟩ := h
    rw [e] at hmem
    exfalso
    rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        false_or] at hmem <;>
      rcases hmem with hm | hm <;> first | exact nomatch hms _ hm | exact nomatch hms' _ hm

theorem foldr_branches (g : XFunction) : ∀ (post : List XInstruction) (S : IndexSet),
    (∀ u ∈ post.map xtok, ∃ s, u = .branch s) → post.foldr (liveBefore g) S = S
  | [], _, _ => rfl
  | u :: post, X, h => by
      obtain ⟨s, hs⟩ := h (xtok u) (by simp)
      rw [ShapeProof.xtok_branch hs, List.foldr_cons,
        foldr_branches g post X (fun v hv => h v (by simp [hv]))]
      rfl

/-! ## The final core of a block with a destination -/

/-- After dead-code elimination and spilling, a block built as `A0 ++ x0 :: R'` with core `x0`
into `a0` has only move and branch tokens (the core was dead), or is `P ++ y :: (S1 ++ N2)` with
`y` a core into `d'`, `S1` empty or the spill of `d'` into `a0`, and `N2` a rewriting of
the elimination of `R'`. -/
theorem final_def {V : Nat} {f0 : XFunction} {A : IndexSet} {b : XBlock} {A0 R' : List XInstruction}
    {x0 : XInstruction} {a0 : Nat} (hc : coreDest x0 = some a0)
    (hrel : b.instructions = eliminateBlock f0 (A0 ++ x0 :: R') A ∨
        ∃ (s0 s1 : SpillState) (spilled : IndexSet) (maxAge : Nat) (iso : Bool),
          Inv V NoAllow s0 ∧ s0.code = #[] ∧
          ((eliminateBlock f0 (A0 ++ x0 :: R') A).forM
            (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) :
    ((∀ u ∈ A0.map xtok ++ R'.map xtok, MB u) → ∀ u ∈ b.instructions.map xtok, MB u) ∨
    ∃ P y S1 N2 d', b.instructions = P ++ y :: (S1 ++ N2) ∧ coreDest y = some d' ∧
      ((S1 = [] ∧ d' = a0) ∨ S1 = [.spill d' a0]) ∧ Segs V (eliminateBlock f0 R' A) N2 := by
  have hE : eliminateBlock f0 (A0 ++ x0 :: R') A =
      eliminateBlock f0 A0 ((x0 :: R').foldr (liveBefore f0) A) ++
        (eliminateInstruction f0 x0 (R'.foldr (liveBefore f0) A) ++ eliminateBlock f0 R' A) := by
    rw [KeyFinishProof.elimBlock_append, KeyFinishProof.elimBlock_cons]
  rw [hE] at hrel
  rcases KeyFinishProof.elim_core f0 hc (R'.foldr (liveBefore f0) A) with ⟨he, -⟩ | ⟨x0', he, hc'⟩
  · left
    rw [he, List.nil_append] at hrel
    intro hmb
    have hL : ∀ u ∈ (eliminateBlock f0 A0 ((x0 :: R').foldr (liveBefore f0) A) ++
        eliminateBlock f0 R' A).map xtok, MB u := by
      rw [List.map_append]
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact elim_mb f0 A0 _ (fun v hv => hmb v (List.mem_append_left _ hv)) u hu
      · exact elim_mb f0 R' A (fun v hv => hmb v (List.mem_append_right _ hv)) u hu
    rcases hrel with h | ⟨s0, s1, spilled, age, iso, -, hc0, hrun, hb⟩
    · rw [h]; exact hL
    · obtain ⟨o, ho, hp⟩ := forM_spill_pieces spilled age _ _ s0 () s1 hrun
      rw [hc0] at ho
      simp only [List.nil_append] at ho
      rw [hb, ho]
      exact pieces_mb hp hL
  · right
    rw [he] at hrel
    rcases hrel with h | ⟨s0, s1, spilled, age, iso, hinv0, hc0, hrun, hb⟩
    · exact ⟨eliminateBlock f0 A0 ((x0 :: R').foldr (liveBefore f0) A), x0', [],
        eliminateBlock f0 R' A, a0, by rw [h]; simp, hc', .inl ⟨rfl, rfl⟩, Segs.refl _ _⟩
    rw [forM_append', List.singleton_append, forM_cons'] at hrun
    obtain ⟨_, sE, h1, hrest⟩ := run_bind hrun
    obtain ⟨_, sA, hx, h2⟩ := run_bind hrest
    have t1 := forM_spill_track (V := V) spilled age iso
      (eliminateBlock f0 A0 ((x0 :: R').foldr (liveBefore f0) A)) [] s0 ⟨hinv0, by simp [hc0]⟩
    rw [h1] at t1
    obtain ⟨hinv1, -⟩ := t1
    have t2 := spillStep_track (V := V) (C := sE.code.toList) spilled age iso x0' sE
      ⟨hinv1, [], by simp, GK.nil V⟩
    rw [hx] at t2
    obtain ⟨hinv2, -⟩ := t2
    have t3 := forM_spill_track (V := V) spilled age iso (eliminateBlock f0 R' A) sA.code.toList sA
      ⟨hinv2, rfl⟩
    rw [h2] at t3
    obtain ⟨-, N2, hN2, hseg⟩ := t3
    obtain ⟨-, Rr, x', d', S1, hcode, -, hx', hS, -⟩ := KeyFinishProof.step_core hc' hx
    refine ⟨sE.code.toList ++ Rr, x', S1, N2, d', by rw [hb, hN2, hcode]; simp, hx', ?_, hseg⟩
    rcases hS with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h

/-! ## The setup of a block -/

/-- The facts about a non-entry final block that the proof uses: the built code of its
instruction, its shape, its relation to the final block, and that nothing live after the built
block is fixed. -/
theorem setup {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry) {ins : RTL.instruction}
    (hget : PTree.get b.source f.fn_code = some ins) :
    ∃ types tk code tk', BInv tk ∧
      (makeBlock cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins).run tk = .ok (code, tk') ∧
      TShaped ins (code.map xtok) ∧
      (b.instructions = eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {}) ∨
        ∃ (s0 s1 : SpillState) (spilled : IndexSet) (maxAge : Nat) (iso : Bool),
          Inv t.initial.variables.size NoAllow s0 ∧ s0.code = #[] ∧
          ((eliminateBlock t.initial code (t.initialLiveness.after[i]?.getD {})).forM
            (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
          b.instructions = s1.code.toList) ∧
      ∀ y ∈ t.initialLiveness.after[i]?.getD {}, Free t y := by
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, -⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  obtain ⟨bX, hbX, hsrc, hrel⟩ := KeyFinishLive.final_block ht hb
  obtain ⟨_, -, -, -, hent⟩ := XTLEdge.trace_build ht
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hent, hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, hpost1⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hgetX : PTree.get bX.source f.fn_code = some ins := by rw [← hsrc]; exact hget
  have hshX := (buildXTL_shaped cfg f types hX).shape bX
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hbX)) ins hgetX
  have hins : ins = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    rw [hsrcX] at hgetX
    rw [hgetX] at this
    exact (Option.some.inj this)
  rw [← hins] at hmk
  have hPre : Prefix t.ranges.variables t.initial.variables := by
    have := g_makeBlock tk.variables cfg f.fn_sig types t.ranges (entryOf t.ranges i) ins
    unfold Pres at this
    exact hpre1.trans ((this tk ⟨hBI, Prefix.refl _⟩ code tk' hmk).2.trans hpost1)
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨-, -, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hX
  obtain ⟨hpost0, -, -⟩ := trace_liveness cfg context f t ht hpred0
  have hcl := cfgClosed_of_wt cfg f _ hwt
  refine ⟨types, tk, code, tk', hBI, hmk, hinsX ▸ hshX, hinsX ▸ hrel, fun y hy => ?_⟩
  exact free_of_owned ht ho hPre (initial_dead hX hsplit hL0 hpost0 hcl ho i hk y hy)

/-! ## `KilledDead` -/

theorem machine_not_free {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) (m : X86.Machregs.mreg) :
    ¬ Free t (machineIndex m) := by
  intro h
  have := ((trace_fixedV ht).2 m).2
  unfold Free at h
  rw [h] at this
  cases this

/-- **`KeyFinish.KilledDead`.** A machine register an operation, load, store, condition or jump
table destroys is dead after it, unless it is the result. -/
theorem killedDead (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    KilledDead cfg context f := by
  intro t origin ht _ i b hb hi ins hget hcov _ pre x post hx m hm hz
  rw [hx, (ShapeProof.liveAt_split).2] at hz
  have hnf := machine_not_free ht m
  have hV : machineIndex m < t.initial.variables.size :=
    Nat.lt_of_not_le fun h => hnf (free_of_fresh ht h)
  obtain ⟨types, tk, code, tk', hBI, hmk, hshX, hrel, freeA⟩ := setup ht hb hi hget
  have hshape := (ShapeProof.trace_xshaped ht).shape b (ShapeProof.mem_of_get hb) ins hget
  rw [hx] at hshape
  -- After a store, condition or jump table come only branches.
  have noCore : ¬ CoreTok (xtok x) → ¬ MB (xtok x) → False := by
    intro hnc hnmb
    obtain ⟨-, -, hc⟩ := tshaped_at hshape hnmb
    rw [foldr_branches _ post _ (hc.resolve_left hnc)] at hz
    exact hnf (freeA _ ((trace_live_original ht i _ hV).2 hz))
  -- An operation or load is the core.
  have core : ∀ d, coreDest x = some d → some (machineIndex m) = coreDest x := by
    intro d hd
    have hnmb := core_not_mb hd
    have hsh0 := hshape
    rw [List.map_append, List.map_cons] at hsh0
    obtain ⟨res, hres⟩ := tshaped_res hsh0 (by
      cases x <;> simp [coreDest] at hd <;> simp [xtok] <;> simp [destroyedBy] at hm)
    obtain ⟨A0, x0, a0, n, hcode, hc0, -, -⟩ := KeyFinishProof.makeBlock_core hBI hmk hcov hres
    rw [hcode] at hrel hshX
    obtain ⟨hpreX, hpostX, -⟩ := tshaped_at hshX (core_not_mb hc0)
    rcases final_def hc0 hrel with hall | ⟨P, y, S1, N2, d', hbi, hy, hS, hseg⟩
    · refine (hnmb (hall (fun u hu => ?_) (xtok x) (by rw [hx]; simp))).elim
      rcases List.mem_append.1 hu with hu | hu
      · exact .inl (hpreX u hu)
      · exact hpostX u hu
    obtain ⟨rfl, rfl⟩ := core_unique hshape (hx.symm.trans hbi) hnmb (core_not_mb hy)
    rw [hy]
    have hmv : MovesFrom (· = a0) (if a0 = defV t.ranges (entryOf t.ranges i) res then [] else
        [.move a0 (defV t.ranges (entryOf t.ranges i) res)]) := by
      split
      · intro y hy; cases hy
      · intro y hy
        simp only [List.mem_singleton] at hy
        exact ⟨_, _, hy, rfl⟩
    rw [List.foldr_append] at hz
    rcases hS with ⟨rfl, rfl⟩ | rfl
    · rcases tail_live ht hmv hseg hV (by simpa using hz) with h | h
      · exact (hnf (freeA _ h)).elim
      · rw [h]
    · simp only [List.foldr_cons, List.foldr_nil] at hz
      rcases liveBefore_upper _ _ _ _ hz with ⟨hz, hk⟩ | hu
      · rcases tail_live ht hmv hseg hV hz with h | h
        · exact (hnf (freeA _ h)).elim
        · exact (hk h).elim
      · simp [LUse, instructionUses] at hu
        rw [hu]
  cases x with
  | op op args d => exact core d rfl
  | load chunk addr args d => exact core d rfl
  | store => exact (noCore (by simp [CoreTok, xtok]) (by simp [MB, xtok])).elim
  | cond => exact (noCore (by simp [CoreTok, xtok]) (by simp [MB, xtok])).elim
  | jumptable => exact (noCore (by simp [CoreTok, xtok]) (by simp [MB, xtok])).elim
  | _ => simp [destroyedBy] at hm

end CompCert4Lean.Allocator.Complete.KilledDeadProof
