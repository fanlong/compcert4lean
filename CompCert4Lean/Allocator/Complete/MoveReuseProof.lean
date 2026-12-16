import CompCert4Lean.Allocator.Complete.StartChainsProof

set_option autoImplicit false

/-!
# Reused reload temporaries of spill-only moves (`MoveReuse`)

A non-entry block of the final round whose RTL instruction is a move `dst := src` and whose code
is the single spill `spill T d` (then the branch) stores a temporary `T` it did not write: the
reload of `src` was a reused equation temporary, or `src`'s root itself. Either way `T` holds
`src`'s key in the annotation at the start of the block (`moveReuse`).
-/

namespace CompCert4Lean.Allocator.Complete.MoveReuseProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation SpillReuse FilteredReuse StartCurrent
open CompCert4Lean.Allocator.Complete.OperandChains StartChainsProof
open CompCert4Lean.Allocator.Complete.EntryBlockProof CompCert4Lean.Allocator.Complete.EntryLiveRoots

/-- **Spill-only moves (statement).** -/
def MoveReuse (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ (src dst : reg) (s : RTL.node),
      PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s) →
    ∀ (T d : Nat) (n : RTL.node), b.instructions = [.spill T d, .branch n] →
      regKey src ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) T

theorem makeBlock_omove {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {src dst : reg} {n : RTL.node}
    {st st' : BuildState} {code : List XInstruction}
    (h : (makeBlock cfg sg types R info (.Iop .Omove [src] dst n)).run st = .ok (code, st')) :
    ∀ y ∈ code, y = .branch n ∨ ∃ d, y = .move (useV R info src) d := by
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  obtain ⟨M, st1, h1, h2⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h2
  cases hm : moveList [rangeRoot R.parents (info.before[regKey src]?.getD 0)]
      [rangeRoot R.parents (info.definitions[regKey dst]?.getD 0)] with
  | error e =>
      rw [hm] at h1
      simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind, Except.bind] at h1
  | ok M' =>
      rw [hm] at h1
      simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind, Except.bind, pure, Except.pure] at h1
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨-, rfl⟩ := ElimOperandsProof.moveList_eq hm
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · simp only [ElimOperandsProof.movesOf, List.zip_cons_cons, List.zip_nil_right,
          List.filterMap_cons, List.filterMap_nil] at hy
        by_cases he : rangeRoot R.parents (info.before[regKey src]?.getD 0) =
            rangeRoot R.parents (info.definitions[regKey dst]?.getD 0)
        · simp [he] at hy
        · simp [he] at hy
          exact .inr ⟨_, hy⟩
      · simp only [List.mem_singleton] at hy; exact .inl hy

/-- Dead-code elimination of moves and branches keeps a subset of them. -/
theorem elim_moves_sub (f : XFunction) : ∀ (l : List XInstruction) (A : IndexSet),
    (∀ z ∈ l, (∃ n, z = .branch n) ∨ ∃ a d, z = .move a d) →
    ∀ y ∈ LivenessSound.eliminateBlock f l A, y ∈ l
  | [], _, _, y, hy => by simp [LivenessSound.eliminateBlock] at hy
  | z :: l, A, hl, y, hy => by
      rw [SlotShape.eliminateBlock_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases hl z List.mem_cons_self with ⟨n, rfl⟩ | ⟨a, d, rfl⟩
        · simp only [eliminateInstruction, List.mem_singleton] at hy; subst hy; simp
        · simp only [eliminateInstruction] at hy
          split at hy
          · simp only [List.mem_singleton] at hy; subst hy; simp
          · cases hy
      · exact List.mem_cons_of_mem _
          (elim_moves_sub f l A (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy)

/-- The code a spill round makes of moves from `u` and branches is a lone spill of `T` only if
the first instruction is a move from `u` whose reload is `u` itself or a reused equation. -/
theorem spill_first {spilled : IndexSet} {maxAge : Nat} {b : Bool} {u T d : Nat} {m : RTL.node} :
    ∀ (l : List XInstruction) (s0 s1 : SpillState),
      (∀ z ∈ l, (∃ n, z = .branch n) ∨ ∃ d', z = .move u d') →
      (l.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1) → s0.code = #[] →
      s1.code.toList = [.spill T d, .branch m] →
      ∃ d' rest, l = .move u d' :: rest ∧
        (T = u ∨ ∃ e ∈ s0.equations, e.value = u ∧ e.temporary = T)
  | [], s0, s1, _, h, hc, hcode => by
      obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure h
      rw [hc] at hcode; cases hcode
  | y :: rest, s0, s1, hl, h, hc, hcode => by
      obtain ⟨_, s, h1, h2⟩ := OperandChainsProof.run_bind (show
        (spillStep spilled maxAge b y >>= fun _ =>
          rest.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1) from h)
      obtain ⟨o, ho⟩ := ext_forM (ext_spillStep spilled maxAge b) rest s () s1 h2
      rw [hcode] at ho
      obtain ⟨s', h1', rfl⟩ := SpillStep.spillStep_run h1
      clear h1 h2
      simp only [SpillStep.clearIf_code] at ho
      have hc' : (SpillStep.clearIf b s0).code = #[] := by simpa using hc
      have hmem : ∀ e, e ∈ (SpillStep.clearIf b s0).equations → e ∈ s0.equations :=
        fun e he => SpillStep.mem_clearIf he
      generalize SpillStep.clearIf b s0 = t0 at h1' hc' hmem
      clear hc
      have h1 := h1'
      clear h1'
      unfold spillInstruction at h1
      obtain ⟨_, st, ht, h1⟩ := OperandChainsProof.run_bind h1
      have hst := OperandChainsProof.run_modify ht
      subst hst
      rcases hl y List.mem_cons_self with ⟨n, rfl⟩ | ⟨d', rfl⟩
      · have := OperandChainsProof.run_emit h1
        subst this
        simp [hc'] at ho
      · dsimp only at h1
        split at h1
        · -- a move into a machine register outside AX, CX and DX is emitted as a move
          obtain ⟨_, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_modify h3; subst this
          obtain ⟨_, s3, h4, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_emit h4; subst this
          have := OperandChainsProof.run_modify h1; subst this
          simp [hc'] at ho
        split at h1
        · obtain ⟨r, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
          obtain ⟨_, s3, h4, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_emit h4; subst this
          obtain ⟨_, s4, h5, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_kill h5; subst this
          have := OperandChainsProof.run_remember h1; subst this
          refine ⟨d', rest, rfl, ?_⟩
          rcases OperandChainsProof.run_reload h3 with ⟨rfl, rfl⟩ | ⟨e, he, hev, hr, hc2, -⟩ |
              ⟨info, -, -, hc2, -⟩
          · simp [hc'] at ho
            exact .inl ho.1.1
          · rw [hc2] at ho
            simp [hc'] at ho
            obtain ⟨e', he', h1', h2'⟩ := ShapeWebsProof.mem_trim _ _ _ he
            exact .inr ⟨e', hmem e' he', h1'.trans hev, h2'.trans (hr.symm.trans ho.1.1.symm)⟩
          · rw [hc2] at ho
            simp [hc'] at ho
        · obtain ⟨_, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_emit h3; subst this
          have := OperandChainsProof.run_kill h1; subst this
          simp [hc'] at ho

open ElimOperandsProof LivenessSound in
/-- The dead-code-eliminated block of an RTL move moves only from the source's root. -/
theorem x1_omove {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t)
    {i : Nat} {b : XBlock} (hb : (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = some b)
    (hi : i ≠ t.initial.entry) {src dst : reg} {s : RTL.node}
    (hget : PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s)) :
    ∀ z ∈ b.instructions, (∃ n, z = .branch n) ∨ ∃ d, z = .move (useRoot t i src) d := by
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := ShapeWebsProof.trace_parts ht
  obtain ⟨R, P', I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  have hDb := eliminateDeadCode_blocks t.initial t.initialLiveness i
  rw [hDb] at hb
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      b = eliminatedBlock t.initial t.initialLiveness i bX := by
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hb; cases hb
    | some bX => rw [hX'] at hb; cases hb; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hentry] at hi
    omega
  obtain ⟨bX', tk, code, tk', hbX', hsrcX, hinsX, -, hBI, hpre1, hmk, -⟩ := hblk i hk
  rw [hbX] at hbX'; cases hbX'
  have hins : RTL.Iop .Omove [src] dst s = I[i].2 := by
    obtain ⟨_, hI, -⟩ := splitLiveRanges_unfold hsplit
    have hmem : I[i] ∈ Lib.Maps.PTree.elements f.fn_code := by
      have h2 : I.toList = Lib.Maps.PTree.elements f.fn_code := by rw [hI]
      rw [← h2]
      exact Array.getElem_mem_toList hk
    have := Lib.Maps.PTree.elements_complete_proof _ _ _ hmem
    simp only [List.get_eq_getElem, Array.getElem_toList] at this
    simp only [eliminatedBlock] at hget
    rw [hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  rw [← hins] at hmk
  have hc := makeBlock_omove hmk
  intro z hz
  simp only [eliminatedBlock] at hz
  rw [hinsX] at hz
  rcases hc z (elim_moves_sub t.initial code _ (fun z hz' => (hc z hz').imp
    (fun h => ⟨_, h⟩) fun ⟨d, h⟩ => ⟨_, d, h⟩) z hz) with h | ⟨d, h⟩
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨d, h⟩

/-- **`MoveReuse`, premise-free.** -/
theorem moveReuse (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    MoveReuse cfg context f := by
  intro t origin ht ho i b hb hi src dst s hget T d n hcode
  obtain ⟨types0, htypes0, hinit0, -, -⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes0
  obtain ⟨hwf0, hno0, -, -, -⟩ := Outcome.of_ok (buildXTL_spec cfg f types0 hwt) hinit0
  obtain ⟨-, hno1, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  obtain ⟨hroot, hfin⟩ := trace_reuseF defsAppear ht ho
  rcases hfin with he | ⟨sp, rd, nn, hs, hall⟩
  · rw [he] at hb
    have := hno1 b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) _
      (by rw [hcode]; exact List.mem_cons_self)
    cases this
  obtain ⟨b0, s0, s1, hb0, hc0, hS0, hrun, hins', hR⟩ := hall i b hb
  have hrel := ShapeMatching.insertSpills_rel _ _ _ hs
  have hent2 : t.function.entry = (eliminateDeadCode t.initial t.initialLiveness).1.entry :=
    hrel.entry
  obtain ⟨b'', hb'', hsrcb, -⟩ := hrel.block i b0 hb0
  rw [hb] at hb''; cases hb''
  have hi1 : i ≠ t.initial.entry := by
    rw [show t.initial.entry = (eliminateDeadCode t.initial t.initialLiveness).1.entry from rfl,
      ← hent2]; exact hi
  have hget0 : PTree.get b0.source f.fn_code = some (.Iop .Omove [src] dst s) := by
    rw [← hsrcb]; exact hget
  have hl := x1_omove ht hb0 hi1 hget0
  obtain ⟨d', rest, hb0i, hT⟩ := spill_first _ s0 s1 hl hrun hc0 (by rw [← hins']; exact hcode)
  obtain ⟨hlab, hcur⟩ := current_useRoot ht ho hb0 hi1 hget0 (r := src)
    (by simp [RTL.instr_uses]) (P := []) (x := .move (useRoot t i src) d') (v := useRoot t i src)
    (by rw [hb0i]; rfl) (by simp) (by simp [SpillLiveness.LUse, instructionUses]) rfl
  rcases hT with rfl | ⟨e, he, hev, het⟩
  · exact mem_holdsOf (by rw [hlab]; simp) _
  · obtain ⟨hN, -, hok⟩ := hR e he
    rw [← het, SpillReuse.holdsOf_nonroot (hroot _ hN)]
    exact hok (hev ▸ hcur) _ (by rw [hev, hlab]; simp)

end CompCert4Lean.Allocator.Complete.MoveReuseProof
