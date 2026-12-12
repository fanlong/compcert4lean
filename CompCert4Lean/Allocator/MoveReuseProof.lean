import CompCert4Lean.Allocator.StartChainsProof

set_option autoImplicit false

/-!
# Reused reload temporaries of spill-only moves (`MoveReuse`)

A non-entry block of the final round whose RTL instruction is a move `dst := src` and whose code
is the single spill `spill T d` (then the branch) stores a temporary `T` it did not write: the
reload of `src` was a reused equation temporary, or `src`'s root itself. Either way `T` holds
`src`'s key in the annotation at the start of the block (`moveReuse`).
-/

namespace CompCert4Lean.Allocator.MoveReuseProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator BudgetAnnotation SpillReuse FilteredReuse StartCurrent
open CompCert4Lean.Allocator.OperandChains StartChainsProof
open CompCert4Lean.Allocator.EntryBlockProof CompCert4Lean.Allocator.EntryLiveRoots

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
theorem spill_first {spilled : IndexSet} {maxAge : Nat} {u T d : Nat} {m : RTL.node} :
    ∀ (l : List XInstruction) (s0 s1 : SpillState),
      (∀ z ∈ l, (∃ n, z = .branch n) ∨ ∃ d', z = .move u d') →
      (l.forM (spillInstruction spilled maxAge)).run s0 = .ok ((), s1) → s0.code = #[] →
      s1.code.toList = [.spill T d, .branch m] →
      ∃ d' rest, l = .move u d' :: rest ∧
        (T = u ∨ ∃ e ∈ s0.equations, e.value = u ∧ e.temporary = T)
  | [], s0, s1, _, h, hc, hcode => by
      obtain ⟨-, rfl⟩ := OperandChainsProof.run_pure h
      rw [hc] at hcode; cases hcode
  | y :: rest, s0, s1, hl, h, hc, hcode => by
      obtain ⟨_, s, h1, h2⟩ := OperandChainsProof.run_bind (show
        (spillInstruction spilled maxAge y >>= fun _ =>
          rest.forM (spillInstruction spilled maxAge)).run s0 = .ok ((), s1) from h)
      obtain ⟨o, ho⟩ := ext_forM (ext_spillInstruction spilled maxAge) rest s () s1 h2
      rw [hcode] at ho
      unfold spillInstruction at h1
      obtain ⟨_, st, ht, h1⟩ := OperandChainsProof.run_bind h1
      have hst := OperandChainsProof.run_modify ht
      subst hst
      rcases hl y List.mem_cons_self with ⟨n, rfl⟩ | ⟨d', rfl⟩
      · have := OperandChainsProof.run_emit h1
        subst this
        simp [hc] at ho
      · dsimp only at h1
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
          · simp [hc] at ho
            exact .inl ho.1.1
          · rw [hc2] at ho
            simp [hc] at ho
            obtain ⟨e', he', h1', h2'⟩ := ShapeWebsProof.mem_trim _ _ _ he
            exact .inr ⟨e', he', h1'.trans hev, h2'.trans (hr.symm.trans ho.1.1.symm)⟩
          · rw [hc2] at ho
            simp [hc] at ho
        · obtain ⟨_, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
          have := OperandChainsProof.run_emit h3; subst this
          have := OperandChainsProof.run_kill h1; subst this
          simp [hc] at ho

end CompCert4Lean.Allocator.MoveReuseProof
