import CompCert4Lean.Allocator.Complete.CallShapesProof
import CompCert4Lean.Allocator.Complete.CoreFactsProof

set_option autoImplicit false

/-!
# Operand counts of loads, stores and conditions in the original code

Every load, store and condition of the dead-code-eliminated XTL function has at most two
operands (`o_arity`): `makeBlock` copies an RTL load's, store's or condition's operands, which
RTL typing matches against `type_of_addressing` or `type_of_condition` (at most two entries), and
emits no other load, store or condition; dead-code elimination introduces none.
-/

namespace CompCert4Lean.Allocator.Complete.OArity

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps CompCert4Lean.X86.Op
open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Allocator.Complete.EntryBlockProof (run_pure run_bind run_throw run_lift)

/-- A load, store or condition has at most `n` operands, an operation at most `n + 2`. -/
def LenLe (n : Nat) : XInstruction → Prop
  | .load _ _ xa _ | .store _ _ xa _ | .cond _ xa _ _ => xa.length ≤ n
  | .op _ xa _ => xa.length ≤ n + 2
  | _ => True

/-- Loads, stores, conditions and operations. -/
def IsLSC : XInstruction → Prop
  | .load .. | .store .. | .cond .. | .op .. => True
  | _ => False

theorem lenLe_of_not {n : Nat} {y : XInstruction} (h : ¬ IsLSC y) : LenLe n y := by
  cases y <;> simp only [IsLSC, not_true_eq_false] at h <;> trivial

theorem moveList_nl {a b : List Nat} {code : List XInstruction} (h : moveList a b = .ok code) :
    ∀ y ∈ code, ¬ IsLSC y := by
  intro y hy
  obtain ⟨_, _, _, _, _, _, rfl⟩ := KeyFinishProof.moveList_get h y hy
  exact id

theorem parallel_nl {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) : ∀ y ∈ code, ¬ IsLSC y := by
  obtain ⟨-, -, hc⟩ := EntryBlockProof.run_parallel _ _ h
  intro y hy
  rcases hc with ⟨-, rfl⟩ | ⟨x, z, -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hy
  · split at hy <;> simp at hy; subst hy; exact id
  · simp at hy; subst hy; exact id

theorem addressing_le (a : addressing) : (type_of_addressing a).length ≤ 2 := by
  cases a <;> simp [type_of_addressing, type_of_addressing_gen]

theorem condition_le (c : condition) : (type_of_condition c).length ≤ 2 := by
  cases c <;> simp [type_of_condition]

theorem op_len (op : operation) : (type_of_operation op).1.length ≤ 4 := by
  cases op <;> simp [type_of_operation, type_of_addressing32, type_of_addressing64] <;>
    first
    | (rename_i a; cases a <;> simp [type_of_addressing_gen])
    | (rename_i c _; cases c <;> simp [type_of_condition])
    | (rename_i c; cases c <;> simp [type_of_condition])

theorem len_of_map {α β : Type} {g : α → β} {l : List α} {t : List β} (h : l.map g = t) :
    l.length = t.length := by
  rw [← h, List.length_map]

/-- **`makeBlock`** emits loads, stores and conditions with at most two operands. -/
theorem makeBlock_lenLe {cfg : Config.CompilerConfig} {f : RTL.function} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hwt : RTLtyping.wt_instr cfg f types ins)
    (h : (makeBlock cfg f.fn_sig types R info ins).run s = .ok (code, s')) :
    ∀ y ∈ code, LenLe 2 y := by
  unfold makeBlock at h
  simp only at h
  split at h
  rotate_left
  · obtain ⟨u, s1, h1, _⟩ := run_bind h; exact (run_throw h1).elim
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy; simp at hy; subst hy; trivial
  · obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hm, rfl⟩ := run_lift h1
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact lenLe_of_not (moveList_nl hm y hy)
    · trivial
  next op args d sc hnm _ =>
    have hlen : args.length ≤ 4 := by
      cases hwt with
      | wt_Iopmove r1 _ _ _ _ => exact (hnm r1 rfl rfl).elim
      | wt_Iop _ _ _ _ _ hargs _ _ => rw [len_of_map hargs]; exact op_len _
    split at h
    · obtain ⟨t, s1, h1, h⟩ := run_bind h
      rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, -⟩ := run_pure hB
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with ((hy | rfl) | hy) | rfl
      · exact lenLe_of_not (moveList_nl hm1 y hy)
      · simp only [LenLe, List.length_cons, List.length_tail, ShapeMatching.constrainRegisters_length,
          List.length_map]
        omega
      · exact lenLe_of_not (moveList_nl hm2 y hy)
      · trivial
    · rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, -⟩ := run_pure hB
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with ((hy | rfl) | hy) | rfl
      · exact lenLe_of_not (moveList_nl hm1 y hy)
      · simp only [LenLe, List.length_cons, List.length_tail, ShapeMatching.constrainRegisters_length,
          List.length_map]
        omega
      · exact lenLe_of_not (moveList_nl hm2 y hy)
      · trivial
  · obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Iload _ addr args _ _ hargs =>
        intro y hy
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · simp only [LenLe, List.length_map, len_of_map hargs]; exact addressing_le _
        · trivial
  · obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Istore _ addr args _ _ hargs =>
        intro y hy
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · simp only [LenLe, List.length_map, len_of_map hargs]; exact addressing_le _
        · trivial
  · obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq _
    rw [hm, pure_bind] at h
    obtain ⟨c2, s2, h2, h⟩ := run_bind h
    obtain ⟨c3, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | hy | rfl
    · exact lenLe_of_not (parallel_nl h2 y hy)
    · trivial
    · exact lenLe_of_not (parallel_nl h3 y hy)
    · trivial
  · obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c2, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact lenLe_of_not (parallel_nl h2 y hy)
    · trivial
  · obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := EntryLiveRoots.run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := EntryLiveRoots.run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    intro y hy
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hy
    rcases hy with hy | rfl | hy | rfl
    · exact lenLe_of_not (moveList_nl hm1 y hy)
    · trivial
    · exact lenLe_of_not (moveList_nl hm2 y hy)
    · trivial
  · obtain ⟨rfl, rfl⟩ := run_pure h
    cases hwt with
    | wt_Icond c args _ _ hargs =>
        intro y hy
        simp only [List.mem_singleton] at hy
        subst hy
        simp only [LenLe, List.length_map, len_of_map hargs]; exact condition_le _
  · obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy; simp at hy; subst hy; trivial
  · obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy; simp at hy; subst hy; trivial
  · obtain ⟨m, hm⟩ := resultLocation_eq _
    rw [hm, pure_bind] at h
    obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact lenLe_of_not (parallel_nl h1 y hy)
    · trivial

theorem elim_lenLe {n : Nat} (g : XFunction) (x : XInstruction) (A : IndexSet) (hx : LenLe n x)
    (y : XInstruction) (h : y ∈ eliminateInstruction g x A) : LenLe n y := by
  rcases CoreFactsProof.elim_kinds g x A y h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩
  · exact hx
  all_goals trivial

/-- **Operand counts of the original code.** -/
theorem o_arity {cfg : Config.CompilerConfig} {source : RTL.function} {types : RTLtyping.regenv}
    {initial : XFunction} {L0 : Liveness}
    (htypes : RTLtyping.type_function cfg source = .OK types)
    (hinit : buildXTL cfg source types = .ok initial) {j : Nat} {b : XBlock}
    (hb : (eliminateDeadCode initial L0).1.blocks[j]? = some b) :
    ∀ y ∈ b.instructions, LenLe 2 y := by
  have hwt := RTLtyping.type_function_correct cfg source _ htypes
  rw [LivenessSound.eliminateDeadCode_blocks] at hb
  cases hb0 : initial.blocks[j]? with
  | none => rw [hb0] at hb; cases hb
  | some b0 =>
    rw [hb0] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    subst hb
    have h0 : ∀ y ∈ b0.instructions, LenLe 2 y := by
      obtain ⟨R, P, I, hsplit, hsize, hblk⟩ := EntryLiveRoots.buildXTL_blocks hinit
      have hI := EntryBlockProof.splitLiveRanges_instructions hsplit
      by_cases hj : j < I.size
      · obtain ⟨b1, t, code, t', hb1, -, hcode, -, -, -, hmk, -⟩ := hblk j hj
        rw [hb0] at hb1; cases hb1
        rw [hcode]
        subst hI
        have hmem := Array.getElem_mem_toList hj
        simp only [List.toList_toArray] at hmem
        have hget := PTree.elements_complete_proof _ _ _ hmem
        exact makeBlock_lenLe (hwt.wt_instrs _ _ hget) hmk
      · obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, -, -, hlast, -, -, -, -, hcode, -⟩ :=
          EntryBlockProof.buildXTL_entry hinit
        rw [hsplit] at hs0
        simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
        obtain ⟨rfl, -, rfl⟩ := hs0
        have hjI : j = I.size := by
          have := (Array.getElem?_eq_some_iff.1 hb0).1; omega
        subst hjI
        rw [hlast] at hb0; cases hb0
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · rcases hcode with ⟨-, rfl⟩ | ⟨x, z, -, -, rfl⟩ | ⟨-, it, ft, rfl⟩
          · cases hy
          · split at hy <;> simp at hy; subst hy; trivial
          · simp at hy; subst hy; trivial
        · trivial
    intro y hy
    obtain ⟨x, hx, A, h⟩ := SpillPreserve.mem_eliminateBlock _ _ _ y hy
    exact elim_lenLe _ x A (h0 x hx) y h

end CompCert4Lean.Allocator.Complete.OArity
