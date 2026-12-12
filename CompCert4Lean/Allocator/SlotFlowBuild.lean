import CompCert4Lean.Allocator.KeyTypesMovesProof
import CompCert4Lean.Allocator.KeyFinishProof

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# The shape of a block `makeBlock` builds, for value types

`makeBlock_bshape`: a block is a run of argument moves and parallel moves from unfixed variables,
and instructions defining nothing, then (for an RTL instruction with a result) the core, the move
of its destination into the result's root, and the branch. The core's destination is a machine
register or an unfixed variable of the result's type.
-/

namespace CompCert4Lean.Allocator.SlotFlowBuild

open CompCert4Lean.Allocator CompCert4Lean.Allocator.AsmgenReady CompCert4Lean.Allocator.AsmgenXC
open CompCert4Lean.Allocator.AsmgenBuild
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift run_fixedPairs)
open CompCert4Lean.Allocator.XTLFixed (BInv)
open CompCert4Lean.Allocator.KeyTypesMovesProof (MR)
open KeyTypesProof ShapeKeys BudgetAnnotation KeyFinish

/-- An instruction reading no flows and defining nothing. -/
def PlainX (y : XInstruction) : Prop :=
  keyDest y = none ∧ (∀ w, flowSrc y w = w) ∧ xtlDefs y = []

/-- A move or parallel move from unfixed variables, or a plain instruction. -/
def SrcOK (V : Array Variable) (y : XInstruction) : Prop :=
  (∃ a d t, y = .move a d ∧ Un V a t) ∨
    (∃ ss ds it ft, y = .parmove ss ds it ft ∧ ∀ a ∈ ss, ∃ t, Un V a t) ∨ PlainX y

theorem SrcOK.mono {V V' : Array Variable} {y : XInstruction} (h : SrcOK V y)
    (hV : Prefix V V') : SrcOK V' y := by
  rcases h with ⟨a, d, t, rfl, hu⟩ | ⟨ss, ds, it, ft, rfl, hu⟩ | h
  · exact .inl ⟨a, d, t, rfl, hu.mono hV⟩
  · exact .inr (.inl ⟨ss, ds, it, ft, rfl, fun a ha =>
      let ⟨t, ht⟩ := hu a ha; ⟨t, ht.mono hV⟩⟩)
  · exact .inr (.inr h)

/-- The block shape: sources, then the core with its result move. -/
def BShape (V : Array Variable) (types : RTLtyping.regenv) (ins : RTL.instruction)
    (code : List XInstruction) : Prop :=
  ∃ A T, code = A ++ T ∧ (∀ y ∈ A, SrcOK V y) ∧
    (T = [] ∨ ∃ dst x0 a0 v n, KeyTraceProof.resKey ins = some dst ∧ coreDest x0 = some a0 ∧
      (MR V a0 ∨ Un V a0 (types dst)) ∧ Un V v (types dst) ∧
      T = x0 :: ((if a0 = v then [] else [.move a0 v]) ++ [.branch n]))

theorem moves_src {V : Array Variable} {S D : List Nat} {c : List XInstruction}
    (h : moveList S D = .ok c) (hS : ∀ a ∈ S, ∃ t, Un V a t) : ∀ y ∈ c, SrcOK V y := by
  intro y hy
  obtain ⟨i, x, d, hx, -, -, rfl⟩ := KeyFinishProof.moveList_get h y hy
  obtain ⟨t, ht⟩ := hS x (List.mem_of_getElem? hx)
  exact .inl ⟨x, d, t, rfl, ht⟩

theorem parallel_src {V : Array Variable} {S D : List Nat} {s s' : BuildState}
    {c : List XInstruction} (h : (parallel S D).run s = .ok (c, s'))
    (hS : ∀ a ∈ S, ∃ t, Un V a t) : ∀ y ∈ c, SrcOK V y := by
  obtain ⟨-, -, hsh⟩ := EntryBlockProof.run_parallel S D h
  rcases hsh with ⟨-, rfl⟩ | ⟨x, d, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · intro y hy; cases hy
  · intro y hy
    split at hy
    · cases hy
    · simp only [List.mem_singleton] at hy; subst hy
      obtain ⟨t, ht⟩ := hS x (by simp)
      exact .inl ⟨x, d, t, rfl, ht⟩
  · intro y hy
    simp only [List.mem_singleton] at hy; subst hy
    exact .inr (.inl ⟨S, D, it, ft, rfl, hS⟩)

theorem plain_branch (n : RTL.node) : PlainX (.branch n) := ⟨rfl, fun _ => rfl, rfl⟩

theorem srcOK_plain {V : Array Variable} {y : XInstruction} (h : PlainX y) : SrcOK V y :=
  .inr (.inr h)

theorem srcs_mono {V V' : Array Variable} {S : List Nat} (h : ∀ a ∈ S, ∃ t, Un V a t)
    (hV : Prefix V V') : ∀ a ∈ S, ∃ t, Un V' a t :=
  fun a ha => let ⟨t, ht⟩ := h a ha; ⟨t, ht.mono hV⟩

theorem srcs_map {V : Array Variable} {args : List Registers.reg} {g : Registers.reg → Nat}
    {T : Registers.reg → typ} (h : ∀ r ∈ args, Un V (g r) (T r)) :
    ∀ a ∈ args.map g, ∃ t, Un V a t := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  exact ⟨_, h r hr⟩

theorem plain_one {V : Array Variable} {x : XInstruction} (hx : PlainX x) :
    ∀ y ∈ [x], SrcOK V y := fun y hy => by
  simp only [List.mem_singleton] at hy; subst hy; exact srcOK_plain hx

theorem bshape_core {V : Array Variable} {types : RTLtyping.regenv} {ins : RTL.instruction}
    {A c2 : List XInstruction} {x0 : XInstruction} {dst : Registers.reg} {a0 v : Nat} {n : RTL.node}
    (hA : ∀ y ∈ A, SrcOK V y) (hk : KeyTraceProof.resKey ins = some dst)
    (hc : coreDest x0 = some a0) (ha : MR V a0 ∨ Un V a0 (types dst)) (hv : Un V v (types dst))
    (hc2 : c2 = if a0 = v then [] else [.move a0 v]) :
    BShape V types ins (A ++ [x0] ++ c2 ++ [.branch n]) := by
  subst hc2; exact ⟨A, _, by simp, hA, .inr ⟨dst, x0, a0, v, n, hk, hc, ha, hv, rfl⟩⟩

/-- **The shape of a block**. -/
theorem makeBlock_bshape {cfg : CompCert4Lean.Config.CompilerConfig} {f : RTL.function}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo}
    (i : RTL.instruction) (hroots : RootsOK types R info)
    (hsr : ∀ ef args res sc, i = .Ibuiltin ef args res sc → SimpleRes res)
    {s s' : BuildState} {code : List XInstruction} (hs : BInv s)
    (hp : Prefix R.variables s.variables)
    (h : (makeBlock cfg f.fn_sig types R info i).run s = .ok (code, s')) :
    BShape s'.variables types i code := by
  have hP : Prefix s.variables s'.variables := by
    exact (XTLFixed.pres_unfold.mp (EntryBlockProof.g_makeBlock s.variables cfg f.fn_sig types R info i)
      s ⟨hs, Prefix.refl _⟩ code s' h).2
  have hmx : ∀ m, MR s'.variables (machineIndex m) :=
    fun m => KeyTypesMovesProof.mr_fx ((machine_fx hs m).mono hP)
  unfold makeBlock at h
  simp only at h
  split at h
  rotate_left
  · obtain ⟨u, s1, h1, _⟩ := run_bind h; exact (run_throw h1).elim
  rename_i hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hcu, hcd⟩ := hchk
  have U0 : ∀ r ∈ RTL.instr_uses i,
      Un s'.variables (rangeRoot R.parents ((info.before[regKey r]?).getD 0)) (types r) :=
    fun r hr => ((hroots.use r (hcu r hr)).mono hp).mono hP
  have D0 : ∀ r ∈ (RTL.instr_defs i).toList,
      Un s'.variables (rangeRoot R.parents ((info.definitions[regKey r]?).getD 0)) (types r) :=
    fun r hr => ((hroots.define r (hcd r hr)).mono hp).mono hP
  clear hcu hcd
  split at h
  case h_2 a d sc =>
    obtain ⟨c1, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨hm, rfl⟩ := run_lift h1
    refine ⟨c1 ++ [.branch sc], [], by simp, mem_two (moves_src hm ?_) (srcOK_plain (plain_branch _)),
      .inl rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨_, U0 a (by simp [RTL.instr_uses])⟩
  case h_3 op args d sc hnm =>
    have hsrc : ∀ a ∈ args.map (fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)),
        ∃ t, Un s'.variables a t :=
      srcs_map fun r hr => U0 r (by simpa [RTL.instr_uses] using hr)
    have hd0 := D0 d (by simp [RTL.instr_defs])
    generalize (args.map fun r => rangeRoot R.parents ((info.before[regKey r]?).getD 0)) = src at h hsrc
    generalize rangeRoot R.parents ((info.definitions[regKey d]?).getD 0) = dv at h hd0
    split at h
    · obtain ⟨t, s1, h1, h⟩ := run_bind h
      obtain ⟨ut, p1⟩ := fresh_un _ h1
      rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      refine bshape_core (moves_src hm1 hsrc) ?_ ?_ (.inr ut) hd0 (KeyFinishProof.moveList_one hm2)
      all_goals rfl
    · rw [pure_bind] at h
      obtain ⟨c1, s3, h3, hA⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_lift h3
      obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
      obtain ⟨hm2, rfl⟩ := run_lift h4
      obtain ⟨rfl, hs'⟩ := run_pure hB
      subst hs'
      refine bshape_core (moves_src hm1 hsrc) ?_ ?_ ?_ hd0 (KeyFinishProof.moveList_one hm2)
      · rfl
      · rfl
      cases e : (operationConstraints op).2 with
      | none => exact .inr (by simpa using hd0)
      | some m => exact .inl (by simpa using hmx m)
  case h_4 chunk addr args d sc =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hd0 := D0 d (by simp [RTL.instr_defs])
    refine bshape_core (A := []) (c2 := []) (by simp) ?_ ?_ (.inr hd0) hd0 ?_
    · rfl
    · rfl
    · simp
  case h_6 sg ros args d sc =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨-, -, -, -⟩ := run_fixedPairs _ hs h1
    obtain ⟨res, s2, h2, h⟩ := run_bind h
    obtain ⟨hs2, r, rfl, -, -⟩ := resultLocation_run h2
    subst s2
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨c2, s4, h4, h⟩ := run_bind h
    obtain ⟨rfl, hs4⟩ := run_pure h
    subst hs4
    have hd0 := D0 d (by simp [RTL.instr_defs])
    obtain ⟨-, -, hsh⟩ := EntryBlockProof.run_parallel _ _ h4
    have hc2 : c2 = if machineIndex r = rangeRoot R.parents ((info.definitions[regKey d]?).getD 0)
        then [] else [.move (machineIndex r) (rangeRoot R.parents ((info.definitions[regKey d]?).getD 0))] := by
      rcases hsh with ⟨h, -⟩ | ⟨x, y, hx, hy, rfl⟩ | ⟨h, -⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at hx hy; subst hx; subst hy; rfl
      · simp at h
    refine bshape_core (parallel_src h3 (srcs_map fun r hr => U0 r ?_)) ?_ ?_ (.inl (hmx r)) hd0 hc2
    rotate_left; · rfl
    · rfl
    cases ros <;> simp [RTL.instr_uses, hr]
  case h_7 sg ros args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, hs3⟩ := run_pure h
    subst hs3
    refine ⟨_, [], (List.append_nil _).symm,
      mem_two (parallel_src h3 (srcs_map fun r hr => U0 r ?_)) (srcOK_plain ⟨rfl, fun _ => rfl, rfl⟩),
      .inl rfl⟩
    cases ros <;> simp [RTL.instr_uses, hr]
  case h_8 ef args res sc =>
    obtain ⟨c1, s3, h3, hA⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_lift h3
    obtain ⟨c2, s4, h4, hB⟩ := run_bind hA
    obtain ⟨hm2, rfl⟩ := run_lift h4
    obtain ⟨rfl, hs'⟩ := run_pure hB
    subst hs'
    rw [params_of_map_builtin_args] at hm1
    have hA1 := moves_src hm1 (srcs_map fun r hr => U0 r (by simpa [RTL.instr_uses] using hr))
    have hsr' := hsr ef args res sc rfl
    cases res with
    | BR dst =>
        have hd0 := D0 dst (by simp [RTL.instr_defs])
        simp only [map_builtin_res] at hm2 ⊢
        cases hcs : (builtinConstraints ef).2 with
        | nil =>
            simp only [hcs, constrainBuiltinResult, params_of_builtin_res] at hm2 ⊢
            refine bshape_core hA1 ?_ ?_ (.inr hd0) hd0 (KeyFinishProof.moveList_one hm2)
            all_goals rfl
        | cons c rest =>
            cases c with
            | none =>
                simp only [hcs, constrainBuiltinResult, params_of_builtin_res, Option.map_none,
                  Option.getD_none] at hm2 ⊢
                refine bshape_core hA1 ?_ ?_ (.inr hd0) hd0 (KeyFinishProof.moveList_one hm2)
                all_goals rfl
            | some m =>
                simp only [hcs, constrainBuiltinResult, params_of_builtin_res, Option.map_some,
                  Option.getD_some] at hm2 ⊢
                refine bshape_core hA1 ?_ ?_ (.inl (hmx m)) hd0 (KeyFinishProof.moveList_one hm2)
                all_goals rfl
    | BR_none =>
        simp only [map_builtin_res, constrainBuiltinResult, params_of_builtin_res] at hm2 ⊢
        have : c2 = [] := by
          simp [moveList, pure, Except.pure, bind, Except.bind] at hm2; exact hm2
        subst this
        refine ⟨_, [], (List.append_nil _).symm, ?_, .inl rfl⟩
        intro y hy
        simp only [List.append_nil, List.mem_append, List.mem_singleton] at hy
        rcases hy with (hy | rfl) | rfl
        · exact hA1 y hy
        · exact srcOK_plain ⟨rfl, fun _ => rfl, rfl⟩
        · exact srcOK_plain (plain_branch _)
    | BR_splitlong _ _ => exact hsr'.elim
  case h_12 a =>
    obtain ⟨res, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, r, rfl, -, -⟩ := resultLocation_run h1
    obtain ⟨c, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, [], (List.append_nil _).symm,
      mem_two (parallel_src h2 ?_) (srcOK_plain ⟨rfl, fun _ => rfl, rfl⟩), .inl rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨_, U0 a (by simp [RTL.instr_uses])⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, [], (List.append_nil _).symm, ?_, .inl rfl⟩
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    first
      | (subst hy; exact srcOK_plain ⟨rfl, fun _ => rfl, rfl⟩)
      | (rcases hy with rfl | rfl <;> exact srcOK_plain ⟨rfl, fun _ => rfl, rfl⟩)

end CompCert4Lean.Allocator.SlotFlowBuild
