import CompCert4Lean.Allocator.Complete.KeyTypesMovesProof
import CompCert4Lean.Allocator.Complete.KeyFinishProof
import CompCert4Lean.Allocator.Complete.SlotFlowProof

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# The shape of a block `makeBlock` builds, for value types

`makeBlock_bshape`: a block is a run of argument moves and parallel moves from unfixed variables,
and instructions defining nothing, then (for an RTL instruction with a result) the core, the move
of its destination into the result's root, and the branch. The core's destination is a machine
register or an unfixed variable of the result's type.
-/

namespace CompCert4Lean.Allocator.Complete.SlotFlowBuild

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenXC
open CompCert4Lean.Allocator.Complete.AsmgenBuild
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift run_fixedPairs)
open CompCert4Lean.Allocator.Complete.XTLFixed (BInv)
open CompCert4Lean.Allocator.Complete.KeyTypesMovesProof (MR)
open KeyTypesProof ShapeKeys BudgetAnnotation KeyFinish

/-- An instruction reading no flows and defining nothing. -/
def PlainX (y : XInstruction) : Prop :=
  keyDest y = none ∧ (∀ w, flowSrc y w = w) ∧ xtlDefs y = [] ∧
    ∀ e a r, y = .builtin e a r → r = .BR_none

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

theorem plain_branch (n : RTL.node) : PlainX (.branch n) := ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩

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
      mem_two (parallel_src h3 (srcs_map fun r hr => U0 r ?_)) (srcOK_plain ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩),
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
        · exact srcOK_plain ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩
        · exact srcOK_plain (plain_branch _)
    | BR_splitlong _ _ => exact hsr'.elim
  case h_12 a =>
    obtain ⟨res, s1, h1, h⟩ := run_bind h
    obtain ⟨rfl, r, rfl, -, -⟩ := resultLocation_run h1
    obtain ⟨c, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, [], (List.append_nil _).symm,
      mem_two (parallel_src h2 ?_) (srcOK_plain ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩), .inl rfl⟩
    intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    exact ⟨_, U0 a (by simp [RTL.instr_uses])⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, [], (List.append_nil _).symm, ?_, .inl rfl⟩
    intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    first
      | (subst hy; exact srcOK_plain ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩)
      | (rcases hy with rfl | rfl <;> exact srcOK_plain ⟨rfl, fun _ => rfl, rfl, fun _ _ _ h => by cases h <;> rfl⟩)

/-! ## Dead-code elimination keeps the shape -/

theorem plain_elim (F : XFunction) {y y' : XInstruction} (L : IndexSet) (hy : PlainX y)
    (h : y' ∈ eliminateInstruction F y L) : PlainX y' := by
  cases y with
  | move a d => exact absurd hy.2.2.1 (by simp [xtlDefs])
  | op o a d => exact absurd hy.1 (by simp [keyDest])
  | load c a as d => exact absurd hy.1 (by simp [keyDest])
  | parmove ss ds it ft =>
      have hds : ds = [] := hy.2.2.1
      subst hds
      simp [eliminateInstruction] at h
  | builtin ef args r =>
      cases ef
      all_goals simp only [eliminateInstruction, List.mem_singleton] at h
      all_goals subst h
      all_goals cases r
      all_goals exact ⟨hy.1, hy.2.1, hy.2.2.1, fun e a r' h => by
        cases h; exact hy.2.2.2 _ _ _ rfl⟩
  | _ => simp only [eliminateInstruction, List.mem_singleton] at h; subst h; exact hy

theorem srcOK_elim (F : XFunction) {V : Array Variable} {y y' : XInstruction} (L : IndexSet)
    (hy : SrcOK V y) (h : y' ∈ eliminateInstruction F y L) : SrcOK V y' := by
  rcases hy with ⟨a, d, t, rfl, hu⟩ | ⟨ss, ds, it, ft, rfl, hu⟩ | hp
  · rw [KeyFinishProof.elimI_move] at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; exact .inl ⟨a, d, t, rfl, hu⟩
    · cases h
  · rcases SpillPreserve.eliminateInstruction_cases F _ L y' h with rfl | he |
        ⟨ss', ds', it', ft', heq, hc⟩
    · exact .inr (.inl ⟨ss, ds, it, ft, rfl, hu⟩)
    · cases y' <;> simp [SpillPreserve.erase] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact .inr (.inl ⟨_, _, _, _, rfl, hu⟩)
    · cases heq
      rcases hc with ⟨a, d, hm, rfl⟩ | ⟨pairs, hsub, rfl⟩
      · exact .inl ⟨a, d, _, rfl, (hu a (List.of_mem_zip hm).1).choose_spec⟩
      · refine .inr (.inl ⟨_, _, _, _, rfl, fun a ha => ?_⟩)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
        exact hu p.1 (List.of_mem_zip (hsub.subset hp)).1
  · exact .inr (.inr (plain_elim F L hp h))

/-! ## Typing the code after dead-code elimination -/

section Typed

open CompCert4Lean.Allocator.Complete.SlotFlowProof (own mach TyOK NoOther TypedL mStep tgt MOwn keyT
  mOwn_mStep)
open CompCert4Lean.Allocator.Complete.KeyTypesMoves (MovesOK MoveTyped FixedReg)

variable {env : RTLtyping.regenv} {X : XFunction} {ins : RTL.instruction}

/-- `y` is typed from any bound that is the own type off machine registers. -/
def LT (env : RTLtyping.regenv) (X : XFunction) (ins : RTL.instruction) (y : XInstruction) :
    Prop := ∀ M, MOwn X M → TyOK env X ins M y ∧ NoOther y

theorem typedL_append : ∀ (A : List XInstruction) {M : Nat → typ} {T : List XInstruction},
    (∀ y ∈ A, LT env X ins y) → MOwn X M →
    (∀ M', MOwn X M' → TypedL env X ins M' T) → TypedL env X ins M (A ++ T)
  | [], M, T, _, hM, hT => hT M hM
  | y :: A, M, T, hA, hM, hT =>
      ⟨(hA y List.mem_cons_self M hM).1, (hA y List.mem_cons_self M hM).2,
        typedL_append A (fun z hz => hA z (List.mem_cons_of_mem _ hz)) (mOwn_mStep hM y) hT⟩

theorem tgt_none {M : Nat → typ} {y : XInstruction} (hk : keyDest y = none) (w : Nat) :
    tgt env X ins M y w = M (flowSrc y w) := by
  unfold tgt; rw [hk]; simp

theorem lt_plain {y : XInstruction} (hy : PlainX y) : LT env X ins y := by
  intro M hM
  refine ⟨fun w hw => ?_, fun w _ => ?_⟩
  · rw [tgt_none hy.1, hy.2.1, hM w hw]; exact KeyTypesProof.subtype_refl _
  · unfold otherDef; rw [hy.2.2.1]; simp

theorem lt_move {a d : Nat} (ha : mach X a = false)
    (hd : mach X d = false → subtype (own X a) (own X d) = true) : LT env X ins (.move a d) := by
  intro M hM
  refine ⟨fun w hw => ?_, fun w _ => by simp [otherDef, moveLike]⟩
  rw [tgt_none rfl]
  simp only [flowSrc]
  split
  · subst w; rw [hM a ha]; exact hd hw
  · rw [hM w hw]; exact KeyTypesProof.subtype_refl _

theorem lt_parmove {ss ds : List Nat} {it ft : Nat}
    (hp : ∀ p ∈ ss.zip ds, mach X p.1 = false ∧
      (mach X p.2 = false → subtype (own X p.1) (own X p.2) = true)) :
    LT env X ins (.parmove ss ds it ft) := by
  intro M hM
  refine ⟨fun w hw => ?_, fun w _ => by simp [otherDef, moveLike]⟩
  rw [tgt_none rfl]
  simp only [flowSrc]
  split
  · rename_i j hj
    cases hs : ss[j]? with
    | none => simp only [Option.getD_none]; rw [hM w hw]; exact KeyTypesProof.subtype_refl _
    | some a =>
        simp only [Option.getD_some]
        obtain ⟨hjl, hjw, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
        have hdw : ds[j] = w := by simpa using hjw
        have hm : (a, w) ∈ ss.zip ds := by
          rw [List.mem_iff_getElem?]
          exact ⟨j, by rw [List.getElem?_zip_eq_some]; exact ⟨hs, by rw [← hdw]; simp⟩⟩
        obtain ⟨ha, hd⟩ := hp _ hm
        rw [hM a ha]; exact hd hw
  · rw [hM w hw]; exact KeyTypesProof.subtype_refl _

theorem core_facts {x0 : XInstruction} {a0 : Nat} (h : coreDest x0 = some a0) :
    keyDest x0 = some a0 ∧ (∀ w, flowSrc x0 w = w) ∧ moveLike x0 = false ∧ xtlDefs x0 = [a0] := by
  cases x0 with
  | op _ _ d => simp only [coreDest, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | load _ _ _ d => simp only [coreDest, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
  | call sg tg as res =>
      match res, h with
      | [d], h => simp only [coreDest, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
      | [], h => simp [coreDest] at h
      | _ :: _ :: _, h => simp [coreDest] at h
  | builtin ef as r =>
      cases r with
      | BR d => simp only [coreDest, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl, rfl, rfl⟩
      | _ => simp [coreDest] at h
  | _ => simp [coreDest] at h

theorem lt_core {x0 : XInstruction} {a0 : Nat} {dst : Registers.reg} (h : coreDest x0 = some a0)
    (hk : KeyTraceProof.resKey ins = some dst)
    (ha : mach X a0 = false → subtype (env dst) (own X a0) = true) : LT env X ins x0 := by
  obtain ⟨h1, h2, h3, h4⟩ := core_facts h
  intro M hM
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · unfold tgt
    by_cases e : a0 = w
    · subst e; rw [h1]; simp only [↓reduceIte]; unfold keyT; rw [hk]; exact ha hw
    · rw [h1]; simp only [Option.some.injEq, e, ↓reduceIte]; rw [h2, hM w hw]
      exact KeyTypesProof.subtype_refl _
  · unfold otherDef; rw [h3, h4]
    have : a0 ≠ w := fun e => hw (by rw [h1, e])
    simp [this, Ne.symm this]

/-- The facts of the variables of a block, read in the final function. -/
theorem un_X {V : Array Variable} (hP : Prefix V X.variables) {a : Nat} {t : typ}
    (h : Un V a t) : own X a = t ∧ mach X a = false := by
  have e : variableInfo X a = { type := t } := by
    unfold variableInfo; rw [hP.2 a (Array.getElem?_eq_some_iff.1 h).1, h]; rfl
  unfold own mach; rw [e]; exact ⟨rfl, rfl⟩

theorem mr_X {V : Array Variable} (hP : Prefix V X.variables) {a : Nat} (h : MR V a) :
    mach X a = true := by
  obtain ⟨m, hm⟩ := h
  have := hP.fixedAt hm
  unfold XTLFixed.fixedAt at this
  unfold mach variableInfo
  cases hx : X.variables[a]? with
  | none => rw [hx] at this; cases this
  | some x => rw [hx] at this; simp only [Option.bind_some] at this; simp [this]

theorem fixedReg_mach {z : Nat} (h : FixedReg X z) : mach X z = true := by
  obtain ⟨m, hm⟩ := h; unfold mach; rw [hm]

theorem lt_src {V : Array Variable} {origin : Array (List Nat)} (hP : Prefix V X.variables)
    {y : XInstruction} (hy : SrcOK V y) (hm : MovesOK origin X y) : LT env X ins y := by
  have mt : ∀ a d t, Un V a t → MoveTyped origin X a d →
      mach X a = false ∧ (mach X d = false → subtype (own X a) (own X d) = true) := by
    intro a d t hu hmt
    have ha := (un_X hP hu).2
    refine ⟨ha, fun hd => ?_⟩
    rcases hmt with e | ⟨hf, -⟩ | ⟨hf, -⟩
    · unfold own; rw [e]; exact KeyTypesProof.subtype_refl _
    · rw [fixedReg_mach hf] at hd; cases hd
    · rw [fixedReg_mach hf] at ha; cases ha
  rcases hy with ⟨a, d, t, rfl, hu⟩ | ⟨ss, ds, it, ft, rfl, hu⟩ | hp
  · obtain ⟨h1, h2⟩ := mt a d t hu hm; exact lt_move h1 h2
  · refine lt_parmove fun p hp => ?_
    obtain ⟨t, ht⟩ := hu p.1 (List.of_mem_zip hp).1
    exact mt p.1 p.2 t ht (hm p hp)
  · exact lt_plain hp

end Typed

/-! ## The tail of a block after dead-code elimination -/

section Tail

open CompCert4Lean.Allocator.Complete.KeyFinishProof (elimBlock_cons elim_core elimI_move liveBefore_move
  liveBefore_branch TF0)
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)

theorem dce_tail (fn : XFunction) {NR : Nat → Prop} {v : Nat} {x0 : XInstruction}
    {a0 : Nat} {n : RTL.node} (hc : coreDest x0 = some a0) (hT : a0 = v ∨ NR a0) (L : IndexSet) :
    TF0 NR v (eliminateBlock fn (x0 :: ((if a0 = v then [] else [.move a0 v]) ++
        [.branch n])) L) := by
  have hbr : eliminateBlock fn [.branch n] L = [.branch n] := by
    simp [eliminateBlock, eliminateInstruction]
  by_cases hav : a0 = v
  · subst hav
    simp only [ite_true, List.nil_append]
    rw [elimBlock_cons, hbr]
    have hL : [XInstruction.branch n].foldr (liveBefore fn) L = L := by simp [liveBefore]
    rw [hL]
    rcases elim_core fn hc L with ⟨he, -⟩ | ⟨x0', he, hc'⟩
    · rw [he]; exact ⟨n, .inl rfl⟩
    · rw [he]; exact ⟨n, .inr ⟨x0', a0, hc', .inl ⟨rfl, .inl rfl⟩⟩⟩
  · have ha0 : NR a0 := hT.resolve_left hav
    simp only [hav, ite_false, List.singleton_append]
    rw [elimBlock_cons, elimBlock_cons, hbr]
    simp only [List.foldr_cons, List.foldr_nil, liveBefore_branch, liveBefore_move, elimI_move]
    by_cases hkeep : (L.contains v || fixedStack fn a0) = true
    · simp only [hkeep, ite_true]
      rcases elim_core fn hc ((L.erase v).insert a0) with ⟨he, hn⟩ | ⟨x0', he, hc'⟩
      · simp at hn
      · rw [he]
        exact ⟨n, .inr ⟨x0', a0, hc', .inr ⟨rfl, ha0, hav⟩⟩⟩
    · simp only [hkeep, Bool.false_eq_true, ite_false, List.nil_append]
      rcases elim_core fn hc L with ⟨he, -⟩ | ⟨x0', he, hc'⟩
      · rw [he]; exact ⟨n, .inl rfl⟩
      · rw [he]; exact ⟨n, .inr ⟨x0', a0, hc', .inl ⟨rfl, .inr ha0⟩⟩⟩

open CompCert4Lean.Allocator.Complete.SlotFlowProof (own mach TyOK NoOther TypedL mStep tgt MOwn keyT
  mOwn_mStep)

variable {env : RTLtyping.regenv} {X : XFunction} {ins : RTL.instruction}

theorem tail_typed {dst : Registers.reg} {v : Nat} (hk : KeyTraceProof.resKey ins = some dst)
    (hv : mach X v = false → own X v = env dst) {T : List XInstruction}
    (hT : TF0 (fun a => mach X a = true ∨ own X a = env dst) v T) :
    ∀ M, MOwn X M → TypedL env X ins M T := by
  have hbr : ∀ n M, MOwn X M → TypedL env X ins M [.branch n] := fun n M hM =>
    ⟨(lt_plain (env := env) (ins := ins) (plain_branch n) M hM).1,
      (lt_plain (env := env) (ins := ins) (plain_branch n) M hM).2, trivial⟩
  obtain ⟨n, rfl | ⟨x0, a0, hc, ⟨rfl, ha⟩ | ⟨rfl, ha, hne⟩⟩⟩ := hT
  · exact hbr n
  · intro M hM
    have hl := lt_core (env := env) (X := X) hc hk (fun hm => by
      rcases ha with rfl | (h | h)
      · rw [hv hm]; exact KeyTypesProof.subtype_refl _
      · rw [hm] at h; cases h
      · rw [h]; exact KeyTypesProof.subtype_refl _) M hM
    exact ⟨hl.1, hl.2, hbr n _ (mOwn_mStep hM x0)⟩
  · intro M hM
    have ha' : mach X a0 = false → subtype (env dst) (own X a0) = true := fun hm => by
      rcases ha with h | h
      · rw [hm] at h; cases h
      · rw [h]; exact KeyTypesProof.subtype_refl _
    have hl := lt_core (env := env) (X := X) hc hk ha' M hM
    obtain ⟨h1, -, -, -⟩ := core_facts hc
    have hM1 := mOwn_mStep (env := env) (ins := ins) hM x0
    refine ⟨hl.1, hl.2, fun w hw => ?_, fun w _ => by simp [otherDef, moveLike],
      hbr n _ (mOwn_mStep hM1 _)⟩
    rw [tgt_none rfl]
    simp only [flowSrc]
    split
    · subst w
      rw [hv hw]
      unfold mStep
      split
      · unfold tgt; rw [h1]; simp only [↓reduceIte]; unfold keyT; rw [hk]
        exact KeyTypesProof.subtype_refl _
      · rename_i hm
        rw [hM a0 (by simpa using hm)]
        rcases ha with h | h
        · exact absurd h hm
        · rw [h]; exact KeyTypesProof.subtype_refl _
    · rw [hM1 w hw]; exact KeyTypesProof.subtype_refl _

/-- **The code of a block after dead-code elimination is typed** from the own types. -/
theorem dce_typedL {V : Array Variable} {types : RTLtyping.regenv} {origin : Array (List Nat)}
    (F : XFunction) (L : IndexSet) {code : List XInstruction}
    (hP : Prefix V X.variables) (henv : types = env) (hsh : BShape V types ins code)
    (hmov : ∀ y ∈ eliminateBlock F code L, KeyTypesMoves.MovesOK origin X y) :
    ∀ M, MOwn X M → TypedL env X ins M (eliminateBlock F code L) := by
  subst henv
  obtain ⟨A, T, rfl, hA, hT⟩ := hsh
  rw [KeyFinishProof.elimBlock_append] at hmov ⊢
  intro M hM
  refine typedL_append _ (fun y hy => ?_) hM ?_
  · obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock F _ A y hy
    exact lt_src hP (srcOK_elim F A' (hA x hx) hy') (hmov y (List.mem_append_left _ hy))
  · rcases hT with rfl | ⟨dst, x0, a0, v, n, hk, hc, ha, hv, rfl⟩
    · intro M' _; simp [eliminateBlock]; trivial
    · have hv' := un_X hP hv
      refine tail_typed hk (fun _ => hv'.1) (dce_tail F hc (.inr ?_) L)
      rcases ha with h | h
      · exact .inl (mr_X hP h)
      · exact .inr (un_X hP h).1

theorem simpleR_core {e : external_function} {a : List (builtin_arg Nat)} {r : builtin_res Nat}
    {a0 : Nat} (h : coreDest (.builtin e a r) = some a0) : SlotFlowProof.SimpleR r := by
  cases r with
  | BR v => exact .inl ⟨v, rfl⟩
  | _ => simp [coreDest] at h

/-- The builtins of a block after dead-code elimination have a register result or none. -/
theorem dce_simple {V : Array Variable} {types : RTLtyping.regenv} (F : XFunction) (L : IndexSet)
    {code : List XInstruction} (hsh : BShape V types ins code) :
    ∀ y ∈ eliminateBlock F code L, ∀ e a r, y = .builtin e a r → SlotFlowProof.SimpleR r := by
  obtain ⟨A, T, rfl, hA, hT⟩ := hsh
  rw [KeyFinishProof.elimBlock_append]
  intro y hy e a r hyb
  subst hyb
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨x, hx, A', hy'⟩ := SpillPreserve.mem_eliminateBlock F _ A _ hy
    rcases srcOK_elim F A' (hA x hx) hy' with ⟨_, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | hp
    · cases h
    · cases h
    · exact .inr (hp.2.2.2 e a r rfl)
  · rcases hT with rfl | ⟨dst, x0, a0, v, n, hk, hc, ha, hv, rfl⟩
    · simp [eliminateBlock] at hy
    · obtain ⟨n', h1 | ⟨x0', a0', hc', ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩ :=
        dce_tail (NR := fun _ => True) F hc (.inr trivial) L
      · rw [h1] at hy; simp at hy
      · rw [h2] at hy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with hy | hy
        · rw [← hy] at hc'; exact simpleR_core hc'
        · cases hy
      · rw [h2] at hy
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with hy | hy | hy
        · rw [← hy] at hc'; exact simpleR_core hc'
        · cases hy
        · cases hy

end Tail

/-! ## Assembly -/

section Assembly

open CompCert4Lean.Allocator.Complete.SlotFlowProof
open CompCert4Lean.Allocator.Complete.KeyTypesMoves (MovesOK MoveTyped FixedReg)
open CompCert4Lean.Allocator.Complete.LivenessSound (eliminateBlock)
open CompCert4Lean.Config (CompilerConfig)

theorem own_pfx {X X' : XFunction} (h : Prefix X.variables X'.variables) {z : Nat}
    (hz : z < X.variables.size) : own X z = own X' z := by
  unfold own variableInfo; rw [h.2 z hz]

theorem eo_pfx {X X' : XFunction} {V : Nat} {e : Equation} (h : Prefix X.variables X'.variables)
    (hv : e.value < X.variables.size) (ht : e.temporary < X.variables.size) (he : EO X V e) :
    EO X' V e :=
  ⟨he.1, by rw [← own_pfx h ht, ← own_pfx h hv]; exact he.2⟩

theorem mach_fixed {X : XFunction} {z : Nat} (h : mach X z = true) : FixedReg X z := by
  unfold mach at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

/-- **`SlotFlowAll`**: a move into a slot-coloured variable carries a value its own type holds,
in every non-entry block of the final round. -/
theorem slotFlow (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) :
    KeyFinish.SimpleBuiltins f → KeyTypesStart.SlotFlowAll cfg context f env := fun hsimple => by
  intro t ht henv i b hb hi ins hget
  suffices hfl : Flow env t.function (slotVar t) ins b.instructions by
    intro p hp z hz hk
    exact hfl p hp z hz hk
  obtain ⟨types, I, tk, tk', code, htypes, hsplit, hX, hL0, -, -, hBI, hpre1, hmk, hpost, hcode,
    -, -⟩ := KeyFinishProof.final_block ht hb hi hget
  have hte : types = env := by rw [htypes] at henv; cases henv; rfl
  have hsr : ∀ ef args res sc, ins = .Ibuiltin ef args res sc → SimpleRes res := by
    intro ef args res sc e; subst e; exact hsimple _ _ _ _ _ hget
  have hsh := makeBlock_bshape (f := f) ins
    (AsmgenBuildXTL.roots_of (BuiltinFacts.splitLiveRanges_types hsplit) i) hsr hBI hpre1 hmk
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, hno0, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f types hwt) hX
  obtain ⟨hwf1, hno1, hvars1, -, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  let N := D.variables.size
  let L := t.initialLiveness.after[i]?.getD {}
  obtain ⟨bX, hbX, hinsX⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧ bX.instructions = code := by
    cases e : t.initial.blocks[i]? with
    | none => rw [e] at hcode; cases hcode
    | some bX => rw [e] at hcode; cases hcode; exact ⟨bX, rfl, rfl⟩
  have hbD : D.blocks[i]? = some (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX) := by
    show (eliminateDeadCode t.initial t.initialLiveness).1.blocks[i]? = _
    rw [LivenessSound.eliminateDeadCode_blocks, hbX]; rfl
  have hinsD : (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
      eliminateBlock t.initial code L := by
    simp only [LivenessSound.eliminatedBlock]; rw [hinsX]
  obtain ⟨types', instrs', hs'⟩ := RangeOrigins.trace_split ht
  obtain ⟨owner, ho, hgo⟩ := RangeOrigins.splitLiveRanges_owned hs'
  obtain ⟨origin, hor⟩ := RangeOrigins.rangeOrigins_ok ho hgo
  have hmov : ∀ (k : Nat) (b : XBlock), D.blocks[k]? = some b → ∀ x ∈ b.instructions,
      MovesOK origin t.function x :=
    SpillPreserve.eliminateDeadCode_preserves t.initial t.initialLiveness
      (fun _ y => MovesOK origin t.function y)
      (fun k b hb x hx A y hy => KeyTypesEnd.movesOK_elim _ A
        (KeyTypesMovesProof.movesTyped cfg context f t origin ht hor k b hb x hx) hy)
  have hvar : ∀ (k : Nat) (b : XBlock), D.blocks[k]? = some b → ∀ x ∈ b.instructions,
      ∀ z ∈ instrVars x, z < N := fun k b hb x hx z hz =>
    ((hwf1.2 b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hb))).2 x hx).1 z hz
  obtain ⟨-, -, hcol, -⟩ := TraceConflicts.trace_final ht
  have hsv : ∀ z, slotVar t z = true → mach t.function z = false := by
    intro z hz
    cases hm : mach t.function z
    · rfl
    · exfalso
      obtain ⟨m, hfx⟩ := mach_fixed hm
      have := BuiltinFacts.findColoring_fixed cfg context _ _ _ hcol z _ hfx
      unfold slotVar at hz; rw [this] at hz; cases hz
  have hmovi : ∀ y ∈ eliminateBlock t.initial code L, MovesOK origin t.function y := by
    rw [← hinsD]; exact hmov i _ hbD
  have hdefs : ∀ y ∈ eliminateBlock t.initial code L, ∀ w ∈ xtlDefs y, w < N := by
    rw [← hinsD]
    exact fun y hy w hw => hvar i _ hbD y hy w (SpillReuseTrace.xtlDefs_sub_instrVars y w hw)
  rcases KeyTypesEnd.trace_spilled ht with hg | ⟨sp, rd, n, hsp, hs⟩
  · have hPX : Prefix tk'.variables t.function.variables := by
      rw [hg, hvars1]; exact hpost
    have hty := dce_typedL (env := env) (ins := ins) t.initial L hPX hte hsh hmovi
      (own t.function) (fun _ _ => rfl)
    have hbi : b.instructions = eliminateBlock t.initial code L := by
      have e : t.function.blocks[i]? = D.blocks[i]? := by rw [hg]
      rw [e, hbD] at hb; cases hb; exact hinsD
    rw [hbi]
    have := good_typedL hsv _ (own t.function) [] (fun _ _ => rfl)
      (good_nil (fun w => KeyTypesProof.subtype_refl _)) hty
    simpa using this
  · have hext := XTLFixed.insertSpills_ext hs
    have hDX : Prefix D.variables t.function.variables := Prefix.of_ext hext
    have hPX : Prefix tk'.variables t.function.variables :=
      hpost.trans (by rw [← hvars1]; exact hDX)
    have hpred1 : LivenessSound.PredWF D :=
      LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _) hpred0
    let VX : Array Variable → XFunction := fun V => { D with variables := V }
    let S : SpillState → Prop := fun s => N ≤ s.variables.size ∧ Prefix D.variables s.variables
    let Iv : List Equation → Holds → Array Variable → Prop := fun E _ Vs =>
      ∀ e ∈ E, e.value < Vs.size ∧ e.temporary < Vs.size ∧ EO (VX Vs) N e
    have hspX : ∀ (X : XFunction), Prefix D.variables X.variables → ∀ v, sp.contains v = true →
        v < N ∧ ¬ FixedReg X v := by
      intro X hX v hv
      refine ⟨(hsp v hv).1, fun hf => (hsp v hv).2 ?_⟩
      unfold FixedReg variableInfo at hf ⊢
      rwa [KeyTypesEnd.vinfo_prefix hX (hsp v hv).1] at hf
    have hmovX : ∀ X : XFunction, Prefix D.variables X.variables → ∀ (k : Nat) (b : XBlock),
        D.blocks[k]? = some b → ∀ x ∈ b.instructions, MovesOK origin X x := by
      intro X hX k b hb x hx
      refine KeyTypesEnd.movesOK_congr (fun z hz => ?_) (hmov k b hb x hx)
      unfold variableInfo
      have hz' := hvar k b hb x hx z hz
      rw [KeyTypesEnd.vinfo_prefix hX hz', KeyTypesEnd.vinfo_prefix hDX hz']
    have hmtX : ∀ X : XFunction, Prefix D.variables X.variables → ∀ (k : Nat) (b : XBlock),
        D.blocks[k]? = some b → ∀ x ∈ b.instructions, MT X sp x := by
      intro X hX k b hb x hx a d e ha hd
      have hm := hmovX X hX k b hb x hx
      subst e
      rcases (hm : MoveTyped origin X a d) with e | ⟨hf, -⟩ | ⟨hf, -⟩
      · unfold own; rw [e]; exact KeyTypesProof.subtype_refl _
      · exact absurd hf (hspX X hX d hd).2
      · exact absurd hf (hspX X hX a ha).2
    obtain ⟨fin, hgv, -, hruns⟩ := SpillTraversal.insertSpills_runs (step := fun H _ => H)
      (close := fun _ H => H) (I := Iv) (S := S) (R := fun s s' => Prefix s.variables s'.variables)
      rd hpred1 (fun _ _ e he => nomatch he) (fun s E hs => hs) (fun s => Prefix.refl _)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun _ _ => Prefix.refl _)
      (fun s s' E H hR hI e he => ⟨Nat.lt_of_lt_of_le (hI e he).1 hR.1,
        Nat.lt_of_lt_of_le (hI e he).2.1 hR.1,
        eo_pfx (X := VX s.variables) (X' := VX s'.variables) hR (hI e he).1 (hI e he).2.1
          (hI e he).2.2⟩)
      (fun index block hblock s0 s1 H hS0 hc0 hI0 hrun => by
        have p01 := (forM_ext block.instructions hrun).1
        have hS1 : S s1 := ⟨Nat.le_trans hS0.1 p01.1, hS0.2.trans p01⟩
        have hmem : block ∈ D.blocks.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hblock)
        have hforM : SOutcome [] (SpillAt s0.variables.size)
            (fun _ s => SpillAt s0.variables.size s)
            (block.instructions.forM (spillStep sp (SpillTraversal.roundAge rd) (touchesOutside block))) :=
          SOutcome.forM _ _ fun y hy => SpillStep.soutcome_spillStep
            (P := SpillAt s0.variables.size)
            (fun s hs => ⟨⟨fun e he => (nomatch he), hs.1.2⟩, hs.2⟩)
            (spillInstruction_spec sp _ _ y (((hwf1.2 block hmem).2 y hy).mono hS0.1)
              (hno1 block hmem y hy))
        have hstart : SpillAt s0.variables.size s0 :=
          ⟨⟨fun e he => ⟨(hI0 e he).1, (hI0 e he).2.1⟩, fun y hy => by
            rw [hc0] at hy; simp at hy⟩, Nat.le_refl _⟩
        have hat : SpillAt s0.variables.size s1 := by
          have := Outcome.of_ok (hforM s0 hstart) hrun
          exact this
        have hP1 : Prefix D.variables (VX s1.variables).variables := hS1.2
        have hE0 : ∀ e ∈ s0.equations, EO (VX s1.variables) N e := fun e he =>
          eo_pfx (X := VX s0.variables) p01 (hI0 e he).1 (hI0 e he).2.1 (hI0 e he).2.2
        have hE1 := spillBlock_eo (X := VX s1.variables) block.instructions hS0.1 hE0
          (fun y hy => hmtX _ hP1 index block hblock y hy) (Prefix.refl _) hrun
        exact ⟨hS1, p01, fun e he => ⟨(hat.1.1 e he).1, (hat.1.1 e he).2, hE1 e he⟩⟩)
      ⟨Nat.le_refl _, Prefix.refl _⟩ hs
    obtain ⟨visited, b0, b', E, s0, s1, hb0, hb', hS0, hc0, hE, hrun, hins, hinc, hR1⟩ :=
      hruns i b hb
    rw [hb] at hb'; cases hb'
    rw [hbD] at hb0; cases hb0
    have hX1 : Prefix s1.variables t.function.variables := by rw [hgv]; exact hR1
    have hP0 : Prefix s0.variables t.function.variables := (forM_ext _ hrun).1.trans hX1
    have hE0 : ∀ e ∈ s0.equations, e.temporary < s0.variables.size ∧ EO t.function N e := by
      intro e he
      rw [hE] at he
      rcases hinc with rfl | ⟨hI, -⟩
      · cases he
      · exact ⟨(hI e he).2.1, eo_pfx (X := VX s0.variables) hP0 (hI e he).1 (hI e he).2.1
          (hI e he).2.2⟩
    have C : Ctx t.function (slotVar t) sp N := by
      refine ⟨hsv, fun z hz => ?_, fun z hz => (hsp z hz).1, fun w hw => ?_⟩
      · cases hm : mach t.function z
        · rfl
        · exact absurd (mach_fixed hm) (hspX t.function hDX z hz).2
      · refine Classical.byContradiction fun hlt => ?_
        have hge : N ≤ w := by omega
        obtain ⟨m, hfx⟩ := mach_fixed hw
        unfold variableInfo at hfx
        cases hx : t.function.variables[w]? with
        | none => rw [hx] at hfx; cases hfx
        | some x =>
          rw [hx] at hfx; simp only [Option.getD_some] at hfx; rw [hext.2.2 w x hge hx] at hfx
          cases hfx
    have hSt : St env t.function (slotVar t) ins sp N (own t.function) s0 :=
      ⟨by rw [hc0]; exact good_nil (fun w => KeyTypesProof.subtype_refl _),
        fun e he => (hE0 e he).2.2, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, hS0.1,
        fun e he => (hE0 e he).1⟩
    have hty := dce_typedL (env := env) (ins := ins) t.initial L hPX hte hsh hmovi
      (own t.function) (fun _ _ => rfl)
    have hG : Guard t.function (slotVar t) s1 :=
      ⟨hX1, fun y hy d hd => KeyTypesFacts.keyDest_not_slot ht hb (by rw [hins]; exact hy) hd⟩
    rw [hinsD] at hrun
    obtain ⟨M, hM⟩ := spillBlock_st C _ hSt (fun _ _ => rfl) (fun e he => (hE0 e he).2) hty hdefs
      (dce_simple t.initial L hsh) hrun hG
    rw [hins]; exact hM.good.1

end Assembly

end CompCert4Lean.Allocator.Complete.SlotFlowBuild
