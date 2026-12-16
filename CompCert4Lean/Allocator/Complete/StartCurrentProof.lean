import CompCert4Lean.Allocator.Complete.StartCurrent
import CompCert4Lean.Allocator.Complete.EntryLayoutProof
import CompCert4Lean.Allocator.Complete.EntryObligation
import CompCert4Lean.Allocator.Complete.ShapeWebsProof

set_option autoImplicit false

/-!
# Current range roots at block starts (proofs)

* `entryShape`: the dead-code-eliminated entry block is `entryCode` of the surviving parameter
  pairs followed by a branch (`EntryBlockProof.dce_entry`); its move sources are the parameters'
  fixed locations, and a fixed variable is not a range root (`EntryObligation.origin_sound`,
  `EntryBlockProof.root_unfixed`).
* `edgeCurrent`: along an edge `p → j` of the dead-code-eliminated first XTL, a value current at
  `j` is live out of `p` (post-fixpoint), so it is live in at `p` (and current there,
  `EntryLiveRoots.live_roots`) unless the block kills it; a block killing it defines it, since
  only blocks without successors leave the function (`makeBlock_kd`). Every other root the block
  defines is the root `defV` of a register defined there, which shares the value's key only if it
  is the value (`SplitStable.Stable`); at the entry block the defined roots are the parameters'
  roots. A register the RTL instruction defines (`closedDefs`, so not a self-move) has its root
  defined by `makeBlock` (`makeBlock_kill`), and dead-code elimination keeps the last definition of
  a variable live at the block end (`elim_keep`).
-/

namespace CompCert4Lean.Allocator.Complete.StartCurrentProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof
open StartCurrent

/-! ## The entry block -/

theorem entryShape (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    EntryShape cfg context f := by
  intro t origin ht ho b0 hb0 y hy
  obtain ⟨types, -, hinit, -, instrs, hsplitT⟩ := SpillLiveness.trace_initial ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, -, -, hentry0, -, hlast0, -,
    hloclen, hlocs, -, hshape, -, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  -- a variable fixed in the first XTL is not a range root
  have hnr : ∀ a l, fixedAt t.initial.variables a = some l → origin[a]?.getD [] = [] := by
    intro a l ha
    cases hoa : origin[a]? with
    | none => rfl
    | some o =>
      rcases EntryObligation.origin_sound ho a o hoa with h | ⟨k, -, m, hm, i, hi, hx⟩
      · simp [h]
      · exfalso
        obtain ⟨hlt, hfx⟩ := root_unfixed hown (EntryLayoutProof.rangeOf_owner hown hgood hm hi)
        rw [hx] at hlt hfx
        unfold fixedAt at hfx ha
        rw [hpre.2 _ hlt, hfx] at ha
        cases ha
  have hloc : ∀ (i x : Nat), locations[i]? = some x → origin[x]?.getD [] = [] := by
    intro i x hx
    have hi : i < locations.length := (List.getElem?_eq_some_iff.1 hx).1
    obtain ⟨l, v, -, h2, h3⟩ := hlocs i (hloclen ▸ hi)
    rw [hx] at h2; cases h2
    exact hnr _ _ h3
  obtain ⟨pairs, it0, ft0, helim, -, hpidx, -⟩ :=
    dce_entry t.initial (t.initialLiveness.after[I.size]?.getD {}) locations _ code0 hshape
  have hsrc : ∀ p ∈ pairs, origin[p.1]?.getD [] = [] := fun p hp => by
    obtain ⟨i, h1, -⟩ := hpidx p hp
    exact hloc i _ h1
  rw [hentry0, eliminateDeadCode_blocks, hlast0] at hb0
  simp only [Option.map_some, Option.some.injEq] at hb0
  subst hb0
  simp only [eliminatedBlock] at hy
  rw [eliminateBlock_branch, helim] at hy
  rcases List.mem_append.1 hy with hy | hy
  · unfold entryCode at hy
    split at hy
    · cases hy
    · rename_i s d _
      rw [List.mem_singleton] at hy
      exact .inl ⟨s, d, hy, hsrc (s, d) (by simp)⟩
    · rw [List.mem_singleton] at hy
      refine .inr (.inl ⟨_, _, _, _, hy, fun a ha => ?_⟩)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact hsrc p hp
  · rw [List.mem_singleton] at hy
    exact .inr (.inr ⟨_, hy⟩)

/-! ## What `makeBlock` defines -/

section MakeBlock

open EntryLiveRoots SpillLiveness

/-- Instructions that leave the function. -/
def IsExit : XInstruction → Prop
  | .ret _ | .tailcall .. => True
  | _ => False

theorem parallel_defs {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) : ∀ c ∈ code, ∀ x ∈ xtlDefs c, x ∈ b := by
  obtain ⟨-, -, hshape⟩ := run_parallel a b h
  intro c hc x hx
  rcases hshape with ⟨-, rfl⟩ | ⟨x', y', -, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hc
  · split at hc
    · cases hc
    · simp at hc; subst hc; simpa [xtlDefs] using hx
  · simp at hc; subst hc; simpa [xtlDefs] using hx

theorem parallel_noExit {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) : ∀ c ∈ code, ¬ IsExit c := by
  obtain ⟨-, -, hshape⟩ := run_parallel a b h
  intro c hc
  rcases hshape with ⟨-, rfl⟩ | ⟨x', y', -, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
  · cases hc
  · split at hc
    · cases hc
    · simp at hc; subst hc; exact id
  · simp at hc; subst hc; exact id

theorem moveList_defs {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) :
    (∀ c ∈ r, ∀ x ∈ xtlDefs c, ∃ y, (y, x) ∈ a.zip b ∧ y ≠ x) ∧ ∀ c ∈ r, ¬ IsExit c := by
  obtain ⟨-, m1, -⟩ := moveList_mem h
  refine ⟨fun c hc x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨y, z, hyz, hne, rfl⟩ := m1 c hc
    simp only [xtlDefs, List.mem_singleton] at hx
    subst hx
    exact ⟨y, hyz, hne⟩
  · obtain ⟨y, z, -, -, rfl⟩ := m1 c hc
    exact id

/-- **`makeBlock`'s definitions.** Every variable a block defines is created during the run or
fixed, or is the root `defV` of some register; only blocks of instructions without successors
leave the function. -/
theorem makeBlock_kd {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    (∀ c ∈ code, ∀ x ∈ xtlDefs c, Gs s s' x ∨ ∃ r, x = defV R info r) ∧
    (∀ c ∈ code, IsExit c → RTL.successors_instr ins = []) := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  clear hchk
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp at hc; subst hc; simp [xtlDefs] at hx
    · simp at hc; subst hc; exact he.elim
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp at hc
      rcases hc with rfl | rfl
      · simp only [xtlDefs, List.mem_singleton] at hx
        exact .inr ⟨dst, hx⟩
      · simp [xtlDefs] at hx
    · simp at hc; rcases hc with rfl | rfl <;> exact he.elim
  case Istore chunk addr args src succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp at hc; rcases hc with rfl | rfl <;> simp [xtlDefs] at hx
    · simp at hc; rcases hc with rfl | rfl <;> exact he.elim
  case Icond cond args s1 s2 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp at hc; subst hc; simp [xtlDefs] at hx
    · simp at hc; subst hc; exact he.elim
  case Ijumptable arg tbl =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp at hc; subst hc; simp [xtlDefs] at hx
    · simp at hc; subst hc; exact he.elim
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        refine ⟨fun c hc x hx => ?_, fun _ _ _ => rfl⟩
        simp at hc; subst hc; simp [xtlDefs] at hx
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm⟩ := resultLocation_eq sg
        rw [hm, pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        have d1 := parallel_defs h1
        refine ⟨fun c hc x hx => ?_, fun _ _ _ => rfl⟩
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · have := d1 c hc x hx
          simp at this; subst this
          exact .inl (Gs.machine hs hP m)
        · simp [xtlDefs] at hx
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨p2, -, -⟩ := parallel_uk h2
    obtain ⟨p3, -, -⟩ := parallel_uk h3
    have d2 := parallel_defs h2
    have d3 := parallel_defs h3
    have e2 := parallel_noExit h2
    have e3 := parallel_noExit h3
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · obtain ⟨l, hl⟩ := hf1 x (d2 c hc x hx)
        exact .inl (.inr ⟨l, (p2.trans p3).fixedAt hl⟩)
      · simp only [xtlDefs, List.mem_singleton] at hx
        subst hx
        exact .inl (Gs.machine hs hP m)
      · have := d3 c hc x hx
        simp at this; subst this
        exact .inr ⟨dst, rfl⟩
      · simp [xtlDefs] at hx
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · exact (e2 c hc he).elim
      · exact he.elim
      · exact (e3 c hc he).elim
      · exact he.elim
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨p2, -, -⟩ := parallel_uk h2
    have d2 := parallel_defs h2
    refine ⟨fun c hc x hx => ?_, fun _ _ _ => rfl⟩
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨l, hl⟩ := hf1 x (d2 c hc x hx)
      exact .inl (.inr ⟨l, p2.fixedAt hl⟩)
    · simp [xtlDefs] at hx
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      obtain ⟨k1, x1⟩ := moveList_defs hm1
      refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · obtain ⟨y, hy, -⟩ := k1 c hc x hx
          simp at hy
          exact .inr ⟨dst, hy.2⟩
        · simp [xtlDefs] at hx
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact (x1 c hc he).elim
        · exact he.elim
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have hfin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ x y, (x, y) ∈ (args.map (useV R info)).zip aa → x ≠ y → Gs s s' y) →
          (ar = defV R info dst ∨ Gs s s' ar) →
          (∀ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], ∀ x ∈ xtlDefs c,
            Gs s s' x ∨ ∃ r, x = defV R info r) ∧
          ∀ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], IsExit c →
            RTL.successors_instr (RTL.Iop op args dst succ) = [] := by
        intro aa ar c1 c2 hm1 hm2 haa har
        obtain ⟨k1, x1⟩ := moveList_defs hm1
        obtain ⟨k2, x2⟩ := moveList_defs hm2
        refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with ((hc | rfl) | hc) | rfl
          · obtain ⟨y, hy, hne⟩ := k1 c hc x hx
            exact .inl (haa y x hy hne)
          · simp only [xtlDefs, List.mem_singleton] at hx
            subst hx
            exact har.elim (fun e => .inr ⟨dst, e⟩) .inl
          · obtain ⟨y, hy, -⟩ := k2 c hc x hx
            simp at hy
            exact .inr ⟨dst, hy.2⟩
          · simp [xtlDefs] at hx
        · simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with ((hc | rfl) | hc) | rfl
          · exact (x1 c hc he).elim
          · exact he.elim
          · exact (x2 c hc he).elim
          · exact he.elim
      have hcz : ∀ x y, (x, y) ∈ (args.map (useV R info)).zip
          (constrainRegisters (args.map (useV R info)) (operationConstraints op).1) → x ≠ y →
          Gs s s' y := by
        intro x y hxy hne
        rcases ShapeWebsProof.zip_constrain _ _ x y hxy with he | ⟨m, rfl⟩
        · exact absurd he.symm hne
        · exact Gs.machine hs hP m
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, -⟩ := run_fresh_eq _ h1
        have hts : Gs s s' t := .inl (by omega)
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact hfin _ _ c1 c2 hm1 hm2 (fun x y hxy hne => by
          rcases ShapeWebsProof.zip_temp hxy with rfl | hxy
          · exact hts
          · exact hcz x y hxy hne) (.inr hts)
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine hfin _ _ c1 c2 hm1 hm2 hcz ?_
        cases (operationConstraints op).2 with
        | none => exact .inl rfl
        | some m => exact .inr (Gs.machine hs hP m)
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    have hCA := (BuiltinFacts.constrainBuiltinArgs_pin (ra.map (map_builtin_arg (useV R info)))
      (builtinConstraints ef).1).1.params
    have hRm := (BuiltinFacts.resMatch_map (defV R info) rr).params
    have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rr)
      (builtinConstraints ef).2).1.params
    obtain ⟨k1, x1⟩ := moveList_defs hm1
    obtain ⟨k2, x2⟩ := moveList_defs hm2
    have hres : ∀ y ∈ params_of_builtin_res (map_builtin_res (defV R info) rr),
        ∃ r, y = defV R info r := by
      intro y hy
      obtain ⟨r, -, rfl⟩ := hRm.mem y hy
      exact ⟨r, rfl⟩
    refine ⟨fun c hc x hx => ?_, fun c hc he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · obtain ⟨y, hy, hne⟩ := k1 c hc x hx
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
        obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.mp hi
        obtain ⟨y', hy', hp⟩ := hCA.get i _ hb
        have hyy : y' = y := Option.some.inj (hy'.symm.trans ha)
        subst hyy
        rcases hp with he | ⟨m, -, rfl⟩
        · exact absurd he.symm hne
        · exact .inl (Gs.machine hs hP m)
      · simp only [xtlDefs] at hx
        obtain ⟨y, hy, hp⟩ := hCR.mem x hx
        rcases hp with rfl | ⟨m, -, rfl⟩
        · exact .inr (hres _ hy)
        · exact .inl (Gs.machine hs hP m)
      · obtain ⟨y, hy, -⟩ := k2 c hc x hx
        exact .inr (hres _ (List.of_mem_zip hy).2)
      · simp [xtlDefs] at hx
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · exact (x1 c hc he).elim
      · exact he.elim
      · exact (x2 c hc he).elim
      · exact he.elim

/-- **`makeBlock` realises its definitions.** A register the RTL instruction defines has its
root defined by the block, unless the instruction is a self-move or the root is the root of
another register it uses. -/
theorem makeBlock_kill {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    ∀ r ∈ (RTL.instr_defs ins).toList, (∃ c ∈ code, LKill c (defV R info r)) ∨
      selfMove ins = true ∨ ∃ r' ∈ RTL.instr_uses ins, r' ≠ r ∧ defV R info r = useV R info r' := by
  have hP : Prefix s.variables s'.variables := by
    have := g_makeBlock s.variables cfg sg types R info ins
    unfold Pres at this
    exact (this s ⟨hs, Prefix.refl _⟩ code s' h).2
  unfold makeBlock at h
  dsimp only at h
  split at h
  rotate_left
  · exfalso
    obtain ⟨_, _, h1, _⟩ := run_bind h
    exact run_throw h1
  rename_i hchk
  clear hchk
  cases ins
  all_goals try dsimp only at h
  all_goals first
    | (intro r hr; simp [RTL.instr_defs] at hr; done)
    | skip
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    intro r hr
    simp [RTL.instr_defs] at hr; subst hr
    exact .inl ⟨_, List.mem_cons_self .., rfl⟩
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, -, k3⟩ := parallel_uk h3
    intro r hr
    simp [RTL.instr_defs] at hr; subst hr
    left
    rcases k3 (defV R info r) (List.mem_singleton_self _) with ⟨c, hc, hk⟩ | he
    · exact ⟨c, by simp [hc], hk⟩
    · simp at he
      refine ⟨_, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton_self _))), ?_⟩
      show defV R info r ∈ [machineIndex m]
      simp [he]
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      obtain ⟨-, -, k1⟩ := moveList_mem hm1
      intro r hr
      simp [RTL.instr_defs] at hr; subst hr
      by_cases he : useV R info a = defV R info r
      · by_cases har : a = r
        · subst har
          exact .inr (.inl (by simp [selfMove, X86.Op.is_move_operation]))
        · exact .inr (.inr ⟨a, by simp [RTL.instr_uses], har, he.symm⟩)
      · exact .inl ⟨_, List.mem_append_left _
          (k1 (useV R info a) (defV R info r) (by simp [useV, defV]) he), lkill_move _ _⟩
    case h_3 _ op' args' dst' succ' hnot heq =>
      cases heq
      have hcr : ∀ z ∈ constrainRegisters (args.map (useV R info)) (operationConstraints op).1,
          Gs s s' z ∨ ∃ r ∈ args, z = useV R info r := by
        intro z hz
        rcases constrainRegisters_mem _ _ z hz with hz | ⟨m, rfl⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
          exact .inr ⟨r, hr, rfl⟩
        · exact .inl (Gs.machine hs hP m)
      have hfin : ∀ (aa : List Nat) (ar : Nat) (c1 c2 : List XInstruction),
          moveList (args.map (useV R info)) aa = .ok c1 → moveList [ar] [defV R info dst] = .ok c2 →
          (∀ z ∈ aa, Gs s s' z ∨ ∃ r ∈ args, z = useV R info r) →
          (ar = defV R info dst ∨ Gs s s' ar) →
          ∀ r ∈ (RTL.instr_defs (RTL.Iop op args dst succ)).toList,
            (∃ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], LKill c (defV R info r)) ∨
              selfMove (RTL.Iop op args dst succ) = true ∨
              ∃ r' ∈ RTL.instr_uses (RTL.Iop op args dst succ), r' ≠ r ∧
                defV R info r = useV R info r' := by
        intro aa ar c1 c2 hm1 hm2 haa har r hr
        obtain ⟨-, o2⟩ := op_tail (succ := succ) (op := op) hm1 hm2 haa har
        simp [RTL.instr_defs] at hr; subst hr
        rcases o2 with o | ⟨r', hr', he⟩
        · exact .inl o
        · by_cases hrr : r' = r
          · subst hrr
            -- a non-move operation always writes its result
            left
            by_cases he' : ar = defV R info r'
            · exact ⟨.op op aa ar, by simp, he'.symm⟩
            · obtain ⟨-, -, k2⟩ := moveList_mem hm2
              exact ⟨.move ar (defV R info r'), by simp [k2 ar _ (by simp) he'], rfl⟩
          · exact .inr (.inr ⟨r', hr', hrr, he⟩)
      split at h
      · obtain ⟨t, s1, h1, h2⟩ := run_bind h
        obtain ⟨ht, -⟩ := run_fresh_eq _ h1
        have hts : Gs s s' t := .inl (by omega)
        obtain ⟨x, s2, h3, h4⟩ := run_bind h2
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        exact hfin _ _ c1 c2 hm1 hm2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .inl hts
          · exact hcr z (List.mem_of_mem_tail hz)) (.inr hts)
      · obtain ⟨x, s2, h3, h4⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h3
        obtain ⟨c1, s3, h5, h6⟩ := run_bind h4
        obtain ⟨hm1, rfl⟩ := run_liftM' h5
        obtain ⟨c2, s4, h7, h8⟩ := run_bind h6
        obtain ⟨hm2, rfl⟩ := run_liftM' h7
        obtain ⟨rfl, rfl⟩ := run_pure h8
        refine hfin _ _ c1 c2 hm1 hm2 hcr ?_
        cases (operationConstraints op).2 with
        | none => exact .inl rfl
        | some m => exact .inr (Gs.machine hs hP m)
    all_goals (rename_i heq; cases heq)
  case Ibuiltin ef ra rr succ =>
    obtain ⟨c1, s1, h1, h2⟩ := run_bind h
    obtain ⟨hm1, rfl⟩ := run_liftM' h1
    obtain ⟨c2, s2, h3, h4⟩ := run_bind h2
    obtain ⟨hm2, rfl⟩ := run_liftM' h3
    obtain ⟨rfl, rfl⟩ := run_pure h4
    have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rr)
      (builtinConstraints ef).2).1.params
    obtain ⟨-, -, k2⟩ := moveList_mem hm2
    intro r hr
    cases rr with
    | BR d =>
        have hd : d = r := (by simpa [RTL.instr_defs] using hr : r = d).symm
        subst hd
        obtain ⟨y, hy, -⟩ := hCR.get_left 0 (defV R info d) rfl
        left
        by_cases hne : y = defV R info d
        · refine ⟨_, List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_singleton_self _))), ?_⟩
          show defV R info d ∈ params_of_builtin_res _
          rw [← hne]; exact List.mem_of_getElem? hy
        · refine ⟨_, List.mem_append_left _ (List.mem_append_right _
            (k2 y (defV R info d) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hy, rfl⟩)) hne)),
            lkill_move _ _⟩
    | _ => simp [RTL.instr_defs] at hr

end MakeBlock

/-! ## Dead-code elimination and liveness -/

section Elim

open SpillLiveness

theorem elimInstr_defs (f : XFunction) (i : XInstruction) (A : IndexSet) {y : XInstruction}
    (hy : y ∈ eliminateInstruction f i A) : (∀ x ∈ xtlDefs y, x ∈ xtlDefs i) ∧ (IsExit y → IsExit i) := by
  cases i with
  | parmove ss ds it ft =>
      simp only [eliminateInstruction] at hy
      split at hy
      · cases hy
      · rename_i s d hp
        rw [List.mem_singleton] at hy
        subst hy
        have hm : (s, d) ∈ (ss.zip ds).filter fun (source, destination) =>
            A.contains destination || fixedStack f source := by rw [hp]; simp
        have hz := (List.mem_filter.1 hm).1
        refine ⟨fun x hx => ?_, fun h => h.elim⟩
        simp only [xtlDefs, List.mem_singleton] at hx
        subst hx
        exact (List.of_mem_zip hz).2
      · rw [List.mem_singleton] at hy
        subst hy
        refine ⟨fun x hx => ?_, fun h => h.elim⟩
        simp only [xtlDefs, List.mem_map] at hx
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
        exact (List.of_mem_zip (List.mem_filter.1 hab).1).2
  | builtin e args res =>
      cases e <;> simp only [eliminateInstruction, List.mem_singleton] at hy <;> subst hy <;>
        exact ⟨fun x hx => by simpa [xtlDefs] using hx, id⟩
  | move a d =>
      simp only [eliminateInstruction] at hy
      split at hy
      · rw [List.mem_singleton] at hy; subst hy; exact ⟨fun _ h => h, id⟩
      · cases hy
  | op o a d =>
      simp only [eliminateInstruction] at hy
      split at hy
      · rw [List.mem_singleton] at hy; subst hy; exact ⟨fun _ h => h, id⟩
      · cases hy
  | load c a as d =>
      simp only [eliminateInstruction] at hy
      split at hy
      · rw [List.mem_singleton] at hy; subst hy; exact ⟨fun _ h => h, id⟩
      · cases hy
  | _ =>
      simp only [eliminateInstruction, List.mem_singleton] at hy
      subst hy; exact ⟨fun _ h => h, id⟩

theorem elim_defs (f : XFunction) :
    ∀ (is : List XInstruction) (A : IndexSet), ∀ y ∈ eliminateBlock f is A,
      ∃ y0 ∈ is, (∀ x ∈ xtlDefs y, x ∈ xtlDefs y0) ∧ (IsExit y → IsExit y0)
  | [], A, y, hy => by simp [eliminateBlock] at hy
  | i :: is, A, y, hy => by
      unfold eliminateBlock at hy
      rw [List.foldr_cons] at hy
      rcases List.mem_append.1 hy with hy | hy
      · exact ⟨i, List.mem_cons_self .., elimInstr_defs f i _ hy⟩
      · obtain ⟨y0, hy0, h⟩ := elim_defs f is A y hy
        exact ⟨y0, List.mem_cons_of_mem _ hy0, h⟩

theorem liveBefore_lower (f : XFunction) (ins : XInstruction) (S : IndexSet) (x : Nat)
    (hx : x ∈ S) (hk : ¬ LKill ins x) : x ∈ liveBefore f ins S := by
  cases ins with
  | builtin e args res =>
      cases e <;> simp only [liveBefore, mem_addUses, mem_setRemove, LKill] at hk ⊢ <;> grind
  | _ =>
      simp only [liveBefore, LKill] at hk ⊢
      repeat' split
      all_goals
        try simp only [mem_addUses, mem_setRemove, mem_insert', mem_erase', mem_setOfList]
        grind

theorem foldr_lower (f : XFunction) (x : Nat) :
    ∀ (is : List XInstruction) (S : IndexSet), x ∈ S → (∀ y ∈ is, ¬ LKill y x) →
      x ∈ is.foldr (liveBefore f) S
  | [], _, hx, _ => hx
  | i :: is, T, hx, hk => by
      rw [List.foldr_cons]
      exact liveBefore_lower f i _ x (foldr_lower f x is T hx fun y hy => hk y (List.mem_cons_of_mem _ hy))
        (hk i (List.mem_cons_self ..))

theorem lkill_cases {y : XInstruction} {x : Nat} (h : LKill y x) : x ∈ xtlDefs y ∨ IsExit y := by
  cases y <;> simp_all [LKill, xtlDefs, IsExit]

theorem elimInstr_keep (f : XFunction) (i : XInstruction) (A : IndexSet) (x : Nat)
    (hwf : LivenessSound.ParmoveWF i) (hk : LKill i x) (hne : ¬ IsExit i) (hx : x ∈ A) :
    ∃ y ∈ eliminateInstruction f i A, x ∈ xtlDefs y := by
  have hc : A.contains x = true := mem_iff_contains'.2 hx
  cases i with
  | move a d =>
      simp only [LKill] at hk; subst hk
      simp only [eliminateInstruction, hc, Bool.true_or, ↓reduceIte]
      exact ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | op o a d =>
      simp only [LKill] at hk; subst hk
      simp only [eliminateInstruction, hc, ↓reduceIte]
      exact ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | load c a as d =>
      simp only [LKill] at hk; subst hk
      simp only [eliminateInstruction, hc, ↓reduceIte]
      exact ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | parmove ss ds it ft =>
      simp only [LKill] at hk
      simp only [LivenessSound.ParmoveWF] at hwf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hk
      have hzip : (ss[n]'(by omega), ds[n]) ∈ ss.zip ds := by
        rw [List.mem_iff_getElem?]
        exact ⟨n, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem (by omega : n < ss.length),
          List.getElem?_eq_getElem hn]⟩
      have hmem : (ss[n]'(by omega), ds[n]) ∈ (ss.zip ds).filter fun (source, destination) =>
          A.contains destination || fixedStack f source := by
        refine List.mem_filter.2 ⟨hzip, ?_⟩
        simp [hc]
      simp only [eliminateInstruction]
      split
      · rename_i hp; rw [hp] at hmem; cases hmem
      · rename_i a b hp
        rw [hp, List.mem_singleton, Prod.mk.injEq] at hmem
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp [xtlDefs, hmem.2]
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [xtlDefs, List.mem_map]
        exact ⟨_, hmem, rfl⟩
  | builtin e args res =>
      simp only [LKill] at hk
      cases e <;> simp only [eliminateInstruction] <;>
        exact ⟨_, List.mem_singleton_self _, by simpa [xtlDefs] using hk⟩
  | call sg tg args res =>
      simp only [LKill] at hk
      simp only [eliminateInstruction]
      exact ⟨_, List.mem_singleton_self _, by simpa [xtlDefs] using hk⟩
  | reload a d =>
      simp only [LKill] at hk; subst hk
      simp only [eliminateInstruction]
      exact ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | spill a d =>
      simp only [LKill] at hk; subst hk
      simp only [eliminateInstruction]
      exact ⟨_, List.mem_singleton_self _, by simp [xtlDefs]⟩
  | tailcall => exact (hne (by simp [IsExit])).elim
  | ret => exact (hne (by simp [IsExit])).elim
  | store => simp [LKill] at hk
  | branch => simp [LKill] at hk
  | cond => simp [LKill] at hk
  | jumptable => simp [LKill] at hk

/-- Dead-code elimination keeps a definition of a variable live at the end of a block that the
block defines. -/
theorem elim_keep (f : XFunction) (x : Nat) :
    ∀ (is : List XInstruction) (A : IndexSet), (∀ y ∈ is, LivenessSound.ParmoveWF y ∧ ¬ IsExit y) →
      x ∈ A → (∃ y ∈ is, LKill y x) → ∃ y ∈ eliminateBlock f is A, x ∈ xtlDefs y
  | [], _, _, _, ⟨_, hy, _⟩ => by cases hy
  | i :: is, A, hw, hx, hk => by
      unfold eliminateBlock
      rw [List.foldr_cons]
      by_cases hr : ∃ y ∈ is, LKill y x
      · obtain ⟨y, hy, hxy⟩ := elim_keep f x is A (fun y hy => hw y (List.mem_cons_of_mem _ hy)) hx hr
        exact ⟨y, List.mem_append_right _ hy, hxy⟩
      · have hki : LKill i x := by
          obtain ⟨y, hy, hky⟩ := hk
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hky
          · exact absurd ⟨y, hy, hky⟩ hr
        have hlive := foldr_lower f x is A hx fun y hy hky => hr ⟨y, hy, hky⟩
        rw [← LivenessSound.eliminateBlock_fst] at hlive
        obtain ⟨y, hy, hxy⟩ := elimInstr_keep f i _ x (hw i (List.mem_cons_self ..)).1 hki
          (hw i (List.mem_cons_self ..)).2 hlive
        exact ⟨y, List.mem_append_left _ hy, hxy⟩

end Elim

/-! ## Edges of the dead-code-eliminated first XTL -/

section Edge

open EntryLiveRoots SpillLiveness

/-- **Currency across an edge**, premise-free. -/
theorem edgeCurrent (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    EdgeCurrent cfg context f := by
  intro t origin ht ho p b0 hb0 j hj v hcur
  have htsrc : t.source = f := (ShapeWebsProof.trace_parts ht).choose_spec.choose_spec.2.2.2.2
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := SpillLiveness.trace_initial ht
  have hwt := RTLtyping.type_function_correct cfg f _ htypes
  obtain ⟨hwf0, -, hpred0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨hpost0, -, -⟩ := LivenessSound.trace_liveness cfg context f t ht hpred0
  have hcl := cfgClosed_of_wt cfg f _ hwt
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  obtain ⟨R, P, I0, entry, locations, code0, hsplit, hfind, hbsize, hentry0, -, hlast0, -,
    -, -, -, hshape, -, -⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, hI'⟩ := hsplit
  subst hR
  subst hP
  subst hI'
  obtain ⟨e, hIe, he, hsr⟩ := splitLiveRanges_unfold hsplitT
  have hst := SplitStable.splitRanges_stable f types instrs (compactIndices instrs) e
  rw [hsr] at hst
  obtain ⟨-, hstab, hpar⟩ := hst
  have hfacts := splitRanges_spec f types instrs (compactIndices instrs) e
  rw [hsr] at hfacts
  have hmemE : ∀ q ∈ instrs.toList, q ∈ Lib.Maps.PTree.elements f.fn_code := by
    intro q hq; rw [hIe, List.toList_toArray] at hq; exact hq
  have hmemI : ∀ q ∈ Lib.Maps.PTree.elements f.fn_code, q ∈ instrs.toList := by
    intro q hq; rw [hIe, List.toList_toArray]; exact hq
  -- a variable with a key is owned by it
  have hlab : ∀ x k, k ∈ origin[x]?.getD [] → owner x = some k := by
    intro x k hk
    cases hox : origin[x]? with
    | none => rw [hox] at hk; cases hk
    | some l =>
      rw [hox, Option.getD_some] at hk
      rcases EntryObligation.origin_sound ho x l hox with rfl | ⟨k', rfl, m, hm, i, hi, rfl⟩
      · cases hk
      · rw [List.mem_singleton] at hk
        subst hk
        rw [RangeOrigins.owner_rangeRoot hown]
        exact EntryLayoutProof.rangeOf_owner hown hgood hm hi
  obtain ⟨⟨k, i, hok, hbi, hri⟩, hlive⟩ := hcur
  have hbi' : (entryOf t.ranges j).before[k]? = some i := hbi
  have hvk : origin[v]?.getD [] = [k] := by rw [hok]; rfl
  have hown_v : owner v = some k := hlab v k (by rw [hvk]; exact List.mem_singleton_self _)
  rw [eliminateDeadCode_blocks] at hb0
  obtain ⟨bX, hbX, rfl⟩ := Option.map_eq_some_iff.1 hb0
  have hpX : p < instrs.size + 1 := hbsize ▸ (Array.getElem?_eq_some_iff.1 hbX).1
  by_cases hpI : p = instrs.size
  · -- the entry block
    subst hpI
    rw [hlast0] at hbX
    cases hbX
    have hnone : ∀ ins, Lib.Maps.PTree.get (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
        (1 + instrs.foldl (fun highest pair => max highest (regKey pair.1)) 0)) f.fn_code ≠ some ins := by
      intro ins hg
      obtain ⟨q, hq, hqe⟩ := List.getElem_of_mem (hmemI _ (Lib.Maps.PTree.elements_correct_proof _ _ hg))
      have hq' : q < instrs.size := by rw [← Array.length_toList]; exact hq
      have hmax := foldl_max_ge instrs q hq'
      have hk1 : instrs[q].1 = Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat
          (1 + instrs.foldl (fun highest pair => max highest (regKey pair.1)) 0) := by
        have := congrArg Prod.fst hqe
        exact this
      rw [hk1] at hmax
      unfold regKey at hmax
      change Foundation.Numbers.Rocq.Coq.posToNat (Foundation.Numbers.Rocq.Coq.posOfNat _) ≤ _ at hmax
      rw [Foundation.Numbers.Rocq.Coq.posToNat_posOfNat (by omega)] at hmax
      omega
    refine ⟨fun hne => absurd hentry0.symm hne, ?_, fun ins hget => ?_⟩
    rotate_left
    · rw [htsrc] at hget
      exact (hnone ins hget).elim
    have hjE : j = entry := by simpa [eliminatedBlock] using hj
    subst hjE
    have hnd : (instrs.toList.map fun q => regKey q.1).Nodup := by
      have hnodup : (instrs.toList.map Prod.fst).Nodup := by
        rw [hIe]; exact nodup_of_norepet (Lib.Maps.PTree.elements_keys_norepet f.fn_code)
      have hq : instrs.toList.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hnodup
      exact List.Pairwise.map (R := fun (a b : RTL.node × RTL.instruction) => a.1 ≠ b.1)
        (S := fun x y : Nat => x ≠ y) (fun q => regKey q.1)
        (fun a b hab => (fun he => hab (regKey_inj he) : regKey a.1 ≠ regKey b.1)) hq
    obtain ⟨hev, hek⟩ := compactIndices_get instrs hnd _ e he
    obtain ⟨hjL, hjP, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
    have hej : e = j := by
      have hl1 : e < (instrs.toList.map fun q => regKey q.1).length := by simpa using hev
      have hl2 : j < (instrs.toList.map fun q => regKey q.1).length := by simpa using hjL
      refine (List.Nodup.getElem_inj (hi := hl1) (hj := hl2) hnd).1 ?_
      simp only [List.getElem_map, Array.getElem_toList]
      rw [hek]
      simp only [Array.getElem_toList, beq_iff_eq] at hjP
      exact hjP.symm
    subst hej
    intro y hy d hd hne k' hk' hk'v
    rw [hvk, List.mem_singleton] at hk'v
    subst hk'v
    obtain ⟨y0, hy0, hdd, -⟩ := elim_defs _ _ _ y hy
    have hd0 := hdd d hd
    have hdest : d ∈ f.fn_params.map fun r =>
        rangeRoot t.ranges.parents ((t.parameters[regKey r]?).getD 0) := by
      rcases List.mem_append.1 hy0 with hy0 | hy0
      · rcases hshape with ⟨-, rfl⟩ | ⟨x', y', -, hy', rfl⟩ | ⟨-, it, ft, rfl⟩
        · cases hy0
        · split at hy0
          · cases hy0
          · rw [List.mem_singleton] at hy0
            subst hy0
            simp only [xtlDefs, List.mem_singleton] at hd0
            rw [hy', hd0]; exact List.mem_singleton_self _
        · rw [List.mem_singleton] at hy0
          subst hy0
          exact hd0
      · rw [List.mem_singleton] at hy0
        subst hy0
        simp [xtlDefs] at hd0
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hdest
    obtain ⟨ip, hip⟩ := splitLiveRanges_params hsplitT r hr
    have hod := hlab _ k' hk'
    rw [hip, Option.getD_some, RangeOrigins.owner_rangeRoot hown, hgood _ _ hip] at hod
    cases hod
    rw [hip, Option.getD_some, hpar _ ip i hip hbi', hri] at hne
    exact hne rfl
  · -- a block of an RTL instruction
    have hp : p < instrs.size := by omega
    obtain ⟨R', P', I', hs', -, hblk⟩ := buildXTL_blocks hinit
    rw [hsplitT] at hs'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
    obtain ⟨rfl, rfl, rfl⟩ := hs'
    obtain ⟨b', t1, code, t1', hb', hsrcp, hcode, hsucc, hbinv, hpre1, hrun, -⟩ := hblk p hp
    rw [hbX] at hb'
    cases hb'
    have hkd := makeBlock_kd hbinv hrun
    have hPt : Prefix t1.variables t1'.variables := by
      have := g_makeBlock t1.variables cfg f.fn_sig types t.ranges (entryOf t.ranges p) instrs[p].2
      unfold Pres at this
      exact (this t1 ⟨hbinv, Prefix.refl _⟩ code t1' hrun).2
    have hdef : ∀ y ∈ (eliminatedBlock t.initial t.initialLiveness p bX).instructions,
        ∀ x ∈ xtlDefs y, owner x = none ∨ ∃ r, x = defV t.ranges (entryOf t.ranges p) r := by
      intro y hy x hx
      obtain ⟨y0, hy0, hd, -⟩ := elim_defs _ _ _ y hy
      rw [hcode] at hy0
      rcases hkd.1 y0 hy0 x (hd x hx) with hg | hr
      · exact .inl (owner_none_of_Gs hown hpre1 hPt hg)
      · exact .inr hr
    have howner0 : owner 0 = none := by
      have h0 : machineIndex .AX = 0 := by decide
      have := owner_none_of_Gs hown hpre1 hPt (Gs.machine hbinv hPt .AX)
      rwa [h0] at this
    have hKF : ∀ r x k', x = defV t.ranges (entryOf t.ranges p) r → owner x = some k' →
        ∃ id, (entryOf t.ranges p).definitions[k']? = some id ∧ rangeRoot t.ranges.parents id = x := by
      intro r x k' hx hox
      unfold defV at hx
      cases hd : (entryOf t.ranges p).definitions[regKey r]? with
      | none =>
          rw [hd, Option.getD_none] at hx
          rw [hx, RangeOrigins.owner_rangeRoot hown, howner0] at hox
          cases hox
      | some id =>
          rw [hd, Option.getD_some] at hx
          have h1 : owner id = some (regKey r) := (hown.entries p).2.2.2 _ _ hd
          rw [hx, RangeOrigins.owner_rangeRoot hown, h1] at hox
          cases hox
          exact ⟨id, hd, hx.symm⟩
    have hj' : j ∈ (entryOf t.ranges p).successors := by rw [← hsucc]; exact hj
    obtain ⟨ja, hja, hrja⟩ := (hstab p).1 j hj' k i hbi'
    have hva : v ∈ t.initialLiveness.after[p]?.getD {} :=
      (hpost0 p bX hbX).1 j (by rw [hsucc]; exact hj') v (mem_iff_contains'.1 hlive)
    have hmem : bX ∈ t.initial.blocks.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hbX
    have hwfb : ∀ q ∈ bX.instructions, LivenessSound.ParmoveWF q := fun q hq =>
      parmoveWF_of_wf ((hwf0.2 bX hmem).2 q hq)
    have hnoexit : ∀ c ∈ bX.instructions, ¬ IsExit c := by
      intro c hc hex
      rw [hcode] at hc
      have hnil := hkd.2 c hc hex
      have hEF := (hfacts.facts p hp).2.2
      rw [hnil] at hEF
      have hj2 := hj'
      rw [hEF] at hj2
      exact List.not_mem_nil (show j ∈ ([] : List Nat) from hj2)
    refine ⟨fun _ => ?_, ?_, ?_⟩
    · by_cases hk : ∃ y ∈ (eliminatedBlock t.initial t.initialLiveness p bX).instructions, LKill y v
      · obtain ⟨y, hy, hky⟩ := hk
        rcases lkill_cases hky with hd | hx
        · exact .inr ⟨y, hy, hd⟩
        · exfalso
          obtain ⟨y0, hy0, -, hex⟩ := elim_defs _ _ _ y hy
          rw [hcode] at hy0
          have hnil := hkd.2 y0 hy0 (hex hx)
          have hEF := (hfacts.facts p hp).2.2
          rw [hnil] at hEF
          rw [hEF] at hj'
          exact List.not_mem_nil (show j ∈ ([] : List Nat) from hj')
      · have hk' : ∀ y ∈ (eliminatedBlock t.initial t.initialLiveness p bX).instructions, ¬ LKill y v :=
          fun y hy hky => hk ⟨y, hy, hky⟩
        have hfold := foldr_lower t.initial v _ _ hva hk'
        have hb := (hpost0 p bX hbX).2 v (eliminateBlock_sub _ _ _ hwfb v hfold)
        obtain ⟨i0, h0, hr0⟩ :=
          (live_roots hinit hsplitT hL0 hpost0 hcl hown p hp v k hown_v).1 hb
        exact .inl ⟨⟨k, i0, hok, h0, hr0⟩, mem_iff_contains'.2 hb⟩
    · intro y hy d hd hne k' hk' hk'v
      rw [hvk, List.mem_singleton] at hk'v
      subst hk'v
      have hod := hlab d k' hk'
      rcases hdef y hy d hd with h0 | ⟨r, hr⟩
      · rw [h0] at hod; cases hod
      · obtain ⟨id, hid, hrid⟩ := hKF r d k' hr hod
        have hc := (hstab p).2.2.1 k' id ja hid hja
        exact hne (hrid.symm.trans (hc.trans (hrja.trans hri)))
    · intro ins hget k' hk' hcd
      rw [hvk, List.mem_singleton] at hk'
      subst hk'
      rw [htsrc] at hget
      change Lib.Maps.PTree.get bX.source f.fn_code = some ins at hget
      rw [hsrcp] at hget
      have hI2 : Lib.Maps.PTree.get instrs[p].1 f.fn_code = some instrs[p].2 :=
        Lib.Maps.PTree.elements_complete_proof _ _ _ (hmemE _ (Array.getElem_mem_toList ..))
      rw [hI2] at hget
      cases hget
      unfold closedDefs at hcd
      split at hcd
      · cases hcd
      rename_i hsm
      obtain ⟨r, hr, hrk⟩ := List.mem_map.1 hcd
      have hdc := (hfacts.facts p hp).2.1 r hr
      have hs' : ((entryOf t.ranges p).definitions[regKey r]?).isSome = true := by
        rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hdc
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp hs'
      have hdv : defV t.ranges (entryOf t.ranges p) r = v := by
        unfold defV
        rw [hid, Option.getD_some, (hstab p).2.2.1 _ id ja (hrk ▸ hid) hja, hrja, hri]
      rcases makeBlock_kill hbinv hrun r hr with ⟨c, hc, hkc⟩ | hsm' | ⟨r', hr', hne', heq⟩
      · rw [hdv] at hkc
        rw [← hcode] at hc
        exact elim_keep t.initial v bX.instructions _ (fun y hy => ⟨hwfb y hy, hnoexit y hy⟩) hva
          ⟨c, hc, hkc⟩
      · exact absurd hsm' hsm
      · exfalso
        rw [hdv] at heq
        have hou : owner (useV t.ranges (entryOf t.ranges p) r') = owner v := by rw [heq]
        rw [hown_v] at hou
        unfold useV at hou
        cases hu : (entryOf t.ranges p).before[regKey r']? with
        | none =>
            rw [hu, Option.getD_none, RangeOrigins.owner_rangeRoot hown, howner0] at hou
            cases hou
        | some u =>
            rw [hu, Option.getD_some, RangeOrigins.owner_rangeRoot hown,
              (hown.entries p).1 _ _ hu] at hou
            cases hou
            exact hne' (regKey_inj hrk.symm)

end Edge

end CompCert4Lean.Allocator.Complete.StartCurrentProof
