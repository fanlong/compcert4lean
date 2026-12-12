import CompCert4Lean.Allocator.EntryBlockProof
import CompCert4Lean.Allocator.SplitStable
import CompCert4Lean.Allocator.BuiltinFacts

/-!
# Live parameter ranges at the entry (E4)

* `buildXTL_blocks`: block `k < instructions.size` of `buildXTL`'s output is `makeBlock`'s code
  for instruction `k` and live-range entry `k`, with that entry's successors.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.EntryLiveRoots

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof

/-! ## Block index -/

theorem run_pushLoopS {β γ : Type} :
    ∀ (L : List Nat) (g : (a : Nat) → a ∈ L → BuildM γ) (mk : (a : Nat) → a ∈ L → γ → β)
      (init r : Array β) (s s' : BuildState),
      (∀ a h w, Pres (GrowInv w) (g a h)) → BInv s →
      (forIn' L init fun a h acc => do
          let c ← g a h
          pure (ForInStep.yield (acc.push (mk a h c)))).run s = .ok (r, s') →
      Prefix s.variables s'.variables ∧
      ∀ k (hk : k < L.length), ∃ t c t', BInv t ∧ Prefix s.variables t.variables ∧
        (g L[k] (List.getElem_mem hk)).run t = .ok (c, t') ∧ Prefix t'.variables s'.variables ∧
        r[init.size + k]? = some (mk L[k] (List.getElem_mem hk) c)
  | [], g, mk, init, r, s, s', _, _, h => by
      simp only [List.forIn'_nil] at h
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨Prefix.refl _, fun k hk => by simp at hk⟩
  | a :: L, g, mk, init, r, s, s', hg, hs, h => by
      rw [List.forIn'_cons] at h
      obtain ⟨step, s1, h1, h⟩ := run_bind h
      obtain ⟨c, s0, h0, h1⟩ := run_bind h1
      obtain ⟨rfl, rfl⟩ := run_pure h1
      dsimp only at h
      have hG := hg a (List.mem_cons_self ..) s.variables
      unfold Pres at hG
      obtain ⟨hb0, hp0⟩ := hG s ⟨hs, Prefix.refl _⟩ c s1 h0
      obtain ⟨-, hkeep, -⟩ := run_pushLoop L _ _ _ r s1 s' h
      obtain ⟨hP, hnew⟩ := run_pushLoopS L (fun a h => g a (List.mem_cons_of_mem _ h))
        (fun a h => mk a (List.mem_cons_of_mem _ h)) _ r s1 s' (fun a h w => hg a _ w) hb0 h
      refine ⟨hp0.trans hP, fun k hk => ?_⟩
      cases k with
      | zero =>
          refine ⟨s, c, s1, hs, Prefix.refl _, h0, hP, ?_⟩
          rw [Nat.add_zero, hkeep _ (by simp), Array.getElem?_push]; simp
      | succ k =>
          obtain ⟨t, c', t', a1, a2, a3, a4, a5⟩ := hnew k (by simpa using hk)
          refine ⟨t, c', t', a1, hp0.trans a2, a3, a4, ?_⟩
          rw [Array.size_push] at a5
          rw [show init.size + (k + 1) = init.size + 1 + k by omega]
          exact a5

/-- **Block index.** -/
theorem buildXTL_blocks {cfg : Config.CompilerConfig} {src : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} (h : buildXTL cfg src types = .ok X) :
    ∃ (R : RangeState) (P : IndexMap) (I : Array (RTL.node × RTL.instruction)),
      splitLiveRanges src types = .ok (R, P, I) ∧ X.blocks.size = I.size + 1 ∧
      ∀ k (hk : k < I.size), ∃ (b : XBlock) (t : BuildState) (code : List XInstruction) (t' : BuildState),
        X.blocks[k]? = some b ∧ b.source = I[k].1 ∧ b.instructions = code ∧
        b.successors = (entryOf R k).successors ∧ BInv t ∧ Prefix R.variables t.variables ∧
        (makeBlock cfg src.fn_sig types R (entryOf R k) I[k].2).run t = .ok (code, t') ∧
        Prefix t'.variables X.variables := by
  obtain ⟨R0, P0, I0, entry, locations, code0, hsplit0, -, hbsize, -⟩ := buildXTL_entry h
  unfold buildXTL at h
  obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
  obtain ⟨R, P, I⟩ := r
  have hV := splitLiveRanges_ext hr
  dsimp only at h
  obtain ⟨a, hx, h⟩ := ex_bind_eq_ok h
  obtain ⟨blocks, st⟩ := a
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [hr] at hsplit0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit0
  obtain ⟨rfl, rfl, rfl⟩ := hsplit0
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at hx
  obtain ⟨loopBlocks, s1, h1, hx⟩ := run_bind hx
  obtain ⟨hP1, hnew⟩ := run_pushLoopS _ _ _ _ _ _ _ (fun _ _ w => g_makeBlock ..) (binv_init hV) h1
  have hloop := run_pushLoop _ _ _ _ _ _ _ h1
  obtain ⟨hlsize, -, -⟩ := hloop
  simp only [List.length_range', Std.Legacy.Range.size, Array.size_empty, Nat.zero_add, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, List.getElem_range', Nat.one_mul] at hlsize hnew
  split at hx
  · rename_i entry hentry
    obtain ⟨locations, s2, h2, hx⟩ := run_bind hx
    obtain ⟨code, s3, h3, hx⟩ := run_bind hx
    obtain ⟨rfl, rfl⟩ := run_pure hx
    obtain ⟨-, hp2, -, -⟩ := run_fixedPairs _ (inv_pushLoop _ _ _ _ _ _ _
      (fun _ _ => g_makeBlock ..) h1 ⟨binv_init hV, Prefix.refl _⟩).1 h2
    obtain ⟨-, hp3, -⟩ := run_parallel _ _ h3
    refine ⟨R, P, I, hr, hbsize, fun k hk => ?_⟩
    obtain ⟨t, c, t', a1, a2, a3, a4, a5⟩ := hnew k hk
    have hks : k < loopBlocks.size := by omega
    simp only [Array.getElem?_push, Array.size_modify, Nat.ne_of_lt hks, ↓reduceIte,
      Array.getElem?_modify, Nat.zero_add] at a5 ⊢
    rw [a5]
    split
    all_goals exact ⟨_, t, c, t', rfl, rfl, rfl, rfl, a1, a2, a3, a4.trans (hp2.trans hp3)⟩
  · exact (run_throw hx).elim

/-! ## Uses and kills of a block -/

section UK

open SpillLiveness

/-- The root `makeBlock` reads for register `r`. -/
def useV (R : RangeState) (info : RangeInfo) (r : reg) : Nat :=
  rangeRoot R.parents ((info.before[regKey r]?).getD 0)

/-- The root `makeBlock` writes for register `r`. -/
def defV (R : RangeState) (info : RangeInfo) (r : reg) : Nat :=
  rangeRoot R.parents ((info.definitions[regKey r]?).getD 0)

/-- A variable created during the run from `s` to `s'`, or fixed. -/
def Gs (s s' : BuildState) (x : Nat) : Prop :=
  s.variables.size ≤ x ∨ ∃ l, fixedAt s'.variables x = some l

theorem Gs.mono {s s1 s2 s' : BuildState} (h1 : Prefix s.variables s1.variables)
    (h2 : Prefix s2.variables s'.variables) {x : Nat} (h : Gs s1 s2 x) : Gs s s' x :=
  h.elim (fun h => .inl (Nat.le_trans h1.1 h)) (fun ⟨l, hl⟩ => .inr ⟨l, h2.fixedAt hl⟩)

theorem Gs.machine {s s' : BuildState} (hs : BInv s) (hp : Prefix s.variables s'.variables)
    (m : X86.Machregs.mreg) : Gs s s' (machineIndex m) := by
  obtain ⟨_, _, _, _, _, hm⟩ := hs
  exact .inr ⟨_, hp.fixedAt (hm m).2⟩

theorem moveList_mem {a b : List Nat} {r : List XInstruction} (h : moveList a b = .ok r) :
    a.length = b.length ∧
    (∀ c ∈ r, ∃ x y, (x, y) ∈ a.zip b ∧ x ≠ y ∧ c = .move x y) ∧
    (∀ x y, (x, y) ∈ a.zip b → x ≠ y → XInstruction.move x y ∈ r) := by
  unfold moveList at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hc
    have hlen : a.length = b.length := by simpa using hc
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨hlen, fun c hc => ?_, fun x y hxy hne => ?_⟩
    · obtain ⟨⟨x, y⟩, hp, hc⟩ := List.mem_filterMap.mp hc
      by_cases he : x = y
      · simp [he] at hc
      · simp [he] at hc
        exact ⟨x, y, hp, he, hc.symm⟩
    · exact List.mem_filterMap.mpr ⟨(x, y), hxy, by simp [hne]⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem luse_move {x y z : Nat} (h : LUse (.move x y) z) : z = x := by
  simpa [LUse, instructionUses] using h

theorem lkill_move (x y : Nat) : LKill (.move x y) y := rfl

/-- What `parallel` reads and writes. -/
theorem parallel_uk {a b : List Nat} {s s' : BuildState} {code : List XInstruction}
    (h : (parallel a b).run s = .ok (code, s')) :
    Prefix s.variables s'.variables ∧ (∀ c ∈ code, ∀ z, LUse c z → z ∈ a) ∧
      (∀ y ∈ b, (∃ c ∈ code, LKill c y) ∨ y ∈ a) := by
  obtain ⟨hlen, hp, hshape⟩ := run_parallel a b h
  refine ⟨hp, ?_, ?_⟩
  · intro c hc z hz
    rcases hshape with ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
    · cases hc
    · split at hc
      · cases hc
      · simp at hc; subst hc; simp [luse_move hz]
    · simp at hc; subst hc; simpa [LUse, instructionUses] using hz
  · intro y hy
    rcases hshape with ⟨rfl, rfl⟩ | ⟨x, y', rfl, rfl, rfl⟩ | ⟨-, it, ft, rfl⟩
    · have : b = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst this; cases hy
    · simp at hy; subst hy
      by_cases he : x = y
      · exact .inr (by simp [he])
      · exact .inl ⟨_, by simp [he], lkill_move x y⟩
    · exact .inl ⟨_, List.mem_singleton_self _, hy⟩

theorem constrainRegisters_mem : ∀ (vs : List Nat) (cs : List (Option X86.Machregs.mreg)) (v : Nat),
    v ∈ constrainRegisters vs cs → v ∈ vs ∨ ∃ m, v = machineIndex m
  | [], _, v, h => by simp [constrainRegisters] at h
  | _ :: _, [], v, h => .inl (by simpa [constrainRegisters] using h)
  | x :: vs, c :: cs, v, h => by
      simp only [constrainRegisters, List.mem_cons] at h
      rcases h with rfl | h
      · cases c with
        | none => exact .inl (by simp)
        | some m => exact .inr ⟨m, rfl⟩
      · rcases constrainRegisters_mem vs cs v h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

theorem run_liftM' {α : Type} {e : Except String α} {b : α} {s s' : BuildState}
    (h : (liftM e : BuildM α).run s = .ok (b, s')) : e = .ok b ∧ s' = s := by
  cases e <;> simp [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, Except.bind, bind,
    pure, Except.pure] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem mem_fixed_of_fixedPairs {L : List (rpair loc)} {s s' : BuildState} {vs : List Nat}
    (hs : BInv s) (h : (fixedPairs L).run s = .ok (vs, s')) :
    ∀ v ∈ vs, ∃ l, fixedAt s'.variables v = some l := by
  obtain ⟨hlen, -, -, hall⟩ := run_fixedPairs L hs h
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨l, w, -, hw, hf⟩ := hall i (hlen ▸ hi)
  rw [List.getElem?_eq_getElem hi] at hw
  cases hw
  exact ⟨l, hf⟩

/-- The `Iop` tail: argument moves, the operation, the result move and the branch. -/
theorem op_tail {s s' : BuildState} {R : RangeState} {info : RangeInfo} {args : List reg}
    {dst : reg} {op : X86.Op.operation} {succ : RTL.node} {aa : List Nat} {ar : Nat}
    {c1 c2 : List XInstruction}
    (h1 : moveList (args.map (useV R info)) aa = .ok c1) (h2 : moveList [ar] [defV R info dst] = .ok c2)
    (haa : ∀ z ∈ aa, Gs s s' z ∨ ∃ r ∈ args, z = useV R info r)
    (har : ar = defV R info dst ∨ Gs s s' ar) :
    (∀ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], ∀ x, LUse c x →
      Gs s s' x ∨ ∃ r ∈ args, x = useV R info r) ∧
    ((∃ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], LKill c (defV R info dst)) ∨
      ∃ r' ∈ args, defV R info dst = useV R info r') := by
  obtain ⟨-, m1, -⟩ := moveList_mem h1
  obtain ⟨-, m2, k2⟩ := moveList_mem h2
  refine ⟨fun c hc x hx => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with ((hc | rfl) | hc) | rfl
    · obtain ⟨a, b, hab, -, rfl⟩ := m1 c hc
      have := luse_move hx; subst this
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip hab).1
      exact .inr ⟨r, hr, rfl⟩
    · exact haa x (by simpa [LUse, instructionUses] using hx)
    · obtain ⟨a, b, hab, hne, rfl⟩ := m2 c hc
      have := luse_move hx; subst this
      simp at hab
      obtain ⟨rfl, rfl⟩ := hab
      exact .inl (har.resolve_left hne)
    · simp [LUse, instructionUses] at hx
  · left
    by_cases he : ar = defV R info dst
    · exact ⟨.op op aa ar, by simp, he.symm⟩
    · exact ⟨.move ar (defV R info dst), by simp [k2 ar _ (by simp) he], rfl⟩

theorem makeBlock_uk {cfg : Config.CompilerConfig} {sg : signature} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} {ins : RTL.instruction} {s s' : BuildState}
    {code : List XInstruction} (hs : BInv s)
    (h : (makeBlock cfg sg types R info ins).run s = .ok (code, s')) :
    (∀ r ∈ RTL.instr_uses ins, info.before.contains (regKey r) = true) ∧
    (∀ c ∈ code, ∀ x, LUse c x → Gs s s' x ∨ ∃ r ∈ RTL.instr_uses ins, x = useV R info r) ∧
    (∀ r ∈ (RTL.instr_defs ins).toList, (∃ c ∈ code, LKill c (defV R info r)) ∨
      ∃ r' ∈ RTL.instr_uses ins, defV R info r = useV R info r') := by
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
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  refine ⟨hchk.1, ?_⟩
  cases ins
  all_goals try dsimp only at h
  case Inop =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
    simp at hc; subst hc; simp [LUse, instructionUses] at hx
  case Iload chunk addr args dst succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun r hr => ?_⟩
    · simp at hc
      rcases hc with rfl | rfl
      · simp only [LUse, instructionUses, List.mem_map] at hx
        obtain ⟨r, hr, rfl⟩ := hx
        exact .inr ⟨r, hr, rfl⟩
      · simp [LUse, instructionUses] at hx
    · simp [RTL.instr_defs] at hr; subst hr
      exact .inl ⟨_, List.mem_cons_self .., rfl⟩
  case Istore chunk addr args src succ =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
    simp at hc
    rcases hc with rfl | rfl
    · simp only [LUse, instructionUses, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨r, hr, rfl⟩
      · exact .inr ⟨src, by simp [RTL.instr_uses], rfl⟩
      · exact .inr ⟨r, by simp [RTL.instr_uses, hr], rfl⟩
    · simp [LUse, instructionUses] at hx
  case Icond cond args s1 s2 =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
    simp at hc; subst hc
    simp only [LUse, instructionUses, List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact .inr ⟨r, hr, rfl⟩
  case Ijumptable arg tbl =>
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
    simp at hc; subst hc
    simp only [LUse, instructionUses, List.mem_singleton] at hx
    exact .inr ⟨arg, by simp [RTL.instr_uses], hx⟩
  case Ireturn res =>
    cases res with
    | none =>
        obtain ⟨rfl, rfl⟩ := run_pure h
        refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
        simp at hc; subst hc; simp [LUse, instructionUses] at hx
    | some arg =>
        dsimp only at h
        obtain ⟨m, hm⟩ := resultLocation_eq sg
        rw [hm, pure_bind] at h
        obtain ⟨c1, s1, h1, h⟩ := run_bind h
        obtain ⟨rfl, rfl⟩ := run_pure h
        obtain ⟨-, u1, -⟩ := parallel_uk h1
        refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
        simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · have := u1 c hc x hx
          simp at this; subst this
          exact .inr ⟨arg, by simp [RTL.instr_uses], rfl⟩
        · simp [LUse, instructionUses] at hx; subst hx
          exact .inl (Gs.machine hs hP m)
  case Icall csg callee args dst succ =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨m, hm⟩ := resultLocation_eq csg
    rw [hm, pure_bind] at h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨c2, s3, h3, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, p1, hb1, -⟩ := run_fixedPairs _ hs h1
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨p2, u2, -⟩ := parallel_uk h2
    obtain ⟨p3, u3, k3⟩ := parallel_uk h3
    have huse : ∀ r ∈ args, r ∈ RTL.instr_uses (RTL.Icall csg callee args dst succ) := by
      intro r hr; cases callee <;> simp [RTL.instr_uses, hr]
    refine ⟨fun c hc x hx => ?_, fun r hr => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (u2 c hc x hx)
        exact .inr ⟨r, huse r hr, rfl⟩
      · simp only [LUse, instructionUses, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨l, hl⟩ := hf1 x hx
          exact .inl (.inr ⟨l, (p2.trans p3).fixedAt hl⟩)
        · cases callee with
          | inl r =>
              simp [targetUses] at hx; subst hx
              exact .inr ⟨r, by simp [RTL.instr_uses], rfl⟩
          | inr _ => simp [targetUses] at hx
      · have := u3 c hc x hx
        simp at this; subst this
        exact .inl (Gs.machine hs hP m)
      · simp [LUse, instructionUses] at hx
    · simp [RTL.instr_defs] at hr; subst hr
      left
      rcases k3 (defV R info r) (List.mem_singleton_self _) with ⟨c, hc, hk⟩ | he
      · exact ⟨c, by simp [hc], hk⟩
      · simp at he
        refine ⟨_, List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_singleton_self _))), ?_⟩
        show defV R info r ∈ [machineIndex m]
        simp [he]
  case Itailcall csg callee args =>
    obtain ⟨locs, s1, h1, h⟩ := run_bind h
    obtain ⟨c1, s2, h2, h⟩ := run_bind h
    obtain ⟨rfl, rfl⟩ := run_pure h
    obtain ⟨-, p1, hb1, -⟩ := run_fixedPairs _ hs h1
    have hf1 := mem_fixed_of_fixedPairs hs h1
    obtain ⟨p2, u2, -⟩ := parallel_uk h2
    have huse : ∀ r ∈ args, r ∈ RTL.instr_uses (RTL.Itailcall csg callee args) := by
      intro r hr; cases callee <;> simp [RTL.instr_uses, hr]
    refine ⟨fun c hc x hx => ?_, fun r hr => by simp [RTL.instr_defs] at hr⟩
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (u2 c hc x hx)
      exact .inr ⟨r, huse r hr, rfl⟩
    · simp only [LUse, instructionUses, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨l, hl⟩ := hf1 x hx
        exact .inl (.inr ⟨l, p2.fixedAt hl⟩)
      · cases callee with
        | inl r =>
            simp [targetUses] at hx; subst hx
            exact .inr ⟨r, by simp [RTL.instr_uses], rfl⟩
        | inr _ => simp [targetUses] at hx
  case Iop op args dst succ =>
    split at h
    case h_2 _ a dst' succ' heq =>
      cases heq
      obtain ⟨c1, s1, h1, hrest⟩ := run_bind h
      obtain ⟨hm1, rfl⟩ := run_liftM' h1
      obtain ⟨rfl, rfl⟩ := run_pure hrest
      obtain ⟨-, m1, k1⟩ := moveList_mem hm1
      refine ⟨fun c hc x hx => ?_, fun r hr => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · obtain ⟨x', y', hxy, -, rfl⟩ := m1 c hc
          have := luse_move hx; subst this
          simp at hxy
          exact .inr ⟨a, by simp [RTL.instr_uses], hxy.1⟩
        · simp [LUse, instructionUses] at hx
      · simp [RTL.instr_defs] at hr; subst hr
        by_cases he : useV R info a = defV R info r
        · exact .inr ⟨a, by simp [RTL.instr_uses], he.symm⟩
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
          (∀ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], ∀ x, LUse c x →
            Gs s s' x ∨ ∃ r ∈ RTL.instr_uses (RTL.Iop op args dst succ), x = useV R info r) ∧
          ∀ r ∈ (RTL.instr_defs (RTL.Iop op args dst succ)).toList,
            (∃ c ∈ c1 ++ [XInstruction.op op aa ar] ++ c2 ++ [.branch succ], LKill c (defV R info r)) ∨
              ∃ r' ∈ RTL.instr_uses (RTL.Iop op args dst succ), defV R info r = useV R info r' := by
        intro aa ar c1 c2 hm1 hm2 haa har
        obtain ⟨o1, o2⟩ := op_tail (succ := succ) (op := op) hm1 hm2 haa har
        refine ⟨o1, fun r hr => ?_⟩
        simp [RTL.instr_defs] at hr; subst hr; exact o2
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
    have hAm := (BuiltinFacts.argsMatch_map (useV R info) ra).params
    have hCA := (BuiltinFacts.constrainBuiltinArgs_pin (ra.map (map_builtin_arg (useV R info)))
      (builtinConstraints ef).1).1.params
    have hRm := (BuiltinFacts.resMatch_map (defV R info) rr).params
    have hCR := (BuiltinFacts.constrainBuiltinResult_pin (map_builtin_res (defV R info) rr)
      (builtinConstraints ef).2).1.params
    obtain ⟨-, m1, -⟩ := moveList_mem hm1
    obtain ⟨-, m2, k2⟩ := moveList_mem hm2
    have huse : ∀ y ∈ params_of_builtin_args (ra.map (map_builtin_arg (useV R info))),
        ∃ r ∈ RTL.instr_uses (RTL.Ibuiltin ef ra rr succ), y = useV R info r := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := hAm.mem y hy
      exact ⟨r, hr, rfl⟩
    refine ⟨fun c hc x hx => ?_, fun r hr => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | rfl) | hc) | rfl
      · obtain ⟨a, b, hab, -, rfl⟩ := m1 c hc
        have := luse_move hx; subst this
        exact .inr (huse _ (List.of_mem_zip hab).1)
      · have hx' : x ∈ params_of_builtin_args (constrainBuiltinArgs
            (ra.map (map_builtin_arg (useV R info))) (builtinConstraints ef).1).1 := by
          cases ef <;> first | exact hx | exact False.elim hx
        obtain ⟨y, hy, hp⟩ := hCA.mem x hx'
        rcases hp with rfl | ⟨m, -, rfl⟩
        · exact .inr (huse _ hy)
        · exact .inl (Gs.machine hs hP m)
      · obtain ⟨a, b, hab, hne, rfl⟩ := m2 c hc
        have := luse_move hx; subst this
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hab
        obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.mp hi
        obtain ⟨y, hy, hp⟩ := hCR.get i _ ha
        have hb' : (params_of_builtin_res (map_builtin_res (defV R info) rr))[i]? = some b := hb
        rw [hb'] at hy; cases hy
        rcases hp with he | ⟨m, -, rfl⟩
        · exact absurd he hne
        · exact .inl (Gs.machine hs hP m)
      · simp [LUse, instructionUses] at hx
    · cases rr with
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

end UK

end CompCert4Lean.Allocator.EntryLiveRoots
