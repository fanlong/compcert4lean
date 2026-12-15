import CompCert4Lean.Allocator.Complete.AsmgenBuild
import CompCert4Lean.Allocator.Complete.RangeTypes
import CompCert4Lean.Allocator.Complete.ShapeMatching

/-!
# `buildXTL` emits instructions whose variable classes Asmgen expects

`buildXTL_cx`: for a well-typed, supported RTL function with ready builtins, every
instruction of `buildXTL`'s output satisfies `CX` relative to its variable table.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.AsmgenBuildXTL

open CompCert4Lean.Allocator.Complete CompCert4Lean.Allocator.Complete.AsmgenReady CompCert4Lean.Allocator.Complete.AsmgenColours
open CompCert4Lean.Allocator.Complete.AsmgenXC CompCert4Lean.Allocator.Complete.AsmgenBuild
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs CompCert4Lean.X86.Op CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.EntryBlockProof (Prefix run_bind run_pure run_throw run_lift run_fixedPairs)
open CompCert4Lean.Allocator.Complete.XTLFixed (BInv)

/-! ## Parameters -/

section
open CompCert4Lean.Allocator.Complete.RangeTypes

theorem splitRanges_paramsT (types : RTLtyping.regenv) (source : RTL.function)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat) (entry : Nat) :
    MapT types (splitRanges source types instructions indices entry).1.variables
      (splitRanges source types instructions indices entry).2 := by
  rw [splitRanges_eq]
  simp only
  have rok := record_foldl_T (types := types) indices instructions.toList splitStart splitStart_T
  generalize instructions.toList.foldl (recordStep types indices) splitStart = recorded at rok
  obtain ⟨l1, -, -⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) [] recorded
    (SameButPreds.refl _) (fun q p hp => Or.inr hp) (by simp)
  have lok := rok.of_sameButPreds l1
  generalize linkAll recorded (List.range' 0 recorded.entries.size) = linked at lok
  have iok : TI types (splitInitial linked) := by
    refine ⟨lok.size, lok.par, fun info hinfo => ?_⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.maps original horiginal
    exact ⟨this.2.2.1, MapT.empty _, this.2.2.1, this.2.2.2⟩
  have fok := splitFixpoint_preserves (TI types) (fun index state _ hstate =>
      (splitStep_T index state hstate).1)
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _) iok
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at fok
  obtain ⟨a1, ⟨added, a2⟩, -, a4⟩ := addRanges_T source.fn_params fixed fok
  have hbefore : MapT types (addRanges types source.fn_params fixed).2.variables
      (fixed.entries[entry]?.getD {}).before := by
    intro k v hk
    obtain ⟨r, hr, hv⟩ := (entryOf_T fok entry).1 k v hk
    refine ⟨r, hr, ?_⟩
    rw [a2, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).1]; exact hv
  have hm := (mergeRanges_T _ _ _ a1 a4 hbefore).2.1
  rw [hm]
  exact a4

end

theorem params_fold_contains (types : RTLtyping.regenv) :
    ∀ (regs : List Registers.reg) (m : IndexMap) (st : RangeState) (k : Nat),
      (m.contains k = true ∨ ∃ r ∈ regs, regKey r = k) →
      (regs.foldl (fun (acc : IndexMap × RangeState) register =>
        if acc.1.contains (regKey register) then acc
        else ((acc.1.insert (regKey register) (newRange (types register) acc.2).1),
          (newRange (types register) acc.2).2)) (m, st)).1.contains k = true
  | [], m, st, k, h => by
      rcases h with h | ⟨r, hr, _⟩
      · exact h
      · cases hr
  | r :: regs, m, st, k, h => by
      simp only [List.foldl_cons]
      by_cases hc : m.contains (regKey r) = true
      · simp only [hc, ↓reduceIte]
        refine params_fold_contains types regs _ _ k ?_
        rcases h with h | ⟨r', hr', rfl⟩
        · exact .inl h
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact .inl hc
          · exact .inr ⟨r', hr', rfl⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        refine params_fold_contains types regs _ _ k ?_
        rcases h with h | ⟨r', hr', rfl⟩
        · exact .inl (by simp [Std.TreeMap.contains_insert, h])
        · rcases List.mem_cons.1 hr' with rfl | hr'
          · exact .inl (by simp [Std.TreeMap.contains_insert])
          · exact .inr ⟨r', hr', rfl⟩

theorem splitRanges_params (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : ∀ r ∈ source.fn_params,
      ∃ i, (splitRanges source types instructions indices entry).2[regKey r]? = some i := by
  intro r hr
  rw [splitRanges_eq]
  dsimp only
  unfold addRanges
  generalize splitFixpoint _ _ _ _ = s3
  have hc := params_fold_contains types source.fn_params {} s3 (regKey r) (.inr ⟨r, hr, rfl⟩)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
  exact Option.isSome_iff_exists.mp hc

theorem splitRanges_roots (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) : ∀ r ∈ source.fn_params,
      Un (splitRanges source types instructions indices entry).1.variables
        (rangeRoot (splitRanges source types instructions indices entry).1.parents
          (((splitRanges source types instructions indices entry).2[regKey r]?).getD 0)) (types r) := by
  intro r hr
  obtain ⟨i, hi⟩ := splitRanges_params source types instructions indices entry r hr
  rw [hi]
  exact RangeTypes.TI.root (RangeTypes.splitRanges_types _ _ _ _) (splitRanges_paramsT _ _ _ _ _) r i hi

/-- Every parameter's range root is the variable `{ type := types r }`. -/
theorem splitLiveRanges_paramRoots {source : RTL.function} {types : RTLtyping.regenv}
    {R : RangeState} {P : IndexMap} {I : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges source types = .ok (R, P, I)) :
    ∀ r ∈ source.fn_params, Un R.variables (rangeRoot R.parents ((P[regKey r]?).getD 0)) (types r) := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact splitRanges_roots _ _ _ _ _

/-! ## A Hoare logic for the build monad -/

/-- From a state satisfying `P`, `m` ends in a state satisfying `Q` of its result. -/
def H {α : Type} (P : BuildState → Prop) (m : BuildM α) (Q : α → BuildState → Prop) : Prop :=
  ∀ s a s', P s → m.run s = .ok (a, s') → Q a s'

theorem H.bind {α β : Type} {P : BuildState → Prop} {m : BuildM α} {k : α → BuildM β}
    {Q : α → BuildState → Prop} {S : β → BuildState → Prop}
    (hm : H P m Q) (hk : ∀ a, H (Q a) (k a) S) : H P (m >>= k) S := by
  intro s b s' hs h
  obtain ⟨a, s1, h1, h2⟩ := run_bind h
  exact hk a s1 b s' (hm s a s1 hs h1) h2

theorem h_pure {α : Type} {P : BuildState → Prop} {Q : α → BuildState → Prop} {a : α}
    (h : ∀ s, P s → Q a s) : H P (pure a) Q := by
  intro s b s' hs hr
  obtain ⟨rfl, rfl⟩ := run_pure hr
  exact h _ hs

theorem h_throw {α : Type} (msg : String) (P : BuildState → Prop) (Q : α → BuildState → Prop) :
    H P (throw msg : BuildM α) Q := fun _ _ _ _ hr => (run_throw hr).elim

theorem forIn'_h {α σ : Type} (I : σ → BuildState → Prop) :
    ∀ (ys : List α) (f : (a : α) → a ∈ ys → σ → BuildM (ForInStep σ)) (b0 : σ),
      (∀ x (hx : x ∈ ys) b, H (I b) (f x hx b) (fun r s => ∃ b', r = .yield b' ∧ I b' s)) →
      H (I b0) (forIn' ys b0 f) I
  | [], f, b0, _ => by
      simp only [List.forIn'_nil]
      exact h_pure fun _ h => h
  | y :: ys, f, b0, hstep => by
      rw [List.forIn'_cons]
      refine H.bind (hstep y List.mem_cons_self b0) fun r => ?_
      intro s b s' hq h
      obtain ⟨b', rfl, hI⟩ := hq
      simp only at h
      exact forIn'_h I ys _ b' (fun x hx b => hstep x (List.mem_cons_of_mem y hx) b) s b s' hI h

/-! ## The build -/

variable {cfg : CompCert4Lean.Config.CompilerConfig}

/-- The block-loop invariant. -/
def LoopI (cfg : CompCert4Lean.Config.CompilerConfig) (R : RangeState) (arr : Array XBlock)
    (s : BuildState) : Prop :=
  BInv s ∧ Prefix R.variables s.variables ∧ ∀ b ∈ arr, ∀ x ∈ b.instructions, CX cfg s.variables x

theorem step_h (hw : X86_64.Archi.win64 cfg = false) {f : RTL.function} {types : RTLtyping.regenv}
    {R : RangeState} {info : RangeInfo} (i : RTL.instruction)
    (hwt : RTLtyping.wt_instr cfg f types i) (hsup : rtlInstrSupported i = true)
    (hroots : RootsOK types R info)
    (hbr : ∀ ef args res sc, i = .Ibuiltin ef args res sc →
      BridgeAllocation.RTLBuiltinReady f.fn_sig.sig_cc.cc_vararg.isSome types ef args res = true)
    (arr : Array XBlock) :
    H (LoopI cfg R arr) (makeBlock cfg f.fn_sig types R info i)
      (fun code s => LoopI cfg R arr s ∧ ∀ x ∈ code, CX cfg s.variables x) := by
  intro s code s' ⟨hb, hp, hc⟩ h
  have hP : Prefix s.variables s'.variables := by
    have := XTLFixed.pres_unfold.mp (BuiltinFacts.pre_makeBlock s.variables cfg f.fn_sig types R info i) s
      ⟨⟨_, (hb.choose_spec.1)⟩, Extends.refl _⟩ code s' h
    exact ⟨this.2.1, this.2.2⟩
  have hb' : BInv s' :=
    XTLFixed.pres_unfold.mp (XTLFixed.pres_makeBlock cfg f.fn_sig types R info i) s hb code s' h
  exact ⟨⟨hb', hp.trans hP, fun b hb x hx => (hc b hb x hx).mono hP⟩,
    makeBlock_cx f types R info hw i hwt hsup hroots hbr hb hp h⟩

theorem roots_of {types : RTLtyping.regenv} {R : RangeState} (hT : RangeTypes.TI types R)
    (index : Nat) : RootsOK types R (R.entries[index]?.getD {}) := by
  have hI := RangeTypes.entryOf_T hT index
  have key : ∀ (map : IndexMap), RangeTypes.MapT types R.variables map → ∀ r,
      map.contains (regKey r) = true →
      Un R.variables (rangeRoot R.parents ((map[regKey r]?).getD 0)) (types r) := by
    intro map hm r hc
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      (by rw [Std.TreeMap.isSome_getElem?_eq_contains]; exact hc : (map[regKey r]?).isSome)
    rw [hv]
    exact RangeTypes.TI.root hT hm r v hv
  exact ⟨key _ hI.1, key _ hI.2.2.2⟩

/-- Moving the incoming parameters into their range roots. -/
theorem entry_mvin (hw : X86_64.Archi.win64 cfg = false) {V : Array Variable} {sg : signature}
    (T : Registers.reg → typ) {params : List Registers.reg} {g : Registers.reg → Nat} {locs : List Nat}
    (hu : ∀ r ∈ params, Un V (g r) (T r)) (hp : params.map T = proj_sig_args sg)
    (hlen : locs.length = (Conventions.loc_parameters cfg sg).length)
    (hl : ∀ i < (Conventions.loc_parameters cfg sg).length, ∃ l v,
      (Conventions.loc_parameters cfg sg)[i]? = some (.One l) ∧ locs[i]? = some v ∧
        XTLFixed.fixedAt V v = some l) :
    ∀ p ∈ locs.zip (params.map g), MVin V p.1 p.2 := by
  intro p hpm
  obtain ⟨i, h1, h2⟩ := mem_zip_idx hpm
  have hi : i < locs.length := (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨l, v, hL, hv, hfx⟩ := hl i (hlen ▸ hi)
  rw [h1] at hv; cases hv
  rw [List.getElem?_map] at h2
  cases hr : params[i]? with
  | none => rw [hr] at h2; cases h2
  | some r =>
      rw [hr] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      obtain ⟨l', ty, he, hty, hcl, hne⟩ := params_class cfg hw sg hL
      cases he
      have hT : T r = ty := by
        have : (params.map T)[i]? = some (T r) := by rw [List.getElem?_map, hr]; rfl
        rw [hp, hty] at this
        exact (Option.some.inj this).symm
      rw [← h2]
      exact mvin_fx_un hfx (hu r (List.mem_of_getElem? hr)) hne (by rw [hT]; exact hcl)

/-- **`buildXTL` emits only `CX` instructions.** -/
theorem buildXTL_cx (hw : X86_64.Archi.win64 cfg = false) {f : RTL.function}
    {types : RTLtyping.regenv} {X : XFunction} (hwt : RTLtyping.wt_function cfg f types)
    (hsup : RTLSupported f = true) (hbr : BridgeAllocation.RTLBuiltinsReady f types)
    (h : buildXTL cfg f types = .ok X) :
    ∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, CX cfg X.variables x := by
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  obtain ⟨R, P, I⟩ := v
  have hins := EntryBlockProof.splitLiveRanges_instructions hv
  have hT := BuiltinFacts.splitLiveRanges_types hv
  have hpr := splitLiveRanges_paramRoots hv
  have hV := XTLFixed.splitLiveRanges_ext hv
  simp only at hT
  subst hins
  split at h
  · cases h
  rename_i w hw'
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨blocks, st⟩ := w
  have hinit : LoopI cfg R #[] { variables := R.variables, fixedLocations := some fixedMachineLocations } :=
    ⟨XTLFixed.binv_init hV, Prefix.refl _, fun b hb => by simp at hb⟩
  have key := (H.bind (Q := LoopI cfg R) (S := fun arr s => ∀ b ∈ arr, ∀ x ∈ b.instructions,
    CX cfg s.variables x) ?_ ?_) _ _ _ hinit hw'
  · intro blk hb x hx
    exact key blk (Array.mem_toList_iff.mp hb) x hx
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine forIn'_h (LoopI cfg R) _ _ _ ?_
    intro idx hidx arr
    have hlt : idx < (PTree.elements f.fn_code).toArray.size := by
      simp [List.mem_range'_1] at hidx; exact hidx
    have hmem : ((PTree.elements f.fn_code).toArray[idx]'hlt) ∈ PTree.elements f.fn_code := by
      simp
    have hget := PTree.elements_complete_proof _ _ _ hmem
    simp only
    refine H.bind (step_h hw _ (hwt.wt_instrs _ _ hget)
      (List.all_eq_true.mp hsup _ hmem) (roots_of hT idx)
      (fun ef args res sc he => hbr _ ef args res sc (he ▸ hget)) arr) fun code => ?_
    exact h_pure fun s ⟨hI, hc⟩ => ⟨_, rfl, hI.1, hI.2.1, fun b hb => by
      rcases Array.mem_push.mp hb with hb | rfl
      · exact hI.2.2 b hb
      · exact hc⟩
  · intro arr
    split
    · intro s b s' hI h
      obtain ⟨ls, s1, h1, h⟩ := run_bind h
      obtain ⟨code, s2, h2, h⟩ := run_bind h
      obtain ⟨rfl, rfl⟩ := run_pure h
      obtain ⟨hlen, hp1, hb1, hls⟩ := run_fixedPairs _ hI.1 h1
      have hm := entry_mvin hw types (fun r hr => ((hpr r hr).mono hI.2.1).mono hp1)
        hwt.wt_params hlen hls
      obtain ⟨hp2, hc2⟩ := parallel_cx (cfg := cfg) h2 hm
      intro b hb
      rcases Array.mem_push.mp hb with hb | rfl
      · obtain ⟨b0, hb0, _, hi⟩ := ShapeMatching.mem_modify_same (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
        rw [hi]
        exact fun x hx => ((hI.2.2 b0 hb0 x hx).mono hp1).mono hp2
      · exact mem_two hc2 (cx_branch _)
    · exact h_throw _ _ _

/-! ## Dead-code elimination -/

theorem one_cx {V : Array Variable} {x : XInstruction} (h : CX cfg V x) : ∀ y ∈ [x], CX cfg V y := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact h

theorem eliminateInstruction_cx (F : XFunction) (x : XInstruction) (after : IndexSet)
    {V : Array Variable} (h : CX cfg V x) : ∀ y ∈ eliminateInstruction F x after, CX cfg V y := by
  cases x
  case parmove ss ds t1 t2 =>
    obtain ⟨hb, hp, g1, g2⟩ := h
    have hsub : ∀ p ∈ (ss.zip ds).filter (fun (pair : Nat × Nat) =>
        after.contains pair.2 || fixedStack F pair.1), p ∈ ss.zip ds :=
      fun p hp => (List.mem_filter.mp hp).1
    have hbs : ∀ v ∈ ss, v < V.size := fun v hv => hb v (by simp [instrVars, hv])
    have hbd : ∀ v ∈ ds, v < V.size := fun v hv => hb v (by simp [instrVars, hv])
    simp only [eliminateInstruction]
    split
    · intro y hy; cases hy
    · rename_i s d heq
      have hm : (s, d) ∈ ss.zip ds := hsub _ (by rw [heq]; exact List.mem_singleton_self _)
      refine one_cx ⟨?_, hp _ hm⟩
      intro v hv
      simp only [instrVars, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hbs _ (List.of_mem_zip hm).1
      · exact hbd _ (List.of_mem_zip hm).2
    · refine one_cx ⟨?_, ?_, g1, g2⟩
      · intro v hv
        simp only [instrVars, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with (⟨p, hpm, rfl⟩ | ⟨p, hpm, rfl⟩) | rfl | rfl
        · exact hbs _ (List.of_mem_zip (hsub p hpm)).1
        · exact hbd _ (List.of_mem_zip (hsub p hpm)).2
        · exact hb _ (by simp [instrVars])
        · exact hb _ (by simp [instrVars])
      · intro p hpm
        rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip] at hpm
        exact hp p (hsub p hpm)
  case builtin ef args res =>
    cases ef
    case EF_debug kind text types =>
      simp only [eliminateInstruction, keepDebugArguments]
      obtain ⟨hb, hx⟩ := h
      have hk : ∀ v ∈ params_of_builtin_args (keepDebugArguments.go
          (fun argument => (params_of_builtin_arg argument).all
            (setRemove (params_of_builtin_res res) after).contains) [] args),
          v ∈ params_of_builtin_args args := by
        intro v hv
        obtain ⟨a, ha, hva⟩ := NoFP0.mem_params_args hv
        exact NoFP0.mem_params_args' (NoFP0.keepDebug_sub _ _ _ a ha) hva
      refine one_cx ⟨fun v hv => ?_, fun v hv => hx.1 v (hk v hv), hx.2⟩
      simp only [instrVars, List.mem_append] at hv
      rcases hv with hv | hv
      · exact hb v (by simp only [instrVars, List.mem_append]; exact .inl (hk v hv))
      · exact hb v (by simp only [instrVars, List.mem_append]; exact .inr hv)
    all_goals (simp only [eliminateInstruction]; exact one_cx h)
  all_goals simp only [eliminateInstruction]
  all_goals first
    | exact one_cx h
    | (split
       · exact one_cx h
       · intro y hy; cases hy)

theorem eliminateBlock_cx (F : XFunction) (A : IndexSet) {V : Array Variable} :
    ∀ (is : List XInstruction), (∀ x ∈ is, CX cfg V x) →
      ∀ y ∈ LivenessSound.eliminateBlock F is A, CX cfg V y
  | [], _ => by simp [LivenessSound.eliminateBlock]
  | x :: is, h => by
      have ih := eliminateBlock_cx F A is (fun y hy => h y (List.mem_cons_of_mem _ hy))
      unfold LivenessSound.eliminateBlock at ih ⊢
      simp only [List.foldr_cons]
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact eliminateInstruction_cx F x _ (h x List.mem_cons_self) y hy
      · exact ih y hy

/-- Dead-code elimination keeps `CX`. -/
theorem eliminateDeadCode_cx (F : XFunction) (L : Liveness)
    (h : ∀ blk ∈ F.blocks.toList, ∀ x ∈ blk.instructions, CX cfg F.variables x) :
    ∀ blk ∈ (eliminateDeadCode F L).1.blocks.toList, ∀ x ∈ blk.instructions,
      CX cfg (eliminateDeadCode F L).1.variables x := by
  rw [XTLFixed.eliminateDeadCode_vars]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := LivenessSound.eliminateDeadCode_blocks F L i
  rw [Array.getElem?_eq_getElem (by simpa using hi)] at this
  cases h0 : F.blocks[i]? with
  | none => rw [h0] at this; cases this
  | some b0 =>
      rw [h0] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [Array.getElem_toList, this]
      exact eliminateBlock_cx F _ _ (h b0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h0)))
