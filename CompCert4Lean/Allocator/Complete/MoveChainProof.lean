import CompCert4Lean.Allocator.Complete.MoveKeysProof
import CompCert4Lean.Allocator.Complete.MoveReuseProof
import CompCert4Lean.Allocator.Complete.ShapeWebsProof

set_option autoImplicit false

/-!
# Holds along the block of an RTL move (proof of `MoveKeysProof.MoveChain`)

Let `u` be the root the block of `dst := src` reads and `dv` the root it defines.
`makeBlock` emits `move u dv` (nothing if `u = dv`) and the branch. Dead-code elimination keeps
the move when `dv` is live. A spill round turns it into `reload u T; spill T dv`, into
`spill T dv` (with `T` a reused temporary holding `src`, `MoveReuseProof.moveReuse`), or leaves
it alone (`final_move`).

A variable live after the block that holds `dst`'s key at its end is one of two things:

* the root `dv`: a root labelled with `dst` and live after the block is `dv`
  (`EntryLiveRoots.live_roots`, `SplitStable`);
* the spill's temporary: defining `dv` removes `dst`'s key from every other non-root
  (`setHolds`), and if nothing defines it, `holdsClose` filters it out.

Along the moves, both reach `u` (labelled `src`) or the reused temporary.
-/

namespace CompCert4Lean.Allocator.Complete.MoveChainProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryBlockProof EntryLiveRoots
open CompCert4Lean.Allocator.Complete.ShapeWebsProof
open CompCert4Lean.Allocator.Complete.ShapeKeys (flowSrc)

/-! ## The blocks of an RTL move -/

theorem makeBlock_omove_eq {cfg : Config.CompilerConfig} {sg : Common.AST.signature}
    {types : RTLtyping.regenv} {R : RangeState} {info : RangeInfo} {src dst : reg} {n : RTL.node}
    {st st' : BuildState} {code : List XInstruction}
    (h : (makeBlock cfg sg types R info (.Iop .Omove [src] dst n)).run st = .ok (code, st')) :
    code = (if useV R info src = defV R info dst then [] else [.move (useV R info src) (defV R info dst)])
      ++ [.branch n] := by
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
      simp [liftM, monadLift, MonadLift.monadLift, StateT.lift, StateT.run, bind, Except.bind,
        pure, Except.pure] at h1
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨-, rfl⟩ := ElimOperandsProof.moveList_eq hm
      simp only [List.zip_cons_cons, List.zip_nil_right, ElimOperandsProof.movesOf_cons]
      simp only [useV, defV]
      by_cases hud : rangeRoot R.parents (info.before[regKey src]?.getD 0) =
          rangeRoot R.parents (info.definitions[regKey dst]?.getD 0) <;>
        simp [hud, ElimOperandsProof.movesOf]

theorem elim_omove (X : XFunction) (A : IndexSet) (u dv : Nat) (n : RTL.node) :
    LivenessSound.eliminateBlock X ((if u = dv then [] else [.move u dv]) ++ [.branch n]) A =
      (if u = dv then [] else
        if A.contains dv || fixedStack X u then [.move u dv] else []) ++ [.branch n] := by
  by_cases h : u = dv
  · simp [h, LivenessSound.eliminateBlock, eliminateInstruction]
  · simp only [h, ite_false]
    simp [LivenessSound.eliminateBlock, eliminateInstruction, liveBefore]

theorem spill_branch {spilled : IndexSet} {maxAge : Nat} {n : RTL.node} {s s' : SpillState}
    (h : (spillInstruction spilled maxAge (.branch n)).run s = .ok ((), s')) :
    s'.code = s.code.push (.branch n) := by
  unfold spillInstruction at h
  obtain ⟨_, st, ht, h1⟩ := OperandChainsProof.run_bind h
  have hst := OperandChainsProof.run_modify ht
  subst hst
  have := OperandChainsProof.run_emit h1
  subst this
  rfl

theorem spill_move {spilled : IndexSet} {maxAge : Nat} {u d : Nat} {s s' : SpillState}
    (h : (spillInstruction spilled maxAge (.move u d)).run s = .ok ((), s')) :
    s'.code = s.code.push (.move u d) ∨ (∃ T, s'.code = (s.code.push (.reload u T)).push (.spill T d)) ∨
      ∃ T, s'.code = s.code.push (.spill T d) := by
  unfold spillInstruction at h
  obtain ⟨_, st, ht, h1⟩ := OperandChainsProof.run_bind h
  have hst := OperandChainsProof.run_modify ht
  subst hst
  dsimp only at h1
  split at h1
  · obtain ⟨_, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
    have := OperandChainsProof.run_modify h3; subst this
    obtain ⟨_, s3, h4, h1⟩ := OperandChainsProof.run_bind h1
    have := OperandChainsProof.run_emit h4; subst this
    have := OperandChainsProof.run_modify h1; subst this
    exact .inl rfl
  split at h1
  · obtain ⟨r, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
    obtain ⟨_, s3, h4, h1⟩ := OperandChainsProof.run_bind h1
    have := OperandChainsProof.run_emit h4; subst this
    obtain ⟨_, s4, h5, h1⟩ := OperandChainsProof.run_bind h1
    have := OperandChainsProof.run_kill h5; subst this
    have := OperandChainsProof.run_remember h1; subst this
    rcases OperandChainsProof.run_reload h3 with ⟨rfl, rfl⟩ | ⟨e, -, -, -, hc2, -⟩ |
        ⟨info, -, -, hc2, -⟩
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨r, by simp only; rw [hc2]⟩)
    · exact .inr (.inl ⟨r, by simp only; rw [hc2]⟩)
  · obtain ⟨_, s2, h3, h1⟩ := OperandChainsProof.run_bind h1
    have := OperandChainsProof.run_emit h3; subst this
    have := OperandChainsProof.run_kill h1; subst this
    exact .inl rfl

theorem step_branch {spilled : IndexSet} {maxAge : Nat} {b : Bool} {n : RTL.node}
    {s s' : SpillState} (h : (spillStep spilled maxAge b (.branch n)).run s = .ok ((), s')) :
    s'.code = s.code.push (.branch n) := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have := spill_branch h1
  cases b <;> exact this

theorem step_move {spilled : IndexSet} {maxAge : Nat} {b : Bool} {u d : Nat} {s s' : SpillState}
    (h : (spillStep spilled maxAge b (.move u d)).run s = .ok ((), s')) :
    s'.code = s.code.push (.move u d) ∨ (∃ T, s'.code = (s.code.push (.reload u T)).push (.spill T d)) ∨
      ∃ T, s'.code = s.code.push (.spill T d) := by
  obtain ⟨s1, h1, rfl⟩ := SpillStep.spillStep_run h
  have := spill_move h1
  cases b <;> exact this

theorem forM_cons_run {l : List XInstruction} {y : XInstruction} {spilled : IndexSet} {maxAge : Nat}
    {b : Bool} {s0 s1 : SpillState}
    (h : ((y :: l).forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    ∃ s, (spillStep spilled maxAge b y).run s0 = .ok ((), s) ∧
      (l.forM (spillStep spilled maxAge b)).run s = .ok ((), s1) := by
  obtain ⟨_, s, h1, h2⟩ := OperandChainsProof.run_bind (show
    (spillStep spilled maxAge b y >>= fun _ =>
      l.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1) from h)
  exact ⟨s, h1, h2⟩

theorem forM_nil_run {spilled : IndexSet} {maxAge : Nat} {b : Bool} {s0 s1 : SpillState}
    (h : (([] : List XInstruction).forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1)) :
    s1 = s0 :=
  (OperandChainsProof.run_pure h).2

/-- The spill round of `[move u dv, branch n]` or `[branch n]`. -/
theorem spill_omove {spilled : IndexSet} {maxAge : Nat} {b : Bool} {u dv : Nat} {n : RTL.node}
    {s0 s1 : SpillState} (hc : s0.code = #[]) :
    ∀ (l : List XInstruction), (l = [.branch n] ∨ l = [.move u dv, .branch n]) →
      (l.forM (spillStep spilled maxAge b)).run s0 = .ok ((), s1) →
      (l = [.branch n] ∧ s1.code.toList = [.branch n]) ∨ s1.code.toList = [.move u dv, .branch n] ∨
        (∃ T, s1.code.toList = [.reload u T, .spill T dv, .branch n]) ∨
        ∃ T, s1.code.toList = [.spill T dv, .branch n] := by
  intro l hl hrun
  rcases hl with rfl | rfl
  · obtain ⟨s, h1, h2⟩ := forM_cons_run hrun
    have := forM_nil_run h2; subst this
    rw [step_branch h1, hc]
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨s, h1, h2⟩ := forM_cons_run hrun
    obtain ⟨s', h3, h4⟩ := forM_cons_run h2
    have := forM_nil_run h4; subst this
    rw [step_branch h3]
    rcases step_move h1 with h | ⟨T, h⟩ | ⟨T, h⟩ <;> rw [h, hc]
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl ⟨T, rfl⟩))
    · exact .inr (.inr (.inr ⟨T, rfl⟩))

/-- **The final block of an RTL move.** -/
theorem final_move {cfg : Config.CompilerConfig} {context : AllocationContext}
    {f : Backend.RTL.function} {t : Trace} {origin : Array (List Nat)}
    (ht : allocateTrace cfg context f = .ok t) (hor : rangeOrigins t = .ok origin)
    {i : Nat} {b : XBlock} (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry)
    {src dst : reg} {s : RTL.node}
    (hget : PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s)) :
    origin[useV t.ranges (entryOf t.ranges i) src]? = some [regKey src] ∧
    origin[defV t.ranges (entryOf t.ranges i) dst]? = some [regKey dst] ∧
    (∀ z, z ∈ t.liveness.after[i]?.getD {} → origin[z]? = some [regKey dst] →
      z = defV t.ranges (entryOf t.ranges i) dst ∧
        (t.initialLiveness.after[i]?.getD {}).contains z = true) ∧
    ((b.instructions = [.branch s] ∧
        (useV t.ranges (entryOf t.ranges i) src = defV t.ranges (entryOf t.ranges i) dst ∨
          (t.initialLiveness.after[i]?.getD {}).contains (defV t.ranges (entryOf t.ranges i) dst) =
            false)) ∨
      b.instructions = [.move (useV t.ranges (entryOf t.ranges i) src)
        (defV t.ranges (entryOf t.ranges i) dst), .branch s] ∨
      (∃ T, b.instructions = [.reload (useV t.ranges (entryOf t.ranges i) src) T,
        .spill T (defV t.ranges (entryOf t.ranges i) dst), .branch s]) ∨
      ∃ T, b.instructions = [.spill T (defV t.ranges (entryOf t.ranges i) dst), .branch s]) := by
  obtain ⟨types, I, htypes, hsplit, hX, hL0, -⟩ := trace_parts ht
  obtain ⟨R, P, I', hs', hsize, hblk⟩ := buildXTL_blocks hX
  rw [hsplit] at hs'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, rfl⟩ := hs'
  obtain ⟨R0, P0, I0, entry, locs, code0, hs0, -, -, hentry, -, hlast, hrv, -⟩ := buildXTL_entry hX
  rw [hsplit] at hs0
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs0
  obtain ⟨rfl, -, rfl⟩ := hs0
  obtain ⟨owner, ho, hg⟩ := RangeOrigins.splitLiveRanges_owned hsplit
  have labels := rangeOrigins_labels ho hg hor (trace_keys ht)
  have hN0 : t.ranges.parents.size ≤ t.initial.variables.size := by rw [← ho.sizes]; exact hrv
  let D := (eliminateDeadCode t.initial t.initialLiveness).1
  have hDb : ∀ j, D.blocks[j]? = (t.initial.blocks[j]?).map
      (LivenessSound.eliminatedBlock t.initial t.initialLiveness j) :=
    fun j => LivenessSound.eliminateDeadCode_blocks _ _ j
  have hDentry : D.entry = t.initial.entry := eliminateDeadCode_entry _ _
  obtain ⟨⟨round, spilled, reused, hround⟩, -⟩ := EntryLayoutProof.trace_round ht
  obtain ⟨bD, hbD, hsrc, hrel, hent⟩ : ∃ bD, D.blocks[i]? = some bD ∧ b.source = bD.source ∧
      (b.instructions = bD.instructions ∨ ∃ (s0 s1 : SpillState) (maxAge : Nat) (iso : Bool),
        t.ranges.parents.size ≤ s0.variables.size ∧ s0.code = #[] ∧
        (bD.instructions.forM (spillStep spilled maxAge iso)).run s0 = .ok ((), s1) ∧
        b.instructions = s1.code.toList) ∧ t.function.entry = t.initial.entry := by
    by_cases h0 : round = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hround
      obtain ⟨hfun, -⟩ := hround
      rw [← hfun] at hb hi ⊢
      exact ⟨b, hb, rfl, .inl rfl, hDentry⟩
    · have h0' : (round == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte] at hround
      have hcfg := LivenessSound.sameCFG_insertSpills _ _ _ _ _ hround i
      rw [hb] at hcfg
      cases hDi : D.blocks[i]? with
      | none => rw [hDi] at hcfg; cases hcfg
      | some bD =>
          rw [hDi] at hcfg
          simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape,
            Prod.mk.injEq] at hcfg
          have hpredD : LivenessSound.PredWF D := LivenessSound.predWF_of_sameCFG
            (LivenessSound.sameCFG_eliminateDeadCode _ _) (SlotSeparation.trace_predWF ht)
          obtain ⟨fin, -, -, hall⟩ := SpillTraversal.insertSpills_runs
            (step := holdsStep origin) (close := holdsClose t origin)
            (I := fun _ _ _ => True) (S := fun s => t.ranges.parents.size ≤ s.variables.size)
            (R := fun _ _ => True) round hpredD (fun _ _ => trivial) (fun _ _ h => h)
            (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ _ s0 s1 _ hS0 _ _ hrun =>
              ⟨Nat.le_trans hS0 (grows_forM_step _ _ _ _ s0 () s1 hrun), trivial, trivial⟩)
            (by simp only [D, eliminateDeadCode_variables]; exact hN0) hround
          obtain ⟨visited, hd⟩ := hall i b hb
          unfold SpillTraversal.Done at hd
          obtain ⟨b0, b', E, s0, s1, hb0, hb', hS0, hc0, -, hrun, hins, -⟩ := hd
          rw [hb] at hb'; cases hb'
          rw [hDi] at hb0; cases hb0
          have hlastD : D.blocks[D.entry]? ≠ none := by
            rw [hDb, hDentry, hentry, hlast]; simp
          obtain ⟨blk, hblk'⟩ := Option.ne_none_iff_exists'.1 hlastD
          refine ⟨bD, rfl, hcfg.1, .inr ⟨s0, s1, _, _, hS0, hc0, hrun, hins⟩, ?_⟩
          rw [(insertSpills_entry hblk' hround).1, hDentry]
  obtain ⟨bX, hbX, rfl⟩ : ∃ bX, t.initial.blocks[i]? = some bX ∧
      bD = LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX := by
    rw [hDb] at hbD
    cases hX' : t.initial.blocks[i]? with
    | none => rw [hX'] at hbD; cases hbD
    | some bX => rw [hX'] at hbD; cases hbD; exact ⟨bX, rfl, rfl⟩
  have hk : i < I.size := by
    have := (Array.getElem?_eq_some_iff.1 hbX).1
    rw [hsize] at this
    rw [hent, hentry] at hi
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
    rw [hsrc, LivenessSound.eliminatedBlock, hsrcX] at hget
    rw [hget] at this
    exact (Option.some.inj this)
  rw [← hins] at hmk
  -- the labels of the roots read and written
  have hlab1 : ∀ (m : IndexMap) (key : Nat) (r : reg), m ∈ t.parameters :: List.flatMap
      (fun entry : RangeInfo => [entry.before, entry.after, entry.uses, entry.definitions])
      t.ranges.entries.toList → key = regKey r → m.contains key = true →
      origin[rangeRoot t.ranges.parents (m[key]?.getD 0)]? = some [regKey r] := by
    intro m key r hm hkey hc
    obtain ⟨index, hidx⟩ : ∃ index, m[key]? = some index :=
      Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact hc)
    have hk' := ElimOperandsProof.origin_key ht hor hm hidx
    rw [hidx, Option.getD_some]
    cases hl : origin[rangeRoot t.ranges.parents index]? with
    | none => rw [hl] at hk'; cases hk'
    | some l =>
        rw [hl] at hk'
        rcases EntryObligation.origin_sound hor _ _ hl with rfl | ⟨k, rfl, -⟩
        · cases hk'
        · simp only [Option.getD_some, List.mem_singleton] at hk'; rw [← hk', hkey]
  have hentm : ∀ (sel : RangeInfo → IndexMap) (key : Nat),
      (sel = RangeInfo.before ∨ sel = RangeInfo.definitions) →
      (sel (entryOf t.ranges i)).contains key = true →
      sel (entryOf t.ranges i) ∈ t.parameters :: List.flatMap
      (fun entry : RangeInfo => [entry.before, entry.after, entry.uses, entry.definitions])
      t.ranges.entries.toList := by
    intro sel key hsel hc
    cases he : t.ranges.entries[i]? with
    | none =>
        have hE : entryOf t.ranges i = {} := by simp [entryOf, he]
        rw [hE] at hc
        rcases hsel with rfl | rfl <;> simp at hc
    | some e =>
        have hE : entryOf t.ranges i = e := by simp [entryOf, he]
        rw [hE]
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, Array.mem_toList_iff.2
          (Array.mem_of_getElem? he), ?_⟩)
        rcases hsel with rfl | rfl <;> simp
  have hcu := ElimOperandsProof.makeBlock_uses hmk src (by simp [RTL.instr_uses])
  have hcd := makeBlock_defs hmk dst (by simp [RTL.instr_defs])
  have hu : origin[useV t.ranges (entryOf t.ranges i) src]? = some [regKey src] :=
    hlab1 _ _ src (hentm _ _ (.inl rfl) hcu) rfl hcu
  have hdv : origin[defV t.ranges (entryOf t.ranges i) dst]? = some [regKey dst] :=
    hlab1 _ _ dst (hentm _ _ (.inr rfl) hcd) rfl hcd
  refine ⟨hu, hdv, ?_, ?_⟩
  · -- a live root labelled with `dst` is `dv`
    intro z hz hoz
    have hown : owner z = some (regKey dst) := by
      rcases labels z _ hoz with h | ⟨k, hk, ho', -⟩
      · cases h
      · simp only [List.cons.injEq, and_true] at hk; rw [hk]; exact ho'
    have hlt : z < t.ranges.parents.size := Nat.lt_of_not_le fun hge => by
      rw [ho.fresh z hge] at hown; cases hown
    have hx0 := (SpillLiveness.trace_live_original ht i z (by omega)).2 hz
    have hwt := Backend.RTLtyping.type_function_correct cfg f _ htypes
    have hpred0 := SlotSeparation.trace_predWF ht
    obtain ⟨hpost0, -, -⟩ := LivenessSound.trace_liveness cfg context f t ht hpred0
    have hcl := cfgClosed_of_wt cfg f _ hwt
    obtain ⟨j, hj, hjz⟩ := (live_roots hX hsplit hL0 hpost0 hcl ho i hk z (regKey dst) hown).2 hx0
    obtain ⟨e, -, -, hsr⟩ := splitLiveRanges_unfold hsplit
    have hst := SplitStable.splitRanges_stable f types I (compactIndices I) e
    rw [hsr] at hst
    obtain ⟨d, hd⟩ : ∃ d, (entryOf t.ranges i).definitions[regKey dst]? = some d := by
      have := makeBlock_defs hmk dst (by simp [RTL.instr_defs])
      exact Option.isSome_iff_exists.1 (by rw [← Std.TreeMap.contains_eq_isSome_getElem?]; exact this)
    have := (hst.2.1 i).2.2.1 (regKey dst) d j hd hj
    refine ⟨?_, Std.TreeSet.mem_iff_contains.1 hx0⟩
    simp only [defV, hd, Option.getD_some]
    rw [this, hjz]
  · -- the shape
    have hcode := makeBlock_omove_eq hmk
    have hbDins : (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
        (if useV t.ranges (entryOf t.ranges i) src = defV t.ranges (entryOf t.ranges i) dst then []
          else if (t.initialLiveness.after[i]?.getD {}).contains
              (defV t.ranges (entryOf t.ranges i) dst) ||
            fixedStack t.initial (useV t.ranges (entryOf t.ranges i) src)
          then [.move (useV t.ranges (entryOf t.ranges i) src) (defV t.ranges (entryOf t.ranges i) dst)]
          else []) ++ [.branch s] := by
      simp only [LivenessSound.eliminatedBlock]; rw [hinsX, hcode]; exact elim_omove _ _ _ _ _
    have hcases : ((LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
          [.branch s] ∧
        (useV t.ranges (entryOf t.ranges i) src = defV t.ranges (entryOf t.ranges i) dst ∨
          (t.initialLiveness.after[i]?.getD {}).contains (defV t.ranges (entryOf t.ranges i) dst) =
            false)) ∨
        (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
          [.move (useV t.ranges (entryOf t.ranges i) src) (defV t.ranges (entryOf t.ranges i) dst),
            .branch s] := by
      rw [hbDins]
      by_cases h1 : useV t.ranges (entryOf t.ranges i) src = defV t.ranges (entryOf t.ranges i) dst
      · exact .inl ⟨by simp [h1], .inl h1⟩
      · simp only [h1, ite_false]
        split
        · exact .inr rfl
        · rename_i h2
          refine .inl ⟨rfl, .inr ?_⟩
          simp only [Bool.or_eq_true, not_or] at h2
          exact Bool.eq_false_iff.2 h2.1
    rcases hrel with hrel | ⟨s0, s1, maxAge, iso, -, hc0, hrun, hins⟩
    · rw [hrel]
      rcases hcases with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rw [hins]
      have hl : (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
            [.branch s] ∨
          (LivenessSound.eliminatedBlock t.initial t.initialLiveness i bX).instructions =
            [.move (useV t.ranges (entryOf t.ranges i) src) (defV t.ranges (entryOf t.ranges i) dst),
              .branch s] := hcases.imp (fun h => h.1) id
      rcases spill_omove hc0 _ hl hrun with ⟨h1, h2⟩ | h | h | h
      · rw [h2]
        exact .inl ⟨rfl, (hcases.resolve_right (by rw [h1]; simp)).2⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))

/-! ## Holds after the block -/

/-- Defining a root labelled `kd` removes `kd` from every non-root. -/
theorem nonroot_setHolds {origin : Array (List Nat)} {x z kd : Nat} {keys : List Nat} {H : Holds}
    (hx : origin[x]? = some [kd]) (hz : origin[z]?.getD [] = []) :
    kd ∉ holdsOf origin (setHolds origin x keys H) z := by
  intro hk
  rcases KeyFinish.mem_setHolds hk with ⟨h, -⟩ | ⟨-, ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
  · exact h hz
  · exact h (by simp [hx])
  · simp [hx] at h
  · simp [hx] at h

/-- After `spill T d` with `d` a root labelled `kd`, only `T` among the non-roots holds `kd`. -/
theorem nonroot_spill {origin : Array (List Nat)} {T d z kd : Nat} {H : Holds}
    (hx : origin[d]? = some [kd]) (hz : origin[z]?.getD [] = []) (hzT : z ≠ T) :
    kd ∉ holdsOf origin (holdsStep origin H (.spill T d)) z := by
  intro hk
  simp only [holdsStep] at hk
  rcases KeyFinish.mem_setHolds hk with ⟨h, -⟩ | ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩⟩
  · exact h hz
  · exact nonroot_setHolds hx hz (KeyFinish.nonroot_holds hz h)
  · exact hzT h
  · exact nonroot_setHolds hx hz (KeyFinish.nonroot_holds hz h)

theorem holdsStep_branch (origin : Array (List Nat)) (H : Holds) (n : RTL.node) :
    holdsStep origin H (.branch n) = H := rfl

/-- **`MoveChain`, premise-free.** -/
theorem moveChain (cfg : Config.CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    MoveKeysProof.MoveChain cfg context f := by
  intro t origin ht ho i b hb hi src dst s hget z hz hk
  obtain ⟨hu, hdv, hroot, hshape⟩ := final_move ht ho hb hi hget
  generalize useV t.ranges (entryOf t.ranges i) src = u at hu hshape
  generalize defV t.ranges (entryOf t.ranges i) dst = dv at hdv hroot hshape
  have hk' := KeyFinish.finish_hsub t origin (KeyFinish.trace_predWF' ht) i b hb z _ hk
  unfold blockHolds at hk'
  obtain ⟨hk1, hlost⟩ := KeyFinish.mem_holdsClose
    (by rw [KeyFinish.trace_source ht]; exact hget) hk'
  have hsrcU : regKey src ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) u :=
    KeyFinish.root_holds (by simp [hu]) (by simp [hu])
  have hdvr : origin[dv]?.getD [] ≠ [] := by simp [hdv]
  by_cases hzr : origin[z]?.getD [] = []
  · have hlost' := hlost hzr
    have hzdv : z ≠ dv := fun e => hdvr (e ▸ hzr)
    rcases hshape with ⟨hxs, -⟩ | hxs | ⟨T, hxs⟩ | ⟨T, hxs⟩ <;> rw [hxs] at hk1 hlost' ⊢
    · simp only [List.foldl, holdsStep_branch] at hk1
      simp only [List.foldr, flowSrc]
      by_cases hsm : selfMove (.Iop .Omove [src] dst s) = true
      · have : src = dst := by
          simpa [selfMove, X86.Op.is_move_operation] using hsm
        subst this; exact hk1
      · exfalso; apply hlost'
        simp [KeyTraceProof.lost, lostDefs, closedDefs, hsm, RTL.instr_defs, xtlDefs]
    · exfalso
      simp only [List.foldl, holdsStep_branch] at hk1
      exact nonroot_setHolds hdv hzr hk1
    · by_cases hzT : z = T
      · subst hzT
        have hc : flowSrc (.reload u z) (flowSrc (.spill z dv) (flowSrc (.branch s) z)) = u := by
          show (if (if z = dv then z else z) = z then u else _) = u
          rw [if_neg hzdv, if_pos rfl]
        show regKey src ∈ holdsOf origin _
          (flowSrc (.reload u z) (flowSrc (.spill z dv) (flowSrc (.branch s) z)))
        rw [hc]; exact hsrcU
      · exfalso
        simp only [List.foldl, holdsStep_branch] at hk1
        exact nonroot_spill hdv hzr hzT hk1
    · by_cases hzT : z = T
      · subst hzT
        have hc : flowSrc (.spill z dv) (flowSrc (.branch s) z) = z := by
          show (if z = dv then z else z) = z
          rw [if_neg hzdv]
        show regKey src ∈ holdsOf origin _ (flowSrc (.spill z dv) (flowSrc (.branch s) z))
        rw [hc]
        exact MoveReuseProof.moveReuse cfg context f t origin ht ho i b hb hi src dst s hget z dv s hxs
      · exfalso
        simp only [List.foldl, holdsStep_branch] at hk1
        exact nonroot_spill hdv hzr hzT hk1
  · have hkz : regKey dst ∈ origin[z]?.getD [] := by
      rw [KeyFinish.holdsOf_eq, if_neg hzr] at hk1; exact hk1
    have hoz : origin[z]? = some [regKey dst] := by
      cases hl : origin[z]? with
      | none => rw [hl] at hkz; cases hkz
      | some l =>
          rw [hl] at hkz
          rcases EntryObligation.origin_sound ho _ _ hl with rfl | ⟨k, rfl, -⟩
          · cases hkz
          · simp only [Option.getD_some, List.mem_singleton] at hkz; rw [hkz]
    obtain ⟨rfl, hlive⟩ := hroot z hz hoz
    rcases hshape with ⟨hxs, hud | hdead⟩ | hxs | ⟨T, hxs⟩ | ⟨T, hxs⟩ <;> rw [hxs]
    · simp only [List.foldr, flowSrc]
      rw [← hud]; exact hsrcU
    · rw [hdead] at hlive; cases hlive
    · simp only [List.foldr, flowSrc, ite_true]
      exact hsrcU
    · simp only [List.foldr, flowSrc, ite_true]
      exact hsrcU
    · simp only [List.foldr, flowSrc, ite_true]
      exact MoveReuseProof.moveReuse cfg context f t origin ht ho i b hb hi src dst s hget T z s hxs

/-- **`MoveKeys`**, from `MoveRoots` and the key types. -/
theorem moveKeys_of {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hroots : MoveKeysProof.MoveRoots cfg context f) (hty : KeyFinish.KeysFit cfg context f env) :
    MoveBlock.MoveKeys cfg context f env :=
  MoveKeysProof.moveKeys_of htype hroots (moveChain cfg context f) hty

end CompCert4Lean.Allocator.Complete.MoveChainProof
