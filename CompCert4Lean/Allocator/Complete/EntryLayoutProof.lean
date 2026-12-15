import CompCert4Lean.Allocator.Complete.EntryLayout
import CompCert4Lean.Allocator.Complete.EntryBlockProof
import CompCert4Lean.Allocator.Complete.BuiltinFacts
import CompCert4Lean.Allocator.Complete.SpillProvenance
import CompCert4Lean.Allocator.Complete.ColourTypes
import CompCert4Lean.Allocator.Complete.FixedKinds

/-!
# Variable-layout facts of a successful allocation (E7)

`entryLayoutFacts`: the data-level facts `EntryLayout.EntryLayoutFacts`.
-/

set_option linter.unusedSimpArgs false

namespace CompCert4Lean.Allocator.Complete.EntryLayoutProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed EntryPremises LivenessSound EntryBlockProof

/-! ## Range maps -/

theorem splitRanges_paramsT (source : RTL.function) (types : RTLtyping.regenv)
    (instructions : Array (RTL.node × RTL.instruction)) (indices : Std.HashMap Nat Nat)
    (entry : Nat) :
    RangeTypes.MapT types (splitRanges source types instructions indices entry).1.variables
      (splitRanges source types instructions indices entry).2 := by
  rw [_root_.CompCert4Lean.Allocator.Complete.splitRanges_eq]
  simp only
  have rok := RangeTypes.record_foldl_T (types := types) indices instructions.toList splitStart
    RangeTypes.splitStart_T
  generalize instructions.toList.foldl (recordStep types indices) splitStart = recorded at rok
  obtain ⟨l1, -, -⟩ := linkAll_spec recorded (List.range' 0 recorded.entries.size) []
    recorded (SameButPreds.refl _) (fun q p hp => Or.inr hp) (by simp)
  have lok := rok.of_sameButPreds l1
  generalize linkAll recorded (List.range' 0 recorded.entries.size) = linked at lok
  have iok : RangeTypes.TI types (splitInitial linked) := by
    refine ⟨lok.size, lok.par, fun info hinfo => ?_⟩
    simp only [splitInitial, Array.toList_map, List.mem_map] at hinfo
    obtain ⟨original, horiginal, rfl⟩ := hinfo
    have := lok.maps original horiginal
    exact ⟨this.2.2.1, RangeTypes.MapT.empty _, this.2.2.1, this.2.2.2⟩
  have fok := splitFixpoint_preserves (RangeTypes.TI types)
    (fun index state _ hstate => (RangeTypes.splitStep_T index state hstate).1)
    (splitPotential (splitInitial linked) + 1) (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) (Nat.lt_succ_self _) iok
  generalize splitFixpoint (List.range linked.entries.size).reverse
    (setOfList (List.range linked.entries.size).reverse) (splitInitial linked)
    (splitInitial_inv linked) = fixed at fok
  obtain ⟨a1, ⟨added, a2⟩, -, a4⟩ := RangeTypes.addRanges_T source.fn_params fixed fok
  have hbefore : RangeTypes.MapT types (addRanges types source.fn_params fixed).2.variables
      (fixed.entries[entry]?.getD {}).before := by
    intro k v hk
    obtain ⟨r, hr, hv⟩ := (RangeTypes.entryOf_T fok entry).1 k v hk
    refine ⟨r, hr, ?_⟩
    rw [a2, Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hv).1]; exact hv
  rw [(RangeTypes.mergeRanges_T _ _ _ a1 a4 hbefore).2.1]
  exact a4

theorem splitLiveRanges_paramsT {source : RTL.function} {types : RTLtyping.regenv}
    {st : RangeState} {params : IndexMap} {instrs : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges source types = .ok (st, params, instrs)) :
    RangeTypes.MapT types st.variables params := by
  unfold splitLiveRanges at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact splitRanges_paramsT _ _ _ _ _

/-- A map `RangeOf` reads is the parameter map or one of an entry's four maps. -/
theorem rangeOf_maps {P : IndexMap} {st : RangeState} {m : IndexMap}
    (hm : m ∈ P :: st.entries.toList.flatMap (fun e : RangeInfo =>
      [e.before, e.after, e.uses, e.definitions])) :
    m = P ∨ ∃ j : Nat, ∃ e : RangeInfo, st.entries[j]? = some e ∧
      (m = e.before ∨ m = e.after ∨ m = e.uses ∨ m = e.definitions) := by
  rcases List.mem_cons.1 hm with h | h
  · exact .inl h
  · obtain ⟨e, he, hme⟩ := List.mem_flatMap.1 h
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
    refine .inr ⟨j, e, ?_, by simpa using hme⟩
    rw [Array.getElem?_eq_getElem (by simpa using hj)]
    simp only [Array.getElem_toList] at hje
    rw [hje]

theorem rangeOf_owner {owner : Nat → Option Nat} {st : RangeState} {P : IndexMap}
    (ho : RangeOrigins.Owned owner st) (hg : RangeOrigins.Good owner P) {m : IndexMap}
    (hm : m ∈ P :: st.entries.toList.flatMap (fun e : RangeInfo =>
      [e.before, e.after, e.uses, e.definitions])) {k i : Nat} (hi : m[k]? = some i) :
    owner i = some k := by
  rcases rangeOf_maps hm with rfl | ⟨j, e, hj, he⟩
  · exact hg _ _ hi
  · have hE := ho.entries j
    rw [hj, Option.getD_some] at hE
    rcases he with rfl | rfl | rfl | rfl
    · exact hE.1 _ _ hi
    · exact hE.2.1 _ _ hi
    · exact hE.2.2.1 _ _ hi
    · exact hE.2.2.2 _ _ hi

theorem rangeOf_mapT {types : RTLtyping.regenv} {st : RangeState} {P : IndexMap}
    (hT : RangeTypes.TI types st) (hP : RangeTypes.MapT types st.variables P) {m : IndexMap}
    (hm : m ∈ P :: st.entries.toList.flatMap (fun e : RangeInfo =>
      [e.before, e.after, e.uses, e.definitions])) :
    RangeTypes.MapT types st.variables m := by
  rcases rangeOf_maps hm with rfl | ⟨j, e, hj, he⟩
  · exact hP
  · have hE := hT.maps e (Array.mem_toList_iff.2 (Array.mem_of_getElem? hj))
    rcases he with rfl | rfl | rfl | rfl
    · exact hE.1
    · exact hE.2.1
    · exact hE.2.2.1
    · exact hE.2.2.2

theorem regKey_pos (r : reg) : 0 < regKey r := by
  unfold regKey; exact Foundation.Numbers.Rocq.Coq.posToNat_positive r

theorem sameCFG_preds {a b : Array XBlock} (h : LivenessSound.SameCFG a b) {i : Nat} {x : XBlock}
    (hx : a[i]? = some x) : ∃ y, b[i]? = some y ∧ x.predecessors = y.predecessors := by
  have := h i
  rw [hx] at this
  cases hy : b[i]? with
  | none => rw [hy] at this; cases this
  | some y =>
      rw [hy] at this
      simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape, Prod.mk.injEq] at this
      exact ⟨y, rfl, this.2.2⟩

/-! ## The final round -/

theorem roundsTrace_round {cfg : Config.CompilerConfig} {context : AllocationContext}
    {original : XFunction} :
    ∀ round spilled g L c tg, roundsTrace cfg context original round spilled = .ok (g, L, c, tg) →
      (∃ round' spilled' reused,
        (if round' == 0 then pure (original, 0) else insertSpills original spilled' round') =
          (.ok (g, reused) : Except String (XFunction × Nat))) ∧
      findColoring cfg context g L = .ok c
  | round, spilled, g, L, c, tg, h => by
      unfold roundsTrace at h
      dsimp only at h
      split at h
      all_goals
        rename_i hc
        obtain ⟨⟨g', n⟩, hg, h⟩ := ex_bind_eq_ok h
        have hg' : (if round == 0 then pure (original, 0) else insertSpills original spilled round) =
            (.ok (g', n) : Except String (XFunction × Nat)) := by
          simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact hg
        obtain ⟨L', hL', h⟩ := ex_bind_eq_ok h
        obtain ⟨c', hc', h⟩ := ex_bind_eq_ok h
        obtain ⟨needed, _, h⟩ := ex_bind_eq_ok h
        split at h
        · obtain ⟨⟨x, a, b⟩, hx, h⟩ := ex_bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨⟨round, spilled, n, hg'⟩, hc'⟩
        · split at h
          · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h
          · split at h
            · exact roundsTrace_round _ _ g L c tg h
            · cases h
termination_by _ spilled => original.variables.size - spilled.size

theorem trace_round {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : Backend.RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    (∃ round' spilled' reused,
      (if round' == 0 then pure ((eliminateDeadCode t.initial t.initialLiveness).1, 0)
        else insertSpills (eliminateDeadCode t.initial t.initialLiveness).1 spilled' round') =
        (.ok (t.function, reused) : Except String (XFunction × Nat))) ∧
      findColoring cfg context t.function t.liveness = .ok t.coloring := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨⟨g, L, c, tg⟩, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact roundsTrace_round _ _ _ _ _ _ hr
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

/-- Two entry-move shapes for the same moves have the same parallel-move destinations. -/
theorem snd_nodup_transfer {p1 p2 : List (Nat × Nat)} {moves : List XInstruction} {a b c d : Nat}
    (h1 : moves = entryCode p1 a b ∨ ∃ s d tmp, p1 = [(s, d)] ∧ moves = [.reload s tmp, .spill tmp d])
    (h2 : moves = entryCode p2 c d ∨ ∃ s d tmp, p2 = [(s, d)] ∧ moves = [.reload s tmp, .spill tmp d])
    (hn : (p1.map Prod.snd).Nodup) : (p2.map Prod.snd).Nodup := by
  match p2, h2 with
  | [], _ => simp
  | [_], _ => simp
  | x :: y :: rest, h2 =>
      rcases h2 with h2 | ⟨_, _, _, h, _⟩
      · simp only [entryCode] at h2
        rcases h1 with h1 | ⟨_, _, _, -, h1⟩
        · rw [h1] at h2
          unfold entryCode at h2
          split at h2
          · simp at h2
          · simp at h2
          · simp only [List.cons.injEq, XInstruction.parmove.injEq, and_true] at h2
            rw [← h2.2.1]; exact hn
        · rw [h1] at h2; simp at h2
      · simp at h

/-! ## Assembly -/

open SpillLiveness TraceConflicts in
/-- **E7.** -/
theorem entryLayoutFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : RTLtyping.regenv) (henv : RTLtyping.type_function cfg f = .OK env) :
    EntryLayout.EntryLayoutFacts cfg context f env := by
  intro t ht
  obtain ⟨types, htypes, hinit, hL0, instrs, hsplitT⟩ := trace_initial ht
  rw [henv] at htypes
  cases htypes
  have hwt := RTLtyping.type_function_correct cfg f _ henv
  obtain ⟨hwf0, hno0, hpred0, hready0, -⟩ := Outcome.of_ok (buildXTL_spec cfg f _ hwt) hinit
  obtain ⟨-, -, hvars1, hentry1, -⟩ := eliminateDeadCode_wf t.initial t.initialLiveness hwf0 hno0
  obtain ⟨-, -, hcfg⟩ := trace_liveness cfg context f t ht hpred0
  have hfin := trace_final ht
  obtain ⟨R, P, I, entry, locations, code0, hsplit, hfind, hbsize, hentry0, hblocksI, hlast0, hRV,
    hloclen, hlocs, hdlen, hshape, htemps, hpre⟩ := buildXTL_entry hinit
  rw [hsplitT] at hsplit
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsplit
  obtain ⟨hR, hP, -⟩ := hsplit
  subst hR
  subst hP
  obtain ⟨owner, hown, hgood⟩ := RangeOrigins.splitLiveRanges_owned hsplitT
  have hparams := splitLiveRanges_params hsplitT
  have hTI := BuiltinFacts.splitLiveRanges_types hsplitT
  have hPT := splitLiveRanges_paramsT hsplitT
  have hvarsT : t.initial.variables.size ≤ t.function.variables.size ∧
      ∀ v < t.initial.variables.size, t.function.variables[v]? = t.initial.variables[v]? := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hvars1]; exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · have := insertSpills_ext hs
      rw [hvars1] at this
      exact ⟨this.1, this.2.1⟩
  -- a range root is an unfixed split variable of the final round
  have hroot : ∀ x k, RangeOf t x k →
      x < t.ranges.parents.size ∧ x < t.function.variables.size ∧
        t.function.variables[x]? = t.ranges.variables[x]? ∧
        fixedAt t.function.variables x = none := by
    rintro x k ⟨m, hm, i, hi, rfl⟩
    obtain ⟨hlt, hfx⟩ := root_unfixed hown (rangeOf_owner hown hgood hm hi)
    have hlt' : rangeRoot t.ranges.parents i < t.initial.variables.size := Nat.lt_of_lt_of_le hlt hRV
    have heq : t.function.variables[rangeRoot t.ranges.parents i]? =
        t.ranges.variables[rangeRoot t.ranges.parents i]? := by
      rw [hvarsT.2 _ hlt', hpre.2 _ hlt]
    refine ⟨hown.sizes ▸ hlt, Nat.lt_of_lt_of_le hlt' hvarsT.1, heq, ?_⟩
    unfold fixedAt at hfx ⊢
    rw [heq]; exact hfx
  -- the final round's entry is the initial entry block
  have hTentry : t.function.entry = I.size := by
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · rw [hg, hentry1, hentry0]
    · have hB : ∃ B, (eliminateDeadCode t.initial t.initialLiveness).1.blocks[
          (eliminateDeadCode t.initial t.initialLiveness).1.entry]? = some B := by
        rw [hentry1, hentry0, eliminateDeadCode_blocks, hlast0]
        exact ⟨_, rfl⟩
      obtain ⟨B, hB⟩ := hB
      rw [(insertSpills_entry hB hs).1, hentry1, hentry0]
  refine {
    entry_preds := ?_
    range_unfixed := fun x k h => (hroot x k h).2.2.2
    range_key := ?_
    pairs_nodup := ?_
    range_type := ?_
    colour := ?_
    reload_reg := ?_
    params_mapped := hparams }
  · intro b hb
    rw [hTentry] at hb
    obtain ⟨y, hy, hys⟩ := sameCFG_preds hcfg hb
    rw [hlast0] at hy; cases hy; exact hys
  · rintro x k ⟨m, hm, i, hi, rfl⟩
    obtain ⟨r, hr, -⟩ := rangeOf_mapT hTI hPT hm k i hi
    rw [← hr]; exact regKey_pos r
  · intro eb'
    obtain ⟨eb, hnd, -⟩ := entryBlock_ext cfg context f t ht
    have hbl : eb'.block = eb.block := Option.some.inj (eb'.block_get.symm.trans eb.block_get)
    have hmv : eb'.moves = eb.moves := by
      have := eb'.block_code
      rw [hbl, eb.block_code] at this
      exact (List.append_cancel_right this).symm
    have w1 : eb.moves = entryCode eb.pairs eb.integerTemp eb.floatTemp ∨
        ∃ s d tmp, eb.pairs = [(s, d)] ∧ eb.moves = [.reload s tmp, .spill tmp d] := by
      rcases eb.moves_shape with h | ⟨s, d, tmp, h1, h2, -⟩
      · exact .inl h
      · exact .inr ⟨s, d, tmp, h1, h2⟩
    have w2 : eb.moves = entryCode eb'.pairs eb'.integerTemp eb'.floatTemp ∨
        ∃ s d tmp, eb'.pairs = [(s, d)] ∧ eb.moves = [.reload s tmp, .spill tmp d] := by
      rw [← hmv]
      rcases eb'.moves_shape with h | ⟨s, d, tmp, h1, h2, -⟩
      · exact .inl h
      · exact .inr ⟨s, d, tmp, h1, h2⟩
    exact snd_nodup_transfer w1 w2 hnd
  · intro x k hR
    obtain ⟨h1, h2, h3, -⟩ := hroot x k hR
    refine ⟨h1, h2, ?_⟩
    intro r hr
    obtain ⟨m, hm, i, hi, rfl⟩ := hR
    rw [← hr] at hi
    have := RangeTypes.TI.root hTI (rangeOf_mapT hTI hPT hm) r i hi
    unfold variableInfo
    rw [h3, this]; rfl
  · intro x hx hfix
    have hcol := hfin.2.2.1
    have hsz := Provenance.findColoring_size cfg context _ _ _ hcol
    have hlt : x < t.coloring.locations.size := hsz ▸ hx
    have hunf : (variableInfo t.function x).fixed = none := by
      unfold variableInfo
      unfold fixedAt at hfix
      rw [Array.getElem?_eq_getElem hx] at hfix ⊢
      simpa using hfix
    have hget := Array.getElem?_eq_getElem hlt
    have hloc : ColoringSound.locOf t.coloring x = t.coloring.locations[x] := by
      unfold ColoringSound.locOf; rw [hget]; rfl
    generalize hl : t.coloring.locations[x] = l at hget hloc
    have hnl := FixedKinds.trace_noLocal ht
    cases l with
    | R m =>
        refine .inl ⟨m, hloc, fun he => ?_⟩
        subst he
        exact NoFP0.findColoring_good cfg context _ _ _ hcol x _ hget
          (by unfold NoFP0.Good; rw [hunf]; exact fun h => nomatch h) rfl
    | S sl o ty =>
        have hsl := BuiltinFacts.findColoring_local cfg context _ _ _ hcol x sl o ty hget
          (fun sl' d t' h => by rw [hunf] at h; cases h)
        subst hsl
        refine .inr ⟨o, ty, ?_, hloc, ?_⟩
        · exact ColourTypes.findColoring_nonneg cfg context _ _ _ hcol
            (fun i o' ty' h => hnl i o' ty' (fixedAt_of_variableInfo h)) x o ty hget
        · rcases ColourTypes.findColoring_slotType cfg context _ _ _ hcol x _ o ty hget with
            ⟨j, hj⟩ | h | h
          · exact absurd (fixedAt_of_variableInfo hj) (hnl j o ty)
          · exact .inl h
          · exact .inr h
  · intro b s tmp rest hb hbi
    obtain ⟨eb, -, htmp⟩ := entryBlock_ext cfg context f t ht
    have hbl : eb.block = b := Option.some.inj (eb.block_get.symm.trans hb)
    have hcode := eb.block_code
    rw [hbl, hbi] at hcode
    have hge : t.initial.variables.size ≤ tmp := by
      rcases eb.moves_shape with h | ⟨s', d', tmp', -, h2, -⟩
      · rw [h] at hcode
        unfold entryCode at hcode
        split at hcode <;> simp at hcode
      · rw [h2] at hcode
        simp only [List.cons_append, List.cons.injEq, XInstruction.reload.injEq] at hcode
        exact hcode.1.2 ▸ htmp s' d' tmp' h2
    obtain ⟨⟨round, spilled, reused, hround⟩, hcol⟩ := trace_round ht
    have hready := eliminateDeadCode_spillReady t.initial t.initialLiveness hready0
    obtain ⟨-, htemps⟩ := Provenance.round_registers cfg context _ spilled round t.function reused
      t.liveness t.coloring hready hround hcol
    have hrt : Provenance.IsRegisterTemp t.function tmp :=
      ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb), .reload s tmp, by rw [hbi]; simp,
        by simp [Provenance.registerTemps]⟩
    obtain ⟨r, hr⟩ := htemps tmp hrt
    have hsz := Provenance.findColoring_size cfg context _ _ _ hcol
    have hlt : tmp < t.function.variables.size := by
      rw [← hsz]; exact (Array.getElem?_eq_some_iff.mp hr).1
    refine ⟨⟨r, by unfold ColoringSound.locOf; rw [hr]; rfl⟩, ?_, hlt⟩
    unfold fixedAt
    rw [Array.getElem?_eq_getElem hlt]
    simp only [Option.bind_some]
    rcases hfin.1 with hg | ⟨sp, rd, n, hs⟩
    · have : t.function.variables.size = t.initial.variables.size := by rw [hg, hvars1]
      omega
    · have hx := (insertSpills_ext hs).2.2 tmp _ (by rw [hvars1]; exact hge)
        (Array.getElem?_eq_getElem hlt)
      exact hx

end CompCert4Lean.Allocator.Complete.EntryLayoutProof
