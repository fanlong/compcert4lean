import CompCert4Lean.Allocator.Complete.KeyAssembly
import CompCert4Lean.Allocator.Complete.MoveBlockProof

/-!
# `MoveBlock.MoveKeys`, from the move blocks' allocator facts

The key trace of the block of an RTL move `dst := src` is `KeyTraceProof.keys`. Its `start`,
`flow` and `pass` fields hold by construction, and `types` is `KeyFinish.KeysFit`. The `finish`
field has two cases:

* a key other than `dst`'s follows the invariant `KeyFinish.inv_trace`;
* `dst`'s key is renamed to `src`'s. It comes from the block's start holds along the moves
  (`MoveChain`).

The allocator statements used here are scoped to move blocks:

* `MoveShape` (proved here, `moveShape`): the block is only moves and the branch;
* `MoveRoots`: the range roots it defines originate from `dst`;
* `MoveChain`: a variable live after the block that holds `dst`'s key in the end holds received
  `src`'s key along the moves.
-/

namespace CompCert4Lean.Allocator.Complete.MoveKeysProof

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof KeyFinish MoveBlock
open CompCert4Lean.Config (CompilerConfig)

/-- A property of the non-entry final-round blocks of RTL moves. -/
def AtMove (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (P : Trace → Array (List Nat) → Nat → XBlock → reg → reg → Prop) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ src dst s, PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s) →
      P t origin i b src dst

/-- **Allocator statement.** The block of an RTL move is only moves and the branch. -/
def MoveShape (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtMove cfg context f fun _ _ _ b _ _ =>
    ∀ y ∈ b.instructions, ShapeMatching.xtok y = .mv ∨ ∃ n, y = .branch n

/-- **Allocator statement.** Every range root the block of an RTL move defines originates
from its destination. -/
def MoveRoots (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtMove cfg context f fun _ origin _ b _ dst =>
    ∀ x ∈ b.instructions, ∀ z ∈ xtlDefs x, ∀ k ∈ origin[z]?.getD [], k = regKey dst

/-- **Allocator statement.** A variable live after the block of an RTL move `dst := src` that
holds `dst`'s key in the end holds received a value holding `src`'s key in the start holds, along
the block's moves. -/
def MoveChain (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  AtMove cfg context f fun t origin i b src dst =>
    ∀ z ∈ t.liveness.after[i]?.getD {},
      regKey dst ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z →
      regKey src ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {})
        (b.instructions.foldr flowSrc z)

theorem lost_src {origin : Array (List Nat)} {xs : List XInstruction} {src dst : reg} {s : RTL.node} :
    regKey src ∉ lost origin (.Iop .Omove [src] dst s) xs := by
  intro h
  simp only [lost, lostDefs, List.mem_filter] at h
  have h1 := h.1
  unfold closedDefs at h1
  by_cases hsm : selfMove (.Iop .Omove [src] dst s) = true
  · rw [if_pos hsm] at h1; simp at h1
  · rw [if_neg hsm] at h1
    simp [RTL.instr_defs] at h1
    apply hsm
    have := RangeTypes.regKey_inj h1
    subst this
    simp [selfMove, X86.Op.is_move_operation]

/-! ## `MoveShape`

`makeBlock` turns an RTL move into moves and the branch, and the later stages keep moves as
moves (`ShapeMatching.Pieces`). -/

section Shape

open ShapeMatching

/-- The tokens of a block of RTL move are moves and the branch, as for `Inop`. -/
def MoveTok (f : RTL.function) (b : XBlock) : Prop :=
  ∀ src dst s, PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s) →
    TShaped (.Inop s) (b.instructions.map xtok)

theorem ret_makeBlock_move (cfg : CompilerConfig) (sg : Common.AST.signature)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (i : RTL.instruction) :
    Ret (makeBlock cfg sg types ranges info i) (fun xs => ∀ src dst s,
      i = .Iop .Omove [src] dst s → TShaped (.Inop s) (xs.map xtok)) := by
  by_cases hi : ∃ src dst s, i = .Iop .Omove [src] dst s
  · obtain ⟨src, dst, s, rfl⟩ := hi
    unfold makeBlock
    simp only
    split
    · refine Ret.bind (ret_moveList _ _) fun r hr => ret_pure ?_
      intro src' dst' s' h
      cases h
      exact ⟨r.map xtok, hr, by simp [xtok]⟩
    · exact Ret.bind (ret_throw _ (fun _ => False)) fun _ h => h.elim
  · exact Ret.mono (ret_any _) fun _ _ src dst s h => absurd ⟨src, dst, s, h⟩ hi

theorem buildXTL_moveTok (cfg : CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} (h : buildXTL cfg f types = .ok X) : ∀ b ∈ X.blocks.toList, MoveTok f b := by
  unfold buildXTL at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hv
  have hins := splitLiveRanges_instructions hv
  obtain ⟨ranges, params, ins⟩ := v
  simp only at hins
  subst hins
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine (Ret.bind (P := fun arr : Array XBlock => ∀ b ∈ arr, MoveTok f b)
    (Q := fun arr : Array XBlock => ∀ b ∈ arr.toList, MoveTok f b) ?_ ?_ _ _ _ hw)
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine (forIn'_ret (fun _ (arr : Array XBlock) => ∀ b ∈ arr, MoveTok f b) _ [] _ _ ?_
      (by simp)).mono fun _ h => h
    intro x hx arr pre hshape
    simp only
    refine Ret.bind (ret_makeBlock_move _ _ _ _ _ _) fun code hc => ret_pure ⟨_, rfl, ?_⟩
    intro b hb
    rcases Array.mem_push.mp hb with hb | rfl
    · exact hshape b hb
    · intro src dst s hget
      refine hc src dst s ?_
      have hmem : (PTree.elements f.fn_code).toArray[x]'(by
          have h' := hx
          simp [List.mem_range'_1] at h'
          exact Nat.lt_of_lt_of_eq h' rfl) ∈ PTree.elements f.fn_code := by
        simp
      have h2 := PTree.elements_complete_proof _ _ _ hmem
      exact Option.some.inj (h2.symm.trans hget)
  · intro arr hshape
    split
    · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_parallel _ _) fun code hc =>
        ret_pure fun b hb => ?_
      rcases Array.mem_push.mp (Array.mem_toList_iff.mp hb) with hb | rfl
      · obtain ⟨b0, hb0, hs, hi⟩ := mem_modify_same (g := fun first =>
          { first with predecessors := arr.size :: first.predecessors }) (fun _ => ⟨rfl, rfl⟩) hb
        intro src dst s hget
        rw [hi]; exact hshape b0 hb0 src dst s (hs ▸ hget)
      · intro src dst s hget
        exact absurd ((entryNode_fresh f.fn_code).symm.trans hget) (by simp)
    · exact ret_throw _ _

/-- **`MoveShape`.** -/
theorem moveShape (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) :
    MoveShape cfg context f := by
  intro t origin ht _ i b hb _ src dst s hget
  obtain ⟨types, hinit⟩ := SlotBuild.trace_initial ht
  have hr := ShapeProof.trace_rel ht
  have hlt : i < t.initial.blocks.size := hr.size ▸ (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b0, hb0⟩ : ∃ b0, t.initial.blocks[i]? = some b0 := ⟨_, Array.getElem?_eq_getElem hlt⟩
  obtain ⟨b', hb', hs, hp⟩ := hr.block i b0 hb0
  rw [hb] at hb'; cases hb'
  have h0 := buildXTL_moveTok cfg f types hinit b0 (ShapeProof.mem_of_get hb0) src dst s
    (hs ▸ hget)
  obtain ⟨ms, hms, he⟩ := tshaped_of_pieces (.Inop s) hp h0
  intro y hy
  have hy' : xtok y ∈ ms ++ [.branch s] := he ▸ List.mem_map_of_mem hy
  rcases List.mem_append.mp hy' with h | h
  · exact .inl (hms _ h)
  · rw [List.mem_singleton] at h
    right; exact ⟨s, by cases y <;> simp_all [xtok]⟩

end Shape

/-- **`MoveKeys`**, from the move blocks' allocator facts and the key types. -/
theorem moveKeys_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hroots : MoveRoots cfg context f)
    (hchain : MoveChain cfg context f) (hty : KeysFit cfg context f env) :
    MoveKeys cfg context f env := by
  intro t origin ht ho i b hb hi src dst s hget
  let ins : RTL.instruction := .Iop .Omove [src] dst s
  have hsh := moveShape cfg context f t origin ht ho i b hb hi src dst s hget
  have hne : b.instructions ≠ [] := by
    have hT' : ShapeMatching.TShaped ins (b.instructions.map ShapeMatching.xtok) :=
      (ShapeProof.trace_xshaped ht).shape b (ShapeProof.mem_of_get hb) ins hget
    intro e; exact tshaped_ne_nil hT' (by rw [e]; rfl)
  have hwf := TraceConflicts.trace_wf ht
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  have F : InvFacts cfg t origin ins i b.instructions ((holdsAtBlocks t origin).1[i]?.getD {}) := {
    root := fun x hx z hz k hk => by
      rw [hroots t origin ht ho i b hb hi src dst s hget x hx z hz k hk]; rfl
    parmove := by
      intro x hx ss ds a c hxe
      subst hxe
      refine ⟨?_, SpillLiveness.parmoveWF_of_wf ((hwf.2 b hbm).2 _ hx)⟩
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx
      exact DstsNodup.dstsNodupFacts t ht i pre ss ds a c post ⟨b, hb, hi, hsplit, rfl⟩
    clob := by
      intro pre x post hxs z _
      have hx := hsh x (by rw [hxs]; simp)
      refine ⟨fun sg tgt args rs he => ?_, fun ef args res he => ?_⟩ <;> subst he <;>
        simp [ShapeMatching.xtok] at hx
    term := by
      intro pre x post hxs hx' z
      have hx := hsh x (by rw [hxs]; simp)
      rcases hx' with ⟨a, rfl⟩ | ⟨sg, tg, a, rfl⟩ <;> simp [ShapeMatching.xtok] at hx
    pos := KeyFinish.holdsAt_pos htype ht ho i b.instructions }
  refine ⟨keys cfg t origin ins i b.instructions, ?_, ?_, ?_, ?_, ?_⟩
  · -- finish
    intro z hz k hk
    have hk' := finish_hsub t origin (trace_predWF' ht) i b hb z k hk
    unfold blockHolds at hk'
    obtain ⟨hk1, hlost⟩ := mem_holdsClose (by rw [trace_source ht]; exact hget) hk'
    have hk1' : k ∈ holdsOf origin (holdsAt origin ((holdsAtBlocks t origin).1[i]?.getD {})
        b.instructions b.instructions.length) z := by simpa [holdsAt] using hk1
    have hpos := F.pos _ z k hk1'
    have hrawK : ∀ k', k' ∈ rawKeys cfg t ins (holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}))
        b.instructions b.instructions.length z →
        (origin[z]?.getD [] = [] → k' ∉ lost origin ins b.instructions) →
        k' ∈ keys cfg t origin ins i b.instructions b.instructions.length z := by
      intro k' hraw hl
      unfold keys
      rw [if_pos rfl, if_pos ⟨rfl, hne⟩]
      simp only [dropKey, deadKey, ins, X86.Op.is_move_operation, Option.isNone_some,
        Bool.false_eq_true, ite_false, closeKeys]
      split
      · rename_i hz0
        simp only [List.mem_filter]
        exact ⟨hraw, by simpa using hl (by simpa using hz0)⟩
      · exact hraw
    unfold ren
    split
    · rename_i hc
      rw [ShapeMatching.regKey_of_nat hpos] at hc
      subst hc
      refine hrawK _ ?_ (fun _ => lost_src)
      unfold rawKeys
      rw [List.take_length, foldl_chain _ _ hsh]
      exact hchain t origin ht ho i b hb hi src dst s hget z hz hk
    · rename_i hc
      refine hrawK _ ?_ hlost
      refine inv_trace F _ (Nat.le_refl _) z (by simpa [liveAt] using hz) k hk1' ?_
      intro e
      apply hc
      simp only [ins, resKey, Option.map_some, Option.some.injEq] at e
      rw [e, of_nat_regKey]
  · -- start
    intro z _ k hk
    rwa [keys_zero cfg t origin ins i b.instructions hne] at hk
  · -- types
    exact hty t origin ht ho htype i b hb hi ins hget
  · -- flow
    intro p hp hx
    exact flow_of hx (fun z => keys_succ_sub cfg t origin ins i b.instructions p hp z) _
  · -- pass
    intro p hp n hx
    refine pass_of (fun z => ?_) (fun z => keys_succ_sub cfg t origin ins i b.instructions p hp z) _
    rw [hx]; rfl

end CompCert4Lean.Allocator.Complete.MoveKeysProof
