import CompCert4Lean.Allocator.Complete.ShapeProof
import CompCert4Lean.Allocator.Complete.SpillPreserve
import CompCert4Lean.Allocator.Complete.XTLEdgeProof

set_option autoImplicit false

/-!
# Blocks of RTL moves (`BudgetObligation.move`)

The XTL block of an RTL `Omove` holds only moves and its branch through every stage:
`makeBlock` emits `moveList` and the branch, dead-code elimination keeps moves and branches, and
spill rounds turn moves into moves, reloads and spills.
-/

namespace CompCert4Lean.Allocator.Complete.MoveBlock

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Backend.AllocationComplete CompCert4Lean.Backend.Locations
open CompCert4Lean.Allocator.Complete.ShapeKeys CompCert4Lean.Allocator.Complete.AnnotationEdges
open CompCert4Lean.Allocator.Complete.EntryPremises (EmitsAll)
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

/-- Every instruction is a move-like one or the branch to `s`. -/
def MovesBranch (s : RTL.node) (y : XInstruction) : Prop := xtok y = .mv ∨ y = .branch s

/-- The code of a block for RTL `ins`: only moves and the branch when `ins` is a move. -/
def MB (ins : RTL.instruction) (code : List XInstruction) : Prop :=
  ∀ a d s, ins = .Iop .Omove [a] d s → ∀ y ∈ code, MovesBranch s y

theorem ret_makeBlock_mb (cfg : Config.CompilerConfig) (sg : Common.AST.signature)
    (types : RTLtyping.regenv) (ranges : RangeState) (info : RangeInfo) (ins : RTL.instruction) :
    Ret (makeBlock cfg sg types ranges info ins) (MB ins) := by
  intro st code st' h a d s hins
  subst hins
  revert h
  refine (?_ : Ret (makeBlock cfg sg types ranges info (.Iop .Omove [a] d s))
    (fun code => ∀ y ∈ code, MovesBranch s y)) st code st'
  unfold makeBlock
  simp only
  split
  · exact Ret.bind (ret_liftM fun r hr => (SlotBuild.moveList_ok hr).2) fun r hr => ret_pure
      fun y hy => by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · obtain ⟨u, w, rfl, -, -⟩ := hr y hy; exact .inl rfl
        · exact .inr rfl
  · exact ret_throw _ _

/-- Block `k < ins.size` of `buildXTL` is built from instruction `k`. -/
theorem buildXTL_mb (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} {ranges params ins} (hv : splitLiveRanges f types = .ok (ranges, params, ins))
    (h : buildXTL cfg f types = .ok X) :
    ∀ k (hk : k < ins.size) b, X.blocks[k]? = some b → MB ins[k].2 b.instructions := by
  unfold buildXTL at h
  simp only [bind, Except.bind, hv] at h
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Loop (pre : List Nat) (arr : Array XBlock) : Prop :=
    arr.size = pre.length ∧ ∀ (k : Nat) (b : XBlock), arr[k]? = some b → ∃ i, pre[k]? = some i ∧
      ∃ p : RTL.node × RTL.instruction, ins[i]? = some p ∧ MB p.2 b.instructions
  have hq := Ret.bind (P := Loop (List.range' 0 ins.size))
    (Q := fun arr : Array XBlock => ∀ k (hk : k < ins.size) b, arr[k]? = some b →
      MB ins[k].2 b.instructions) ?_ ?_ _ _ _ hw
  · exact hq
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine (forIn'_ret Loop _ [] _ _ ?_ (by simp [Loop])).mono (fun arr h => by simpa using h)
    intro x hx arr pre ⟨hsize, hblocks⟩
    refine Ret.bind (ret_makeBlock_mb cfg _ types ranges _ _) fun code hc => ret_pure ⟨_, rfl, by simp [hsize], ?_⟩
    intro k b hb
    rw [Array.getElem?_push] at hb
    split at hb
    · rename_i hk; subst hk; cases hb
      exact ⟨x, by simp [hsize], _, Array.getElem?_eq_getElem _, hc⟩
    · obtain ⟨i, hi, hrest⟩ := hblocks k b hb
      exact ⟨i, by rw [List.getElem?_append_left (by
        have := (Array.getElem?_eq_some_iff.mp hb).1; omega)]; exact hi, hrest⟩
  · intro arr ⟨hsize, hblocks⟩
    split
    · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun code _ =>
        ret_pure fun k hk b hb => ?_
      have hk' : k < arr.size := by simp [hsize]; omega
      rw [Array.getElem?_push_lt (by simpa using hk')] at hb
      obtain ⟨i, hi, p, hp, hmb⟩ := hblocks k arr[k] (Array.getElem?_eq_getElem hk')
      rw [List.getElem?_range'] at hi
      simp only [Nat.zero_add, Nat.one_mul, Option.some.injEq] at hi
      subst hi
      rw [Array.getElem?_eq_getElem hk] at hp
      cases hp
      simp only [Option.some.injEq] at hb
      subst hb
      rw [Array.getElem_modify]
      split <;> exact hmb
      exact hk
    · exact ret_throw _ _

theorem mb_erase {s : RTL.node} {x y : XInstruction}
    (h : SpillPreserve.erase y = SpillPreserve.erase x) (hx : MovesBranch s x) : MovesBranch s y := by
  rcases hx with hx | rfl
  · cases x <;> simp [xtok] at hx <;> cases y <;> simp [SpillPreserve.erase] at h <;>
      simp [MovesBranch, xtok]
  · cases y <;> simp [SpillPreserve.erase] at h <;> simp_all [MovesBranch, xtok]

theorem mb_eliminate (F : XFunction) {s : RTL.node} {x : XInstruction} (A : IndexSet)
    (hx : MovesBranch s x) : ∀ y ∈ eliminateInstruction F x A, MovesBranch s y := by
  intro y hy
  rcases SpillPreserve.eliminateInstruction_cases F x A y hy with rfl | he |
    ⟨ss, ds, it, ft, rfl, ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩
  · exact hx
  · exact mb_erase he hx
  · exact .inl rfl
  · exact .inl rfl

/-- **Blocks of RTL moves hold only moves and their branch**, in the final round. -/
theorem trace_mb {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (ht : allocateTrace cfg context f = .ok t) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hi : i ≠ t.function.entry) {a d : Registers.reg}
    {s : RTL.node} (hins : PTree.get b.source f.fn_code = some (.Iop .Omove [a] d s)) :
    ∀ y ∈ b.instructions, MovesBranch s y := by
  obtain ⟨types, -, hsplit, hbuild, -⟩ := XTLEdge.trace_build ht
  obtain ⟨hrel, hsame⟩ := XTLEdge.trace_rel ht
  have hF := (XTLEdge.buildXTL_final hsplit hbuild).transfer hrel hsame
  let ins := (PTree.elements f.fn_code).toArray
  let Q : Nat → XInstruction → Prop := fun k y =>
    ∀ (hk : k < ins.size) a d s, ins[k].2 = .Iop .Omove [a] d s → MovesBranch s y
  have h0 : SpillPreserve.BlocksQ Q t.initial.blocks := fun k b hk y hy hlt a d s he =>
    buildXTL_mb cfg f types hsplit hbuild k hlt b hk a d s he y hy
  have h1 : SpillPreserve.BlocksQ Q (eliminateDeadCode t.initial t.initialLiveness).1.blocks :=
    SpillPreserve.eliminateDeadCode_preserves _ _ Q fun k b hk x hx A y hy hlt a d s he =>
      mb_eliminate _ A (h0 k b hk x hx hlt a d s he) y hy
  have h2 : SpillPreserve.BlocksQ Q t.function.blocks := by
    rcases (TraceConflicts.trace_final ht).1 with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact h1
    · refine SpillPreserve.insertSpills_preserves Q h1 (fun age k b hk x hx => ?_) hs
      refine SpillPreserve.spillInstruction_codeP (fun _ _ => ⟨?_, ?_, ?_⟩) sp age x fun y hy => ?_
      · exact fun _ _ _ _ _ => .inl rfl
      · exact fun _ _ _ _ _ => .inl rfl
      · exact fun _ _ _ _ _ => .inl rfl
      · exact fun hlt a d s he => mb_erase hy (h1 k b hk x hx hlt a d s he)
  obtain ⟨hsz, hent, hall⟩ := hF
  have hlt : i < ins.size := by
    have h1' := (Array.getElem?_eq_some_iff.mp hb).1
    have h2' : i < (PTree.elements f.fn_code).toArray.size + 1 := hsz ▸ h1'
    have h3' : i ≠ (PTree.elements f.fn_code).toArray.size := hent ▸ hi
    show i < (PTree.elements f.fn_code).toArray.size
    omega
  obtain ⟨b', hb', hsrc, -⟩ := hall i hlt
  rw [hb] at hb'; cases hb'
  have hget : PTree.get (PTree.elements f.fn_code).toArray[i].1 f.fn_code =
      some (PTree.elements f.fn_code).toArray[i].2 :=
    PTree.elements_complete_proof _ _ _
      (List.getElem_mem (l := PTree.elements f.fn_code) (n := i) hlt)
  rw [hsrc] at hins
  intro y hy
  exact h2 i b hb y hy hlt a d s (Option.some.inj (hget.symm.trans hins))

/-! ## The key premise -/

/-- The RTL move `dst := src` renames key `dst` to key `src`. -/
def ren (src dst : Registers.reg) (k : Nat) : Nat :=
  if regKey (Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat k) = regKey dst then regKey src else k

/-- A key trace through the block of an RTL move `dst := src`: keys flow along the moves and
pass the branch, they contain the end annotation's holds renamed by the move, are contained in
the start annotation's holds, and fit the types. -/
structure MoveKeyTrace (env : regenv) (t : Trace) (origin : Array (List Nat))
    (src dst : Registers.reg) (i : Nat) (xs : List XInstruction) (K : Nat → Nat → List Nat) :
    Prop where
  finish : ∀ x ∈ t.liveness.after[i]?.getD {},
    ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) x, ren src dst k ∈ K xs.length x
  start : ∀ x ∈ liveAt t i xs 0, ∀ k ∈ K 0 x,
    k ∈ holdsOf origin ((holdsAtBlocks t origin).1[i]?.getD {}) x
  types : ∀ p ≤ xs.length, TypeFit env t (K p) (liveAt t i xs p)
  flow : ∀ p (hp : p < xs.length), xtok xs[p] = .mv →
    KeyFlow xs[p] (K p) (K (p + 1)) (liveAt t i xs (p + 1))
  pass : ∀ p (hp : p < xs.length) s, xs[p] = .branch s →
    Pass (K p) (K (p + 1)) (liveAt t i xs (p + 1))

/-- **Allocator statement.** Every non-entry block of an RTL move has a renaming key trace. -/
def MoveKeys (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : regenv) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.function.blocks[i]? = some b → i ≠ t.function.entry →
    ∀ src dst s, PTree.get b.source f.fn_code = some (.Iop .Omove [src] dst s) →
      ∃ K, MoveKeyTrace env t origin src dst i b.instructions K

/-! ## Moves along a renaming key trace -/

theorem moves_segment {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (hms : MoveStepFacts cfg context f) (hside : MoveSideFacts cfg context f) {t : Trace}
    (ht : allocateTrace cfg context f = .ok t) (env : regenv) {i : Nat} {b : XBlock}
    (hb : t.function.blocks[i]? = some b) (hne : i ≠ t.function.entry)
    {K : Nat → Nat → List Nat}
    (hflow : ∀ p (hp : p < b.instructions.length), xtok b.instructions[p] = .mv →
      KeyFlow b.instructions[p] (K p) (K (p + 1)) (liveAt t i b.instructions (p + 1)))
    (htypes : ∀ p ≤ b.instructions.length, TypeFit env t (K p) (liveAt t i b.instructions p)) :
    ∀ (seg pre post : List XInstruction), b.instructions = pre ++ seg ++ post →
      (∀ x ∈ seg, xtok x = .mv) →
      ∀ slot c slot', allocatedStackWords t.coloring ≤ slot → EmitsAll t.coloring seg slot c slot' →
      ∃ mv, ExtractsAs c mv ∧ ∀ e,
        Below t (K (pre.length + seg.length)) (liveAt t i b.instructions (pre.length + seg.length)) e →
        ∃ e', track_moves env mv e = some e' ∧
          Below t (K pre.length) (liveAt t i b.instructions pre.length) e'
  | [], pre, post, _, _, slot, c, slot', _, hem => by
      cases hem
      exact ⟨[], ShapeProof.extractsAs_nil, fun e he => ⟨e, rfl, by simpa using he⟩⟩
  | x :: seg, pre, post, hsplit, hmv, slot, c, slot', hslot, hem => by
      cases hem with
      | cons _ _ _ middle _ cx crest hx hrest =>
      have hsplit' : b.instructions = pre ++ x :: (seg ++ post) := by simpa using hsplit
      obtain ⟨mvx, hex, hstep⟩ := hms t ht env i b hb hne pre x (seg ++ post) hsplit'
        (hmv x List.mem_cons_self) slot cx middle hslot hx
        (hside t ht i b hb hne pre x (seg ++ post) hsplit' (hmv x List.mem_cons_self) slot hslot)
      have hsplit2 : b.instructions = (pre ++ [x]) ++ seg ++ post := by simpa using hsplit
      obtain ⟨mvr, her, hrestT⟩ := moves_segment hms hside ht env hb hne hflow htypes seg
        (pre ++ [x]) post hsplit2 (fun y hy => hmv y (List.mem_cons_of_mem _ hy)) middle crest slot'
        (Nat.le_trans hslot (EntryBlockProof.emitInstruction_slot _ _ _ _ hx)) hrest
      refine ⟨mvx ++ mvr, ShapeProof.extractsAs_append hex her, fun e he => ?_⟩
      have hlen : (pre ++ [x]).length + seg.length = pre.length + (x :: seg).length := by
        simp; omega
      obtain ⟨e1, he1, hb1⟩ := hrestT e (by rw [hlen]; exact he)
      obtain ⟨hl0, hl1⟩ := ShapeProof.liveAt_split (t := t) (i := i) (pre := pre) (x := x)
        (rest := seg ++ post)
      rw [← hsplit'] at hl0 hl1
      have hp : pre.length < b.instructions.length := by rw [hsplit']; simp
      have hxp : b.instructions[pre.length] = x := by simp [hsplit']
      have hfl : KeyFlow x (K pre.length) (K (pre.length + 1))
          (liveAt t i b.instructions (pre.length + 1)) := by
        have := hflow pre.length hp (by rw [hxp]; exact hmv x List.mem_cons_self)
        rwa [hxp] at this
      have hty1 := htypes (pre.length + 1) (by omega)
      have hty0 := htypes pre.length (by omega)
      rw [hl1] at hfl hty1
      rw [hl0] at hty0
      have hb1' : Below t (K (pre.length + 1))
          ((seg ++ post).foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})) e1 := by
        rw [← hl1]; simpa using hb1
      obtain ⟨e2, he2, hb2⟩ := hstep (K pre.length) (K (pre.length + 1)) e1 hfl hty1 hty0 hb1'
      refine ⟨e2, ?_, by rw [hl0]; exact hb2⟩
      rw [ShapeProof.track_moves_append, he1]
      exact he2

/-- The end equations renamed by the move are below the renamed key map. -/
theorem below_subst {t : Trace} {origin : Array (List Nat)} {H : Holds} {live : IndexSet}
    {w : String} {e : eqs} (h : equationsOf t origin H live w = .ok e) {K : Nat → List Nat}
    {src dst : Registers.reg} (hk : ∀ x ∈ live, ∀ k ∈ holdsOf origin H x, ren src dst k ∈ K x) :
    Below t K live (subst_reg dst src e) := by
  intro q hq
  rcases (subst_reg_charact dst src e q).1 hq with
    ⟨hq, hn⟩ | ⟨q0, ⟨hq0, hr⟩, rfl⟩
  · obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := (equationsOf_spec t origin H live w e h q).1 hq
    have : ren src dst key = key :=
      ite_eq_right fun e => hn (Foundation.Numbers.Rocq.Coq.posToNat_injective e)
    exact ⟨x, hx, l, hl, key, this ▸ hk x hx key hkey, rfl⟩
  · obtain ⟨x, hx, l, hl, key, hkey, rfl⟩ := (equationsOf_spec t origin H live w e h q0).1 hq0
    have : ren src dst key = regKey src := ite_eq_left (congrArg regKey hr)
    refine ⟨x, hx, l, hl, regKey src, this ▸ hk x hx key hkey, ?_⟩
    rw [ShapeProof.eqOf_regKey]; rfl

theorem pair_move {ins : RTL.instruction} {b : List LTL.instruction} {src dst : Registers.reg}
    {mv : moves} {s : RTL.node} (h : pair_instr_block ins b = some (.BSmove src dst mv s)) :
    ins = .Iop .Omove [src] dst s := by
  cases ins <;> simp only [pair_instr_block, pair_Iop_block] at h <;> (repeat' split at h) <;>
    simp_all

/-- **Move blocks** (`BudgetObligation.move`). -/
theorem move_ok {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : regenv} (hms : MoveStepFacts cfg context f) (hside : MoveSideFacts cfg context f)
    (MK : MoveKeys cfg context f env) (A : BudgetObligations.Annotated cfg context f)
    (n : RTL.node) (src dst : Registers.reg) (mv : moves) (s : RTL.node)
    (hsh : A.code n = some (.BSmove src dst mv s)) :
    ∃ M, MapWithin (subst_reg dst src) (A.after n) M ∧ MovesWithin env mv M (A.before n) := by
  obtain ⟨N⟩ := ShapeProof.nodeBlock A hsh
  have hins : N.ins = .Iop .Omove [src] dst s := pair_move N.pair
  have hget : PTree.get N.block.source f.fn_code = some (.Iop .Omove [src] dst s) := by
    rw [N.source, ← hins]; exact N.ins_get
  obtain ⟨K, hK⟩ := MK A.trace A.origin A.trace_ok A.origin_ok N.idx N.block N.block_get
    N.not_entry src dst s hget
  have hmb := trace_mb A.trace_ok N.block_get N.not_entry hget
  have ht := ShapeProof.block_tshaped N
  rw [hins] at ht
  obtain ⟨ms, ms', hms1, hms2, htok | htok⟩ := ht
  rotate_left
  · exfalso
    obtain ⟨xa, xb, hsplit, -, hb⟩ := ShapeProof.map_xtok_split (P := ms)
      (Q := Tok.op X86.Op.Omove [src].length :: (ms' ++ [Tok.branch s])) (by simpa using htok)
    rcases xb with _ | ⟨y, ys⟩
    · simp at hb
    · simp only [List.map_cons, List.cons.injEq] at hb
      rcases hmb y (by simp [hsplit]) with h | rfl
      · rw [h] at hb; exact absurd hb.1 (by simp)
      · simp [xtok] at hb
  obtain ⟨xa, xb, hsplit, ha, hbtok⟩ := ShapeProof.map_xtok_split htok
  obtain ⟨y, rfl, hy⟩ := ShapeProof.single_of_map hbtok
  have hy := ShapeProof.xtok_branch hy
  subst hy
  have hem := N.emitted
  rw [hsplit] at hem
  obtain ⟨mid, ca, cb, hea, heb, hcode⟩ := EntryBlockProof.emitsAll_append hem
  rw [ShapeProof.emits_branch heb] at hcode
  obtain ⟨mv0, hex, htr⟩ := moves_segment hms hside A.trace_ok env N.block_get N.not_entry hK.flow
    hK.types xa [] [.branch s] (by simp [hsplit])
    (ShapeProof.allMv_of_map ha (allMv_append.2 ⟨hms1, hms2⟩)) N.slot ca mid N.slot_above hea
  have hpair := N.pair
  rw [hins, hcode] at hpair
  have hmv : mv = mv0 := by
    simp only [pair_instr_block, classify_operation, (hex [] _).1, List.append_nil,
      ShapeProof.extract_branch, List.reverse_reverse, ShapeProof.check_succ_self, ↓reduceIte,
      Option.some.injEq] at hpair
    injection hpair with _ _ h1
    exact h1.symm
  subst hmv
  refine ⟨subst_reg dst src (A.after n), fun e he => subst_reg_mono dst src he, fun e he => ?_⟩
  have hlen : xa.length < N.block.instructions.length := by rw [hsplit]; simp
  have hxb : N.block.instructions[xa.length] = .branch s := by simp [hsplit]
  have hpass := hK.pass xa.length hlen s hxb
  obtain ⟨hl0, hl1⟩ := ShapeProof.liveAt_split (t := A.trace) (i := N.idx) (pre := xa)
    (x := .branch s) (rest := [])
  rw [← hsplit] at hl0 hl1
  have hend : Below A.trace (K N.block.instructions.length)
      (liveAt A.trace N.idx N.block.instructions N.block.instructions.length)
      (subst_reg dst src (A.after n)) := by
    rw [ShapeProof.liveAt_length]; exact below_subst N.after hK.finish
  have hlenxs : N.block.instructions.length = xa.length + 1 := by rw [hsplit]; simp
  rw [hlenxs, hl1] at hend
  have hbr : Below A.trace (K xa.length) (liveAt A.trace N.idx N.block.instructions xa.length) e := by
    rw [hl0]
    rw [hl1] at hpass
    exact ShapeProof.below_pass hpass (fun z hz => by simpa [liveBefore] using hz)
      (fun q hq => hend q (he q hq))
  obtain ⟨e', he', hb'⟩ := htr e (by simpa using hbr)
  refine ⟨e', he', ?_⟩
  have hpost := (LivenessSound.trace_liveness cfg context f A.trace A.trace_ok
    (SlotSeparation.trace_predWF A.trace_ok)).2.1
  refine ShapeProof.le_of_below N.before ?_ hK.start (by simpa using hb')
  simpa [liveAt] using (hpost N.idx N.block N.block_get).2

end CompCert4Lean.Allocator.Complete.MoveBlock
