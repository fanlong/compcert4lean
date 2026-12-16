import CompCert4Lean.Allocator.Complete.BudgetObligations
import CompCert4Lean.Allocator.Complete.ShapeMatching
import CompCert4Lean.Allocator.Complete.TraceConflicts

set_option autoImplicit false

/-!
# The XTL edge correspondence (`BudgetObligation.xtl_edge`)

Every RTL edge `n → s` of a paired block is an edge `i → j` of the final XTL function, with
`i` and `j` the unique non-entry blocks at `n` and `s`; `annotation` records the start and
end equations of those blocks at `s` and `n`.
-/

namespace CompCert4Lean.Allocator.Complete.XTLEdge

open CompCert4Lean.Backend CompCert4Lean.Backend.Allocation
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete.BudgetAnnotation
open CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Allocator.Complete.XTLFixed (ex_bind_eq_ok)
open CompCert4Lean.Allocator.Complete.TraceConflicts (trace_final)

theorem forIn_inv {α σ : Type} (P : List α → σ → Prop) (body : α → σ → Except String (ForInStep σ)) :
    ∀ (L pre : List α) (s0 s : σ), P pre s0 →
      (∀ x ∈ L, ∀ s pre' r, P pre' s → body x s = .ok r → ∃ s', r = .yield s' ∧ P (pre' ++ [x]) s') →
      forIn L s0 body = .ok s → P (pre ++ L) s
  | [], pre, s0, s, hp, _, h => by cases h; simpa using hp
  | x :: L, pre, s0, s, hp, hstep, h => by
      rw [List.forIn_cons] at h
      cases hb : body x s0 with
      | error e => rw [hb] at h; cases h
      | ok r =>
        rw [hb] at h
        obtain ⟨s', rfl, hp'⟩ := hstep x (by simp) s0 pre r hp hb
        have := forIn_inv P body L (pre ++ [x]) s' s hp'
          (fun y hy => hstep y (by simp [hy])) h
        simpa using this

/-- The annotation at node `n` is the start/end equations of the block with source `n`, when that
block is the only non-entry one with that source. -/
theorem annotation_get (t : Trace) (origin : Array (List Nat)) (ho : rangeOrigins t = .ok origin)
    {ann : PTree.t eqs × PTree.t eqs} (h : annotation t = .ok ann) (k : Nat) (b : XBlock)
    (hb : t.function.blocks[k]? = some b) (hk : k ≠ t.function.entry)
    (huniq : ∀ k2 b2, t.function.blocks[k2]? = some b2 → k2 ≠ t.function.entry →
      b2.source = b.source → k2 = k) :
    ∃ e1 e2, equationsOf t origin ((holdsAtBlocks t origin).1[k]?.getD {})
        (t.liveness.before[k]?.getD {}) "" = .ok e1 ∧
      equationsOf t origin ((holdsAtBlocks t origin).2[k]?.getD {})
        (t.liveness.after[k]?.getD {}) "" = .ok e2 ∧
      PTree.get b.source ann.1 = some e1 ∧ PTree.get b.source ann.2 = some e2 := by
  unfold annotation at h
  simp only [ho, bind, Except.bind] at h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  split at h
  · cases h
  rename_i r hr
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hw : ∀ H live w, equationsOf t origin H live w = equationsOf t origin H live "" :=
    fun _ _ _ => rfl
  let P (pre : List Nat) (s : PTree.t eqs × PTree.t eqs) : Prop :=
    ∀ j ∈ pre, ∀ bj, t.function.blocks[j]? = some bj → j ≠ t.function.entry →
      (∀ j2 ∈ pre, ∀ b2, t.function.blocks[j2]? = some b2 → j2 ≠ t.function.entry →
        b2.source = bj.source → j2 = j) →
      ∃ e1 e2, equationsOf t origin ((holdsAtBlocks t origin).1[j]?.getD {})
          (t.liveness.before[j]?.getD {}) "" = .ok e1 ∧
        equationsOf t origin ((holdsAtBlocks t origin).2[j]?.getD {})
          (t.liveness.after[j]?.getD {}) "" = .ok e2 ∧
        PTree.get bj.source s.1 = some e1 ∧ PTree.get bj.source s.2 = some e2
  have hP := forIn_inv P _ _ [] _ _ (by simp [P]) ?_ hr
  · have hlt : k < t.function.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    refine hP k (by simp [Std.Legacy.Range.size, List.mem_range']; omega) b hb hk
      (fun j2 _ b2 hb2 hj2 hs => huniq j2 b2 hb2 hj2 hs)
  · intro x _ s pre r hp hbody
    by_cases hx : x = t.function.entry
    · simp only [hx, BEq.rfl, ite_true, pure, Except.pure, Except.ok.injEq] at hbody
      subst hbody
      refine ⟨_, rfl, fun j hj bj hbj hjne hu => ?_⟩
      rcases List.mem_append.mp hj with hj | hj
      · exact hp j hj bj hbj hjne (fun j2 h2 => hu j2 (List.mem_append_left _ h2))
      · simp at hj; exact absurd (hj ▸ hx) hjne
    · simp only [beq_iff_eq, hx, ite_false] at hbody
      cases hbx : t.function.blocks[x]? with
      | none => simp [hbx, throw, throwThe, MonadExceptOf.throw] at hbody
      | some bx =>
        simp only [hbx] at hbody
        rw [hw] at hbody
        split at hbody
        · cases hbody
        rename_i e1 he1
        rw [hw] at hbody
        split at hbody
        · cases hbody
        rename_i e2 he2
        simp only [pure, Except.pure, Except.ok.injEq] at hbody
        subst hbody
        refine ⟨_, rfl, fun j hj bj hbj hjne hu => ?_⟩
        by_cases hjx : j = x
        · subst hjx
          rw [hbx] at hbj; cases hbj
          exact ⟨e1, e2, he1, he2, by erw [PTree.gss], by erw [PTree.gss]⟩
        · have hj' : j ∈ pre := by
            rcases List.mem_append.mp hj with hj | hj
            · exact hj
            · simp at hj; exact absurd hj hjx
          have hsrc : bx.source ≠ bj.source := fun hs =>
            hjx (hu x (by simp) bx hbx hx hs).symm
          obtain ⟨f1, f2, hf1, hf2, hg1, hg2⟩ :=
            hp j hj' bj hbj hjne (fun j2 h2 => hu j2 (List.mem_append_left _ h2))
          refine ⟨f1, f2, hf1, hf2, ?_, ?_⟩
          · erw [PTree.gso _ _ (Ne.symm hsrc)]; exact hg1
          · erw [PTree.gso _ _ (Ne.symm hsrc)]; exact hg2

/-- The pieces of a successful allocation trace: the inferred types, the split live ranges and
the built XTL function; the final round keeps the entry block. -/
theorem trace_build {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    ∃ types, RTLtyping.type_function cfg source = .OK types ∧
      splitLiveRanges source types = .ok (t.ranges, t.parameters, (PTree.elements source.fn_code).toArray) ∧
      buildXTL cfg source types = .ok t.initial ∧ t.function.entry = t.initial.entry := by
  have hfin := (trace_final h).1
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · rename_i types htypes
    obtain ⟨_, hty, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at hty
    subst hty
    obtain ⟨⟨ranges, parameters, instrs⟩, hsplit, h⟩ := ex_bind_eq_ok h
    obtain ⟨initial, hinit, h⟩ := ex_bind_eq_ok h
    obtain ⟨L0, hL0, h⟩ := ex_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hins := CompCert4Lean.Allocator.Complete.ShapeMatching.splitLiveRanges_instructions hsplit
    simp only at hins
    subst hins
    have hwt := Backend.RTLtyping.type_function_correct cfg source _ htypes
    obtain ⟨hwf0, hno0, _⟩ := Outcome.of_ok (buildXTL_spec cfg source _ hwt) hinit
    obtain ⟨hwf1, hno1, _, hent1, _⟩ := eliminateDeadCode_wf initial L0 hwf0 hno0
    refine ⟨_, htypes, hsplit, hinit, ?_⟩
    simp only at hfin ⊢
    rcases hfin with e | ⟨sp, rd, n, hs⟩
    · rw [e]; exact hent1
    · rw [(Outcome.of_ok (insertSpills_spec _ sp rd hwf1 hno1) hs).2.1]; exact hent1
  · obtain ⟨_, h, _⟩ := ex_bind_eq_ok h; cases h

/-- The block array of `buildXTL`, index by index: block `k` of the first `ins.size` is built
from instruction `k` with its range entry's successors, and the last block is the entry. -/
def BuildCFG (ranges : RangeState) (ins : Array (RTL.node × RTL.instruction))
    (arr : Array XBlock) : Prop :=
  arr.size = ins.size + 1 ∧ ∀ k (hk : k < ins.size), ∃ b, arr[k]? = some b ∧
    b.source = ins[k].1 ∧ b.successors = (ranges.entries[k]?.getD {}).successors

theorem buildXTL_cfg (cfg : Config.CompilerConfig) (f : RTL.function) (types : RTLtyping.regenv)
    {X : XFunction} {ranges params ins} (hv : splitLiveRanges f types = .ok (ranges, params, ins))
    (h : buildXTL cfg f types = .ok X) :
    BuildCFG ranges ins X.blocks ∧ X.entry = ins.size := by
  unfold buildXTL at h
  simp only [bind, Except.bind, hv] at h
  split at h
  · cases h
  rename_i w hw
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  let Loop (pre : List Nat) (arr : Array XBlock) : Prop :=
    arr.size = pre.length ∧ ∀ (k : Nat) (b : XBlock), arr[k]? = some b → ∃ i, pre[k]? = some i ∧
      ∃ p : RTL.node × RTL.instruction, ins[i]? = some p ∧
      b.source = p.1 ∧ b.successors = (ranges.entries[i]?.getD ({} : RangeInfo)).successors
  refine (fun hq : BuildCFG ranges ins w.1 => ⟨hq, by simp [hq.1]⟩)
    (Ret.bind (P := Loop (List.range' 0 ins.size)) ?_ ?_ _ _ _ hw)
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    refine (forIn'_ret Loop _ [] _ _ ?_ (by simp [Loop])).mono (fun arr h => by simpa using h)
    intro x hx arr pre ⟨hsize, hblocks⟩
    refine Ret.bind (ret_any _) fun code _ => ret_pure ⟨_, rfl, ?_, ?_⟩
    · simp [hsize]
    · intro k b hb
      rw [Array.getElem?_push] at hb
      split at hb
      · rename_i hk; subst hk; cases hb
        refine ⟨x, by simp [hsize], _, ?_, rfl, rfl⟩
        exact Array.getElem?_eq_getElem _
      · obtain ⟨i, hi, hrest⟩ := hblocks k b hb
        exact ⟨i, by rw [List.getElem?_append_left (by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)]; exact hi, hrest⟩
  · intro arr ⟨hsize, hblocks⟩
    split
    · refine Ret.bind (ret_any _) fun _ _ => Ret.bind (ret_any _) fun code _ =>
        ret_pure ⟨by simp [hsize], fun k hk => ?_⟩
      have hk' : k < arr.size := by simp [hsize]; omega
      obtain ⟨i, hi, p, hp, hs, hsu⟩ := hblocks k arr[k] (Array.getElem?_eq_getElem hk')
      rw [List.getElem?_range'] at hi
      simp only [Nat.zero_add, Nat.one_mul, Option.some.injEq] at hi
      subst hi
      rw [Array.getElem?_eq_getElem hk] at hp
      cases hp
      refine ⟨_, Array.getElem?_push_lt (by simpa using hk'), ?_⟩
      rw [Array.getElem_modify]
      split <;> exact ⟨hs, hsu⟩
      exact hk
    · exact ret_throw _ _

/-- With distinct keys, `compactIndices` maps each key to its position. -/
theorem compactIndices_get (ins : List (RTL.node × RTL.instruction))
    (hnd : (ins.map fun p => regKey p.1).Nodup) (key j : Nat)
    (h : (compactIndices ins.toArray)[key]? = some j) :
    ∃ hj : j < ins.length, regKey ins[j].1 = key := by
  unfold compactIndices at h
  rw [← Array.foldl_toList, List.toList_toArray] at h
  suffices ∀ (pre l : List (RTL.node × RTL.instruction)) (m : Std.HashMap Nat Nat),
      ((pre ++ l).map fun p => regKey p.1).Nodup → m.size = pre.length →
      (∀ k j, m[k]? = some j → ∃ hj : j < pre.length, regKey pre[j].1 = k) →
      (∀ k, m.contains k = true → ∃ p ∈ pre, regKey p.1 = k) →
      ∀ k j, (l.foldl (fun result pair => result.insert (regKey pair.1) result.size) m)[k]? = some j →
        ∃ hj : j < (pre ++ l).length, regKey (pre ++ l)[j].1 = k by
    simpa using this [] ins {} (by simpa using hnd) (by simp) (by simp) (by simp) key j h
  intro pre l
  induction l generalizing pre with
  | nil => intro m _ _ hm _ k j h; simpa using hm k j h
  | cons x l ih =>
      intro m hnd hsz hm hc k j h
      have hfresh : m.contains (regKey x.1) = false := by
        cases hcx : m.contains (regKey x.1)
        · rfl
        · obtain ⟨p, hp, hpk⟩ := hc _ hcx
          have := List.nodup_append.mp (by simpa only [List.map_append] using hnd)
          exact absurd hpk (this.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem (List.mem_cons_self ..)))
      have := ih (pre ++ [x]) (m.insert (regKey x.1) m.size) (by simpa using hnd)
        (by simp [Std.HashMap.size_insert, Std.HashMap.mem_iff_contains, hfresh, hsz])
        (fun k j hk => by
          rw [Std.HashMap.getElem?_insert] at hk
          split at hk
          · rename_i he; cases hk
            refine ⟨by simp [hsz], ?_⟩
            rw [List.getElem_append_right (by simp [hsz])]; simpa [hsz] using he
          · obtain ⟨hj, hk'⟩ := hm k j hk
            exact ⟨by simp; omega, by rw [List.getElem_append_left hj]; exact hk'⟩)
        (fun k hk => by
          rw [Std.HashMap.contains_insert] at hk
          rcases Bool.or_eq_true_iff.mp hk with hk | hk
          · exact ⟨x, by simp, by simpa using hk⟩
          · obtain ⟨p, hp, e⟩ := hc k hk; exact ⟨p, by simp [hp], e⟩)
        k j h
      simpa using this

/-- What `buildXTL` needs of splitting for the CFG: every successor has a compact index, and
the entry of instruction `k` lists the compact indices of its successors. -/
theorem splitLiveRanges_succ {src : RTL.function} {types : RTLtyping.regenv}
    {ranges : RangeState} {params : IndexMap} {ins : Array (RTL.node × RTL.instruction)}
    (h : splitLiveRanges src types = .ok (ranges, params, ins)) :
    successorsResolved (compactIndices ins) ins = true ∧
    ∀ k (hk : k < ins.size), (ranges.entries[k]?.getD {}).successors =
      (RTL.successors_instr ins[k].2).map fun s => (compactIndices ins)[regKey s]?.getD 0 := by
  have hins := splitLiveRanges_instructions h
  simp only at hins
  subst hins
  unfold splitLiveRanges at h
  by_cases hres : successorsResolved (compactIndices (PTree.elements src.fn_code).toArray)
      (PTree.elements src.fn_code).toArray = true
  · refine ⟨hres, ?_⟩
    simp only [hres, bind, Except.bind] at h
    cases he : (compactIndices (PTree.elements src.fn_code).toArray)[regKey src.fn_entrypoint]? with
    | none => simp [he, throw, throwThe, MonadExceptOf.throw] at h
    | some e =>
      simp only [he, pure, Except.pure, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      subst h1
      exact fun k hk => (splitRanges_spec src types _ _ _).facts k hk |>.2.2
  · simp [hres, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- The CFG of an XTL function built from `ins`: block `k < ins.size` is at node `ins[k].1`
with the compact indices of its RTL successors, and the last block is the entry. -/
def FinalCFG (ins : Array (RTL.node × RTL.instruction)) (X : XFunction) : Prop :=
  X.blocks.size = ins.size + 1 ∧ X.entry = ins.size ∧ ∀ k (hk : k < ins.size), ∃ b,
    X.blocks[k]? = some b ∧ b.source = ins[k].1 ∧
    b.successors = (RTL.successors_instr ins[k].2).map fun s => (compactIndices ins)[regKey s]?.getD 0

theorem FinalCFG.transfer {ins : Array (RTL.node × RTL.instruction)} {X Y : XFunction}
    (h : FinalCFG ins X) (hr : BlockRel X Y) (hs : LivenessSound.SameCFG Y.blocks X.blocks) :
    FinalCFG ins Y := by
  obtain ⟨hsz, hent, hb⟩ := h
  refine ⟨hr.size.trans hsz, hr.entry.trans hent, fun k hk => ?_⟩
  obtain ⟨b, hbk, hsrc, hsuc⟩ := hb k hk
  have := hs k
  rw [hbk] at this
  cases hy : Y.blocks[k]? with
  | none => rw [hy] at this; cases this
  | some b' =>
    rw [hy] at this
    simp only [Option.map_some, Option.some.injEq, LivenessSound.blockShape, Prod.mk.injEq] at this
    exact ⟨b', rfl, this.1.trans hsrc, this.2.1.trans hsuc⟩

theorem buildXTL_final {cfg : Config.CompilerConfig} {f : RTL.function} {types : RTLtyping.regenv}
    {X : XFunction} {ranges : RangeState} {params : IndexMap}
    {ins : Array (RTL.node × RTL.instruction)}
    (hv : splitLiveRanges f types = .ok (ranges, params, ins)) (h : buildXTL cfg f types = .ok X) :
    FinalCFG ins X := by
  obtain ⟨⟨hsz, hb⟩, hent⟩ := buildXTL_cfg cfg f types hv h
  have hs := (splitLiveRanges_succ hv).2
  refine ⟨hsz, hent, fun k hk => ?_⟩
  obtain ⟨b, h1, h2, h3⟩ := hb k hk
  exact ⟨b, h1, h2, h3.trans (hs k hk)⟩

/-- The final XTL function of a trace is the built one, rewritten block-wise with the same CFG. -/
theorem trace_rel {cfg : Config.CompilerConfig} {context : AllocationContext}
    {source : RTL.function} {t : Trace} (h : allocateTrace cfg context source = .ok t) :
    BlockRel t.initial t.function ∧ LivenessSound.SameCFG t.function.blocks t.initial.blocks := by
  obtain ⟨hf, -, -, -⟩ := trace_final h
  have h1 := eliminateDeadCode_rel t.initial t.initialLiveness
  have h2 := LivenessSound.sameCFG_eliminateDeadCode t.initial t.initialLiveness
  rcases hf with e | ⟨sp, rd, n, hs⟩
  · rw [e]; exact ⟨h1, h2⟩
  · exact ⟨h1.trans (insertSpills_rel _ sp rd hs),
      (LivenessSound.sameCFG_insertSpills _ sp rd _ n hs).trans h2⟩

theorem norepet_nodup {α : Type} : ∀ {l : List α}, Lib.Coqlib.list_norepet l → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, .cons _ h1 h2 => List.nodup_cons.2 ⟨h1, norepet_nodup h2⟩

theorem elements_keys_nodup {A : Type} (m : PTree.t A) :
    ((PTree.elements m).map fun p => regKey p.1).Nodup := by
  have h := norepet_nodup (PTree.elements_keys_norepet m)
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact h.imp fun hne e => hne (Foundation.Numbers.Rocq.Coq.posToNat_injective e)

/-- The non-entry blocks of a `FinalCFG` function have distinct sources. -/
theorem FinalCFG.unique {ins : List (RTL.node × RTL.instruction)} {X : XFunction}
    (hF : FinalCFG ins.toArray X) (hnd : (ins.map fun p => regKey p.1).Nodup) {k : Nat} {b : XBlock}
    (hk : k < ins.length) (hb : X.blocks[k]? = some b) :
    ∀ k2 b2, X.blocks[k2]? = some b2 → k2 ≠ X.entry → b2.source = b.source → k2 = k := by
  intro k2 b2 hb2 hne hsrc
  obtain ⟨hsz, hent, hall⟩ := hF
  have hk2 : k2 < ins.length := by
    have := (Array.getElem?_eq_some_iff.mp hb2).1
    simp only [List.size_toArray] at hsz hent
    omega
  obtain ⟨c, hc, hcs, -⟩ := hall k hk
  obtain ⟨c2, hc2, hc2s, -⟩ := hall k2 hk2
  rw [hb] at hc; cases hc
  rw [hb2] at hc2; cases hc2
  have e : (ins.map fun p => regKey p.1)[k2]'(by simpa using hk2) =
      (ins.map fun p => regKey p.1)[k]'(by simpa using hk) := by
    simp only [List.getElem_map]
    simp only [List.getElem_toArray] at hcs hc2s
    rw [← hc2s, ← hcs, hsrc]
  exact hnd.getElem_inj.mp e

open BudgetObligations in
/-- **The XTL edge correspondence** (`BudgetObligation.xtl_edge`). -/
theorem xtl_edge {cfg : Config.CompilerConfig} {context : AllocationContext} {f : RTL.function}
    (A : Annotated cfg context f) (n : RTL.node) (sh : block_shape) (s : RTL.node)
    (hsh : A.code n = some sh) (hs : s ∈ successors_block_shape sh) :
    ∃ i j bi wi wj, A.trace.function.blocks[i]? = some bi ∧
      j ∈ bi.successors ∧ A.startEqs j wj = .ok (A.before s) ∧ A.endEqs i wi = .ok (A.after n) := by
  obtain ⟨types, -, hsplit, hbuild, -⟩ := trace_build A.trace_ok
  obtain ⟨-, -, -, a, b, hem⟩ := trace_final A.trace_ok
  obtain ⟨hrel, hsame⟩ := trace_rel A.trace_ok
  have hF := (buildXTL_final hsplit hbuild).transfer hrel hsame
  have hnd := elements_keys_nodup f.fn_code
  -- The RTL instruction at `n` and the successor `s`.
  have hsh0 := hsh
  unfold Annotated.code pair_codes at hsh
  erw [PTree.gcombine_proof _ rfl] at hsh
  cases hi : PTree.get n f.fn_code with
  | none => rw [hi] at hsh; cases hsh
  | some instr =>
  obtain ⟨sh', hsh', hsucc⟩ := pair_codes_total ((buildXTL_shaped cfg f types hbuild).of_rel hrel)
    (emitLTL_spec _ _ hem) n instr hi
  have : sh' = sh := by
    have := hsh0; unfold Annotated.code at this; rw [this] at hsh'; cases hsh'; rfl
  subst this
  rw [hsucc] at hs
  obtain ⟨k, hk, hkn⟩ := List.getElem_of_mem (PTree.elements_correct_proof _ _ hi)
  have hres := (splitLiveRanges_succ hsplit).1
  unfold successorsResolved at hres
  rw [List.toList_toArray] at hres
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hres _ (List.getElem_mem hk)) s
    (by rw [hkn]; exact hs)
  have hsome : ((compactIndices (PTree.elements f.fn_code).toArray)[regKey s]?).isSome := by
    rw [Std.HashMap.isSome_getElem?_eq_contains]; exact hc
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hjl, hjs⟩ := compactIndices_get _ hnd _ _ hj
  have hjs' : (PTree.elements f.fn_code)[j].1 = s := Foundation.Numbers.Rocq.Coq.posToNat_injective hjs
  -- The blocks at `n` and `s`.
  have hF' := hF
  obtain ⟨hsz, hent, hall⟩ := hF'
  obtain ⟨bi, hbi, hbis, hbisucc⟩ := hall k hk
  obtain ⟨bj, hbj, hbjs, -⟩ := hall j hjl
  change bi.source = (PTree.elements f.fn_code)[k].1 at hbis
  change bi.successors = (RTL.successors_instr (PTree.elements f.fn_code)[k].2).map _ at hbisucc
  change bj.source = (PTree.elements f.fn_code)[j].1 at hbjs
  rw [hkn] at hbis hbisucc
  dsimp only at hbis hbisucc
  rw [hjs'] at hbjs
  have hne : ∀ m, m < (PTree.elements f.fn_code).length → m ≠ A.trace.function.entry := by
    intro m hm; rw [hent]; exact Nat.ne_of_lt hm
  obtain ⟨e1, -, he1, -, hg1, -⟩ := annotation_get A.trace A.origin A.origin_ok A.ann_ok j bj hbj
    (hne j hjl) (hF.unique hnd hjl hbj)
  obtain ⟨-, e2, -, he2, -, hg2⟩ := annotation_get A.trace A.origin A.origin_ok A.ann_ok k bi hbi
    (hne k hk) (hF.unique hnd hk hbi)
  refine ⟨k, j, bi, "", "", hbi, ?_, ?_, ?_⟩
  · rw [hbisucc]
    exact List.mem_map.mpr ⟨s, hs, by rw [hj]; rfl⟩
  · unfold Annotated.startEqs Annotated.before
    rw [he1, ← hbjs, hg1]; rfl
  · unfold Annotated.endEqs Annotated.after
    rw [he2, ← hbis, hg2]; rfl

end CompCert4Lean.Allocator.Complete.XTLEdge
