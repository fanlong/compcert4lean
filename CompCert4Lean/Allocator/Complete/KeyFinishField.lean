import CompCert4Lean.Allocator.Complete.KeyFinish
import CompCert4Lean.Allocator.Complete.EntryLayoutProof
import CompCert4Lean.Allocator.Complete.DstsNodupProof
import CompCert4Lean.Allocator.Complete.SpillLiveness
import CompCert4Lean.Allocator.Complete.EntryObligation

set_option autoImplicit false

/-!
# The `finish` field of the key trace

`KeyFinish.finish_block` for every covered or call-like non-entry block of the final round,
from the four allocator statements of `KeyFinishPremises` and facts already proved about the
trace (well-formedness, parallel-move destinations, positive RTL keys).
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof
open CompCert4Lean.Allocator.Complete.XTLFixed (ex_bind_eq_ok)
open CompCert4Lean.Config (CompilerConfig)

theorem trace_source {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) : t.source = f := by
  unfold allocateTrace at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨_, _, h⟩ := ex_bind_eq_ok h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := ex_bind_eq_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  · obtain ⟨_, h1, _⟩ := ex_bind_eq_ok h
    cases h1

theorem trace_predWF' {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {t : Trace} (h : allocateTrace cfg context f = .ok t) : LivenessSound.PredWF t.function :=
  LivenessSound.predWF_of_sameCFG
    (LivenessSound.trace_liveness cfg context f t h (SlotSeparation.trace_predWF h)).2.2
    (SlotSeparation.trace_predWF h)

/-- Keys the annotation reports along a block are positive. -/
theorem holdsAt_pos {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env) {t : Trace}
    {origin : Array (List Nat)} (ht : allocateTrace cfg context f = .ok t)
    (ho : rangeOrigins t = .ok origin) (i : Nat) (xs : List XInstruction) :
    ∀ p z k, k ∈ holdsOf origin (holdsAt origin ((holdsAtBlocks t origin).1[i]?.getD {}) xs p) z →
      0 < k := by
  have hlay := EntryLayoutProof.entryLayoutFacts cfg context f env htype t ht
  have hlab : ∀ k, EntryObligation.Label origin k → 0 < k := by
    rintro k ⟨w, hw⟩
    cases hw' : origin[w]? with
    | none => simp [hw'] at hw
    | some l =>
        rw [hw'] at hw
        rcases EntryObligation.origin_sound ho w l hw' with rfl | ⟨k', rfl, hR⟩
        · simp at hw
        · have hk : k = k' := by simpa using hw
          subst hk; exact hlay.range_key w k hR
  have h0 : EntryObligation.HoldsIn ((holdsAtBlocks t origin).1[i]?.getD {})
      fun _ k => EntryObligation.Label origin k :=
    fun z k hk => EntryObligation.holdsAtBlocks_keys t origin i z k (.inl hk)
  have hfold : ∀ (ys : List XInstruction) (H : Holds),
      EntryObligation.HoldsIn H (fun _ k => EntryObligation.Label origin k) →
      EntryObligation.HoldsIn (ys.foldl (holdsStep origin) H)
        (fun _ k => EntryObligation.Label origin k) := by
    intro ys
    induction ys with
    | nil => exact fun _ h => h
    | cons y ys ih => exact fun H h => ih _ (EntryObligation.holdsStep_label y h)
  intro p z k hk
  exact hlab k (EntryObligation.holdsOf_label (hfold _ _ h0) hk)

theorem deadKey_facts {ins : RTL.instruction} {xs : List XInstruction} {r : reg}
    (h : deadKey ins xs = some r) :
    Covered ins ∧ ShapeWebs.defResult ins = some r ∧ ∀ x ∈ xs, isDefInstr x = false := by
  have hany : ∀ res, (if xs.any isDefInstr = true then none else some res) = some r →
      res = r ∧ ∀ x ∈ xs, isDefInstr x = false := by
    intro res h
    by_cases ha : xs.any isDefInstr = true
    · rw [if_pos ha] at h; cases h
    · rw [if_neg ha] at h; cases h
      exact ⟨rfl, fun x hx => by simpa using (List.any_eq_false.1 (by simpa using ha)) x hx⟩
  cases ins with
  | Iop op args res s =>
      simp only [deadKey, deadResult] at h
      by_cases hm : (X86.Op.is_move_operation op args).isNone = true
      · rw [if_pos hm] at h
        obtain ⟨rfl, hx⟩ := hany res h
        exact ⟨by simpa [Covered] using hm, rfl, hx⟩
      · rw [if_neg hm] at h; cases h
  | Iload chunk addr args res s =>
      simp only [deadKey, deadResult] at h
      obtain ⟨rfl, hx⟩ := hany res h
      exact ⟨trivial, rfl, hx⟩
  | _ => simp [deadKey, deadResult] at h

/-- **The `finish` field**, for every covered or call-like non-entry block. -/
theorem finish_field {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hR : RootDefs cfg context f) (hD : DefChains cfg context f) (hC : ClobberDead cfg context f)
    (hT : Terminal cfg context f) (hW : ShapeWebs.DefWebs cfg context f) :
    AtBlock cfg context f fun t origin i b ins =>
      ∀ z ∈ t.liveness.after[i]?.getD {},
        ∀ k ∈ holdsOf origin ((holdsAtBlocks t origin).2[i]?.getD {}) z,
          k ∈ keys cfg t origin ins i b.instructions b.instructions.length z := by
  intro t origin ht ho i b hb hi ins hget hcl hsr
  have hwf := TraceConflicts.trace_wf ht
  have hbm : b ∈ t.function.blocks.toList := by
    obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.1 hb
    rw [Array.mem_toList_iff, ← he]; exact Array.getElem_mem hlt
  refine finish_block hb (trace_predWF' ht) (by rw [trace_source ht]; exact hget) ?_
    (hD t origin ht ho i b hb hi ins hget hcl hsr) ?_
  rotate_left
  · intro r hr z hz k hk hkr
    obtain ⟨hcov, hdef, hnone⟩ := deadKey_facts hr
    obtain ⟨pre, x, post, hxs, hx, -⟩ := hW t origin ht ho i b hb hi ins r hget hcov hdef z hz k hk hkr
    have : x ∈ b.instructions := by rw [hxs]; simp
    have hf := hnone x this
    cases x <;> simp_all [ShapeWebs.defVar, isDefInstr]
  refine {
    root := hR t origin ht ho i b hb hi ins hget hcl hsr
    parmove := ?_
    clob := hC t origin ht ho i b hb hi ins hget hcl hsr
    term := hT t origin ht ho i b hb hi ins hget hcl hsr
    pos := holdsAt_pos htype ht ho i b.instructions }
  intro x hx ss ds a c hxe
  subst hxe
  refine ⟨?_, SpillLiveness.parmoveWF_of_wf ((hwf.2 b hbm).2 _ hx)⟩
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx
  exact DstsNodup.dstsNodupFacts t ht i pre ss ds a c post ⟨b, hb, hi, hsplit, rfl⟩

/-- **The `dead` field**: the key trace drops a dead result's key at the end of its block. -/
theorem dead_field (cfg : CompilerConfig) (t : Trace) (origin : Array (List Nat))
    {ins : RTL.instruction} (hcov : Covered ins) (i : Nat) (xs : List XInstruction) :
    ∀ res, deadResult ins xs = some res → ∀ z,
      ∀ k ∈ keys cfg t origin ins i xs xs.length z, Foundation.Numbers.Rocq.Coq.PArith.BinPos.Pos.of_nat k ≠ res := by
  intro res hres z k hk e
  have hd : deadKey ins xs = some res := by
    cases ins with
    | Iop op args r s =>
        have hm : (X86.Op.is_move_operation op args).isNone = true := by simpa [Covered] using hcov
        simp only [deadKey, hm, ite_true]; exact hres
    | _ => simpa [deadKey] using hres
  unfold keys at hk
  rw [if_pos rfl] at hk
  simp only [dropKey, hd, List.mem_filter, bne_iff_ne, ne_eq] at hk
  exact hk.2 (by rw [e])

end CompCert4Lean.Allocator.Complete.KeyFinish
