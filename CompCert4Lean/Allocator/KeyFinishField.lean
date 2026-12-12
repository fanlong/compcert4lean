import CompCert4Lean.Allocator.KeyFinish
import CompCert4Lean.Allocator.EntryLayoutProof
import CompCert4Lean.Allocator.DstsNodupProof
import CompCert4Lean.Allocator.SpillLiveness
import CompCert4Lean.Allocator.EntryObligation

set_option autoImplicit false

/-!
# The `finish` field of the key trace

`KeyFinish.finish_block` for every covered or call-like non-entry block of the final round,
from the four allocator statements of `KeyFinishPremises` and facts already proved about the
trace (well-formedness, parallel-move destinations, positive RTL keys).
-/

namespace CompCert4Lean.Allocator.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator BudgetAnnotation ShapeKeys KeyTraceProof
open CompCert4Lean.Allocator.XTLFixed (ex_bind_eq_ok)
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

/-- **The `finish` field**, for every covered or call-like non-entry block. -/
theorem finish_field {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hR : RootDefs cfg context f) (hD : DefChains cfg context f) (hC : ClobberDead cfg context f)
    (hT : Terminal cfg context f) :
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
    (hD t origin ht ho i b hb hi ins hget hcl hsr)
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

end CompCert4Lean.Allocator.KeyFinish
