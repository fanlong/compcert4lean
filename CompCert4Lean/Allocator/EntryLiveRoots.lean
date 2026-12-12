import CompCert4Lean.Allocator.EntryBlockProof
import CompCert4Lean.Allocator.SplitStable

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

end CompCert4Lean.Allocator.EntryLiveRoots
