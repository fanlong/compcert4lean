import CompCert4Lean.Allocator.Complete.FixedTypes
import CompCert4Lean.Allocator.Complete.BuiltinFacts

/-!
# The final round's XTL is colourable instruction by instruction

For a successful `allocate`, the round that emits LTL works on an XTL function whose every
instruction is `CX` (`allocate_final_cx`), whose slot-fixed variables have their slot's type and
whose machine variables are fixed to their registers.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenRounds

open CompCert4Lean.Allocator.Complete AsmgenSpill AsmgenXC AsmgenBuildXTL AsmgenReady
open CompCert4Lean.Backend

theorem allocate_final_cx {cfg : Config.CompilerConfig} {ctx : AllocationContext} {f : RTL.function}
    {tf : LTL.function} {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats))
    (hsup : RTLSupported f = true)
    (hbr : ∀ env, RTLtyping.type_function cfg f = .OK env → BridgeAllocation.RTLBuiltinsReady f env) :
    ∃ X L col needed r, findColoring cfg ctx X L = .ok col ∧ neededSpills X col = .ok needed ∧
      needed.isEmpty = true ∧ emitLTL X col = .ok (tf, r) ∧
      (∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, CX cfg X.variables x) ∧
      FixTy X.variables ∧ MachV X.variables := by
  have key : ∀ X0 types lv, X86_64.Archi.win64 cfg = false →
      RTLtyping.type_function cfg f = .OK types → buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 lv).1 (eliminateDeadCode X0 lv).2 0 ∅ =
        .ok (tf, stats) →
      ∃ X L col needed r, findColoring cfg ctx X L = .ok col ∧ neededSpills X col = .ok needed ∧
        needed.isEmpty = true ∧ emitLTL X col = .ok (tf, r) ∧
        (∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, CX cfg X.variables x) ∧
        FixTy X.variables ∧ MachV X.variables := by
    intro X0 types lv hw henv hb hr
    have hwt := RTLtyping.type_function_correct cfg f _ henv
    generalize ho : (eliminateDeadCode X0 lv).1 = original at hr
    have hvars : original.variables = X0.variables := by rw [← ho]; rfl
    have hfv : XTLFixed.FixedV original.variables := by
      rw [hvars]; exact XTLFixed.buildXTL_binv hb
    have hfix : ∀ X, (X = original ∨ ∃ sp rd n, insertSpills original sp rd = .ok (X, n)) →
        ∀ m, (variableInfo X (machineIndex m)).fixed = some (.R m) := by
      intro X hX m
      have hX' : XTLFixed.FixedV X.variables := by
        rcases hX with rfl | ⟨sp, rd, n, hs⟩
        · exact hfv
        · exact hfv.ext (XTLFixed.insertSpills_ext hs)
      exact XTLFixed.variableInfo_of_fixedAt (hX'.2 m).2
    have hft : FixTy original.variables := by rw [hvars]; exact FixedTypes.buildXTL_fixTy hb
    have hcx : ∀ blk ∈ original.blocks.toList, ∀ x ∈ blk.instructions, CX cfg original.variables x := by
      rw [← ho]
      exact eliminateDeadCode_cx X0 lv (buildXTL_cx hw hwt hsup (hbr _ henv) hb)
    have hpred : LivenessSound.PredWF original := by
      rw [← ho]
      exact LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _)
        (Outcome.of_ok (buildXTL_spec cfg f _ hwt) hb).2.2.1
    obtain ⟨X, Lv, col, needed, rr, hX, hcol, hneed, hempty, hem⟩ :=
      BuiltinFacts.allocationRounds_final cfg ctx original _ hfix 0 ∅ (fun _ _ _ h => by cases h) hr
    refine ⟨X, Lv, col, needed, rr, hcol, hneed, hempty, hem, ?_, ?_, ?_⟩
    · rcases hX with rfl | ⟨sp, rd, n, hs, hspR⟩
      · exact hcx
      · refine (insertSpills_cx hft (fun v hv m e => ?_) (hfix original (.inl rfl)) hpred hcx hs).1
        have hv' : v < original.variables.size := by
          rcases Nat.lt_or_ge v original.variables.size with h' | h'
          · exact h'
          · exfalso
            rw [info_xv, Array.getElem?_eq_none h'] at e; cases e
        rw [info_xv, Array.getElem?_eq_getElem hv'] at e
        exact hspR v _ m hv (Array.getElem?_eq_getElem hv') e
    · rcases hX with rfl | ⟨sp, rd, n, hs, -⟩
      · exact hft
      · exact hft.ext (XTLFixed.insertSpills_ext hs)
    · exact hfix X (by rcases hX with rfl | ⟨sp, rd, n, hs, -⟩; exact .inl rfl; exact .inr ⟨sp, rd, n, hs⟩)
  unfold allocate at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | contradiction
    | (rename_i hpe _ _ _ _ hb _ _ _
       simp only [pure, Except.pure, Except.ok.injEq] at hpe
       subst hpe
       exact key _ _ _ (by simpa using ‹¬X86_64.Archi.win64 cfg = true›)
         ‹RTLtyping.type_function cfg f = _› hb h)

end CompCert4Lean.Allocator.Complete.AsmgenRounds
