import CompCert4Lean.Allocator.AsmgenVarTypes

/-!
# The emitting round: colourable instructions and a good colouring

`allocate_final`: for a successful `allocate` on an input meeting `NoAny32`, the round that emits
LTL works on an XTL function whose instructions are all `CX` and whose colouring satisfies `CF`.
-/

namespace CompCert4Lean.Allocator.AsmgenFinal

open CompCert4Lean.Allocator AsmgenSpill AsmgenXC AsmgenBuildXTL AsmgenReady AsmgenColours
open AsmgenVarTypes AsmgenNoAny32
open CompCert4Lean.Backend CompCert4Lean.Backend.Locations CompCert4Lean.Common.AST

theorem insertSpills_sig {original g : XFunction} {spilled : IndexSet} {round n : Nat}
    (h : insertSpills original spilled round = .ok (g, n)) : g.signature = original.signature := by
  unfold insertSpills at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨blocks, state, _⟩ := r
    cases h
    rfl

theorem cf_of_vt {cfg : Config.CompilerConfig} {ctx : AllocationContext} {X : XFunction} {L : Liveness}
    {col : Coloring} (h : findColoring cfg ctx X L = .ok col) (hvt : VT cfg X.signature X.variables)
    (hnl : FixedKinds.NL X.variables) : CF cfg X.signature X col := by
  refine AsmgenFinalCF.findColoring_cf X.signature h (fun i o ty e => ?_) (fun x hf => ?_)
    (fun x sl o ty hf => ?_)
  · exact hnl i _ (XTLFixed.fixedAt_of_variableInfo e) o ty rfl
  · unfold variableInfo at hf ⊢
    cases hx : X.variables[x]? with
    | none => simp
    | some y => rw [hx] at hf; exact (hvt x y hx).1 hf
  · unfold variableInfo at hf
    cases hx : X.variables[x]? with
    | none => rw [hx] at hf; cases hf
    | some y =>
        rw [hx] at hf
        obtain ⟨-, ht, hv⟩ := (hvt x y hx).2 _ hf
        exact ⟨ht, hv⟩

theorem allocate_final {cfg : Config.CompilerConfig} {ctx : AllocationContext} {f : RTL.function}
    {tf : LTL.function} {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats))
    (hsup : RTLSupported f = true)
    (hbr : ∀ env, RTLtyping.type_function cfg f = .OK env → BridgeAllocation.RTLBuiltinsReady f env)
    (hna : NoAny32 cfg f) :
    ∃ X L col needed r, findColoring cfg ctx X L = .ok col ∧ neededSpills X col = .ok needed ∧
      needed.isEmpty = true ∧ emitLTL X col = .ok (tf, r) ∧
      (∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, CX cfg X.variables x) ∧
      MachV X.variables ∧ CF cfg X.signature X col := by
  have key : ∀ X0 types lv, X86_64.Archi.win64 cfg = false →
      RTLtyping.type_function cfg f = .OK types → buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 lv).1 (eliminateDeadCode X0 lv).2 0 ∅ =
        .ok (tf, stats) →
      ∃ X L col needed r, findColoring cfg ctx X L = .ok col ∧ neededSpills X col = .ok needed ∧
        needed.isEmpty = true ∧ emitLTL X col = .ok (tf, r) ∧
        (∀ blk ∈ X.blocks.toList, ∀ x ∈ blk.instructions, CX cfg X.variables x) ∧
        MachV X.variables ∧ CF cfg X.signature X col := by
    intro X0 types lv hw henv hb hr
    have hwt := RTLtyping.type_function_correct cfg f _ henv
    generalize ho : (eliminateDeadCode X0 lv).1 = original at hr
    have hvars : original.variables = X0.variables := by rw [← ho]; rfl
    have hsig : original.signature = f.fn_sig := by
      rw [← ho]
      unfold buildXTL at hb
      simp only [bind, Except.bind] at hb
      repeat' (split at hb)
      all_goals first
        | (cases hb; done)
        | (simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; rfl)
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
    have hvt : VT cfg f.fn_sig original.variables := by
      rw [hvars]; exact buildXTL_vt hw hb (hna.1 _ henv) hna.2.1 hna.2.2
    have hnl : FixedKinds.NL original.variables := by rw [hvars]; exact FixedKinds.buildXTL_nl hb
    have hcx : ∀ blk ∈ original.blocks.toList, ∀ x ∈ blk.instructions, CX cfg original.variables x := by
      rw [← ho]
      exact eliminateDeadCode_cx X0 lv (buildXTL_cx hw hwt hsup (hbr _ henv) hb)
    have hpred : LivenessSound.PredWF original := by
      rw [← ho]
      exact LivenessSound.predWF_of_sameCFG (LivenessSound.sameCFG_eliminateDeadCode _ _)
        (Outcome.of_ok (buildXTL_spec cfg f _ hwt) hb).2.2.1
    obtain ⟨X, Lv, col, needed, rr, hX, hcol, hneed, hempty, hem⟩ :=
      BuiltinFacts.allocationRounds_final cfg ctx original _ hfix 0 ∅ (fun _ _ _ h => by cases h) hr
    refine ⟨X, Lv, col, needed, rr, hcol, hneed, hempty, hem, ?_⟩
    rcases hX with rfl | ⟨sp, rd, n, hs, hspR⟩
    · exact ⟨hcx, hfix X (.inl rfl), cf_of_vt hcol (hsig ▸ hvt) hnl⟩
    · have hnr : ∀ v, sp.contains v = true → NotR original.variables v := by
        intro v hv m e
        have hv' : v < original.variables.size := by
          rcases Nat.lt_or_ge v original.variables.size with h' | h'
          · exact h'
          · exfalso
            rw [info_xv, Array.getElem?_eq_none h'] at e; cases e
        rw [info_xv, Array.getElem?_eq_getElem hv'] at e
        exact hspR v _ m hv (Array.getElem?_eq_getElem hv') e
      obtain ⟨hcx', hty⟩ := insertSpills_cx hft hnr (hfix original (.inl rfl)) hpred hcx hs
      have hE := XTLFixed.insertSpills_ext hs
      refine ⟨hcx', hfix X (.inr ⟨sp, rd, n, hs⟩), cf_of_vt hcol ?_ ?_⟩
      · rw [insertSpills_sig hs, hsig]
        exact vt_of_tyOK hvt hft hE hty
      · intro i l hi
        exact hnl i l (XTLFixed.fixedAt_ext_back hE hi)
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

/-- The resolver premise on the emitting round's parallel moves (see `AsmgenEmission.Shared`). -/
def ParmovesShared (X : XFunction) (col : Coloring) : Prop :=
  ∀ blk ∈ X.blocks.toList, ∀ ss ds t1 t2, XInstruction.parmove ss ds t1 t2 ∈ blk.instructions →
    ∀ ls ld, ss.mapM (allocatedLocation col) = .ok ls → ds.mapM (allocatedLocation col) = .ok ld →
      AsmgenEmission.Shared (ls.zip ld)

/-- **`allocate`'s output is ready for Asmgen**, given the resolver premise on the emitting round. -/
theorem allocate_asmgenReady {cfg : Config.CompilerConfig} {ctx : AllocationContext} {f : RTL.function}
    {tf : LTL.function} {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats))
    (hsup : RTLSupported f = true)
    (hbr : ∀ env, RTLtyping.type_function cfg f = .OK env → BridgeAllocation.RTLBuiltinsReady f env)
    (hna : NoAny32 cfg f)
    (hsh : ∀ X L col, findColoring cfg ctx X L = .ok col → ParmovesShared X col) :
    AsmgenReady cfg tf = true := by
  obtain ⟨X, L, col, -, r, hcol, -, -, hem, hcx, hm, hcf⟩ := allocate_final h hsup hbr hna
  refine AsmgenEmission.emitLTL_asmgenReady cfg X col (fun blk hb x hx => ?_) hem
  exact xl_of_xc (X := X) hcf hm x (hcx blk hb x hx).2 fun ss ds t1 t2 ls ld he hls hld =>
    hsh X L col hcol blk hb ss ds t1 t2 (he ▸ hx) ls ld hls hld

/-- `allocate_asmgenReady` for `regalloc`, the form `AsmgenComplete.FunctionPremises.ready` takes. -/
theorem regalloc_asmgenReady {cfg : Config.CompilerConfig} {ctx : AllocationContext} {f : RTL.function}
    {tf : LTL.function} (h : regalloc cfg ctx f = .OK tf) (hsup : RTLSupported f = true)
    (hbr : ∀ env, RTLtyping.type_function cfg f = .OK env → BridgeAllocation.RTLBuiltinsReady f env)
    (hna : NoAny32 cfg f)
    (hsh : ∀ X L col, findColoring cfg ctx X L = .ok col → ParmovesShared X col) :
    AsmgenReady cfg tf = true := by
  unfold regalloc at h
  cases ha : allocate cfg ctx f with
  | error m => rw [ha] at h; cases h
  | ok r =>
      rw [ha] at h; cases h
      exact allocate_asmgenReady ha hsup hbr hna hsh

end CompCert4Lean.Allocator.AsmgenFinal
