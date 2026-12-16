import CompCert4Lean.Allocator.Complete.AsmgenRounds
import CompCert4Lean.Allocator.Complete.AsmgenNoAny32
import CompCert4Lean.Allocator.Complete.ColourSlots
import CompCert4Lean.Allocator.Complete.ColourTypes
import CompCert4Lean.Allocator.Complete.ConventionsFacts

/-!
# The final colouring satisfies `CF`

`findColoring_cf`: the colouring `findColoring` returns satisfies the colouring facts `CF` that
`AsmgenColours.xl_of_xc` needs, given that no variable is fixed to a `Local` slot, slot-fixed
variables have their slot's type, no unfixed variable has type `Tany32`, and fixed slots are good.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenFinalCF

open CompCert4Lean.Allocator.Complete AsmgenReady AsmgenEmission AsmgenColours
open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- Unfold the private helpers of `slot_valid`. -/
local macro "unfold_private" : tactic => `(tactic| run_tac
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let target ← goal.getType
      let target' ← Lean.Meta.transform target (pre := fun e => do
        match e.getAppFn.constName? with
        | some name =>
            if Lean.Name.isPrefixOf `_private name then
              let e' ← Lean.Meta.withTransparency .all <| Lean.Meta.whnf e
              return Lean.TransformStep.done e'
            else
              return Lean.TransformStep.continue
        | none => return Lean.TransformStep.continue)
      let goal ← Lean.Meta.withTransparency .all <| goal.change target'
      return [goal])

theorem typealign_pos (ty : typ) : 0 < intOfZ (typealign ty) := by
  cases ty <;> decide

theorem modulo_aligned {o : Z} {ty : typ} (h : ColourSlots.Aligned o ty) :
    ZArith.BinInt.Z.modulo o (typealign ty) = ZArith.BinInt.Z.Z0 := by
  obtain ⟨n, rfl, k, hk⟩ := h
  have ha : (intOfZ (typealign ty)).toNat = slotAlignment ty := rfl
  have hpos := typealign_pos ty
  have e : ZArith.BinInt.Z.of_nat n = ZArith.BinInt.Z.add ZArith.BinInt.Z.Z0
      (ZArith.BinInt.Z.mul (ZArith.BinInt.Z.of_nat k) (typealign ty)) := by
    apply intOfZ_injective
    simp only [ZArith.BinInt.Z.add, ZArith.BinInt.Z.mul, intOfZ_zOfInt, ConventionsFacts.intOfZ_ofNat]
    have h0 : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
    rw [h0, hk, ← ha]
    push_cast
    rw [Int.toNat_of_nonneg (Int.le_of_lt hpos)]
    rw [Int.zero_add, Int.mul_comm]
  show ZArith.BinInt.Z.modulo (ZArith.BinInt.Z.of_nat n) _ = _
  rw [e, ZArith.BinInt.Z.modulo_add_mul]
  have h0 : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
  refine ZArith.BinInt.Z.mod_small _ _ ⟨?_, ?_⟩
  · change intOfZ ZArith.BinInt.Z.Z0 ≤ intOfZ ZArith.BinInt.Z.Z0; exact Int.le_refl _
  · change intOfZ ZArith.BinInt.Z.Z0 < _; omega

theorem slot_valid_aligned (cfg : Config.CompilerConfig) (f : Linear.function) {o : Z} {ty : typ}
    (h0 : 0 ≤ intOfZ o) (ha : ColourSlots.Aligned o ty) :
    Lineartyping.slot_valid cfg f .Local o ty = true := by
  unfold Lineartyping.slot_valid
  unfold_private
  simp only [Bool.and_eq_true]
  constructor
  · generalize hle : CompCert4Lean.Lib.Coqlib.zle ZArith.BinInt.Z.Z0 o = d
    cases d with
    | left hp => rfl
    | right hp =>
        change intOfZ o < intOfZ _ at hp
        have : intOfZ ZArith.BinInt.Z.Z0 = 0 := by decide
        omega
  · generalize hz : CompCert4Lean.Lib.Coqlib.zeq
        (ZArith.BinInt.Z.modulo o (typealign ty)) ZArith.BinInt.Z.Z0 = d
    cases d with
    | left hp => rfl
    | right hp => exact False.elim (hp (modulo_aligned ha))

/-- **The final colouring's facts.** -/
theorem findColoring_cf {cfg : Config.CompilerConfig} {ctx : AllocationContext} {X : XFunction}
    {L : Liveness} {col : Coloring} (sig : signature) (h : findColoring cfg ctx X L = .ok col)
    (hnl : ∀ i o ty, (variableInfo X i).fixed ≠ some (.S .Local o ty))
    (h32 : ∀ x, (variableInfo X x).fixed = none → (variableInfo X x).type ≠ .Tany32)
    (hfs : ∀ x sl o ty, (variableInfo X x).fixed = some (.S sl o ty) → GoodLoc cfg sig (.S sl o ty)) :
    CF cfg sig X col := by
  have hfix := BuiltinFacts.findColoring_fixed cfg ctx X L col h
  refine ⟨fun v l hg hc => ?_, hfix, fun v sl o ty hc => ?_⟩
  · cases hf : (variableInfo X v).fixed with
    | some l0 =>
        have e := hfix v l0 hf
        rw [e] at hc; injection hc with hc; subst hc
        have hv : vclass X v = locationClass l0 := by unfold vclass; rw [hf]
        cases l0 with
        | R m => exact ⟨fun e => hg (by rw [hf, e]), .inl hv.symm⟩
        | S sl o ty => exact ⟨hfs v sl o ty hf, .inl hv.symm⟩
    | none =>
        have hv : vclass X v = registerClass (variableInfo X v).type := by unfold vclass; rw [hf]
        cases l with
        | R m =>
            have hne := NoFP0.findColoring_good cfg ctx X L col h v _ hc hg
            have hlt : v < X.variables.size := by
              rw [← Provenance.findColoring_size cfg ctx X L col h]
              exact (Array.getElem?_eq_some_iff.mp hc).1
            have hcr := LTLReady.findColoring_classRespecting cfg ctx X L col h v m hlt hf
              (by unfold ColoringSound.locOf; rw [hc]; rfl)
            exact ⟨fun e => hne (by rw [e]), .inl (hcr.trans hv.symm)⟩
        | S sl o ty =>
            have hsl := BuiltinFacts.findColoring_local cfg ctx X L col h v sl o ty hc
              (fun sl' d t e => by rw [hf] at e; cases e)
            subst hsl
            have hsv : Lineartyping.slot_valid cfg (sigShell sig) .Local o ty = true :=
              slot_valid_aligned cfg _ (ColourTypes.findColoring_nonneg cfg ctx X L col h hnl v o ty hc)
                (ColourSlots.findColoring_aligned cfg ctx X L col h hnl v o ty hc)
            rcases ColourTypes.findColoring_slotType cfg ctx X L col h v _ o ty hc with ⟨j, hj⟩ | rfl | rfl
            · exact absurd hj (hnl j o ty)
            · exact ⟨⟨h32 v hf, hsv⟩, .inl hv.symm⟩
            · exact ⟨⟨by decide, hsv⟩, .inr trivial⟩
  · cases hf : (variableInfo X v).fixed with
    | none =>
        exact .inl (BuiltinFacts.findColoring_local cfg ctx X L col h v sl o ty hc
          (fun sl' d t e => by rw [hf] at e; cases e))
    | some l0 =>
        rw [hfix v l0 hf] at hc
        cases hc
        exact .inr rfl

end CompCert4Lean.Allocator.Complete.AsmgenFinalCF
