import CompCert4Lean.Allocator.Complete.KeyStep

set_option autoImplicit false

/-!
# `ShapeKeys` from the key trace

`shapeKeys_of` assembles `ShapeKeys.ShapeKeys` from the fields of `KeyTraceProof.keys`:
`finish_field`, `start` (`keys_zero`), the `types` statement `KeysFit` (`KeyTypesProof.keys_types`
proves it in this form), `step_field` and `dead_field`.
-/

namespace CompCert4Lean.Allocator.Complete.KeyFinish

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST CompCert4Lean.Lib.Maps
open CompCert4Lean.Allocator.Complete BudgetAnnotation ShapeKeys KeyTraceProof ShapeMatching
open CompCert4Lean.Config (CompilerConfig)

/-- The `types` field of the key trace, in the form `KeyTypesProof.keys_types` concludes. -/
def KeysFit (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function)
    (env : RTLtyping.regenv) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    RTLtyping.type_function cfg f = .OK env →
    ∀ i b, t.function.blocks[i]? = some b → i ≠ t.function.entry →
      ∀ ins, PTree.get b.source f.fn_code = some ins →
        ∀ p ≤ b.instructions.length,
          TypeFit env t (keys cfg t origin ins i b.instructions p) (liveAt t i b.instructions p)

/-- A block of any shape has an instruction. -/
theorem tshaped_ne_nil {ins : RTL.instruction} {T : List Tok} (h : TShaped ins T) : T ≠ [] := by
  cases ins <;> simp only [TShaped] at h
  all_goals first
    | (obtain ⟨ms, -, rfl⟩ := h; simp)
    | (obtain ⟨ms, ms', -, -, rfl | rfl⟩ := h <;> simp)
    | (obtain ⟨ms, ms', -, -, rfl⟩ := h; simp)

/-- **`ShapeKeys`**, from the premises of its fields. -/
theorem shapeKeys_of {cfg : CompilerConfig} {context : AllocationContext} {f : RTL.function}
    {env : RTLtyping.regenv} (htype : RTLtyping.type_function cfg f = .OK env)
    (hsimple : SimpleBuiltins f)
    (hR : RootDefs cfg context f) (hD : DefChains cfg context f) (hC : ClobberDead cfg context f)
    (hT : Terminal cfg context f) (hDW : ShapeWebs.DefWebs cfg context f)
    (hW : OperandChains.WrittenOperands cfg context f) (hS : StartArgs.StartChains cfg context f)
    (hKD : KilledDead cfg context f) (hCF : CoreFacts cfg context f)
    (hty : KeysFit cfg context f env) :
    ShapeKeys cfg context f env := by
  intro t origin ht ho i b hb hi ins hget hcov
  have hsr := hsimple.at hget
  have hne : b.instructions ≠ [] := by
    have hT' : TShaped ins (b.instructions.map xtok) :=
      (ShapeProof.trace_xshaped ht).shape b (ShapeProof.mem_of_get hb) ins hget
    intro e; exact tshaped_ne_nil hT' (by rw [e]; rfl)
  refine ⟨keys cfg t origin ins i b.instructions, ?_, ?_, ?_, ?_, ?_⟩
  · exact finish_field htype hR hD hC hT hDW t origin ht ho i b hb hi ins hget (.inl hcov) hsr
  · intro z _ k hk
    rwa [keys_zero cfg t origin ins i b.instructions hne] at hk
  · exact hty t origin ht ho htype i b hb hi ins hget
  · exact step_field hW hS hKD hCF t origin ht ho i b hb hi ins hget (.inl hcov) hsr hcov
  · intro res hres z _ k hk
    exact dead_field cfg t origin hcov i b.instructions res hres z k hk

end CompCert4Lean.Allocator.Complete.KeyFinish
