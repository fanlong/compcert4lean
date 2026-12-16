import CompCert4Lean.Allocator.Complete.BuiltinFacts
import CompCert4Lean.Allocator.Complete.BridgeAllocation

/-!
# Emission facts of the allocator meet the bridge

`BuiltinFacts.allocate_builtins` (E1–E3, E2') gives every emitted builtin of
`allocate` output its RTL origin. Restated as `BridgeAllocation.EmissionMatches`,
it gives `LTLBuiltinsOK` for allocated code from RTL readiness alone.
-/

namespace CompCert4Lean.Allocator.Complete.BuiltinEmission

open CompCert4Lean.Common.AST
open CompCert4Lean.Backend
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator.Complete.BridgeLTL (LTLBuiltinsOK)
open CompCert4Lean.Allocator.Complete.ShapeMatching
open CompCert4Lean.Allocator.Complete.BuiltinFacts
open CompCert4Lean.Allocator.Complete.BridgeAllocation

theorem allocate_sig (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : RTL.function)
    {tf : LTL.function} {stats : AllocationStats} (h : allocate cfg ctx f = .ok (tf, stats)) :
    tf.fn_sig = f.fn_sig := by
  have key : ∀ X0 types l, buildXTL cfg f types = .ok X0 →
      allocationRounds cfg ctx (eliminateDeadCode X0 l).1 (eliminateDeadCode X0 l).2 0 ∅ =
        .ok (tf, stats) → tf.fn_sig = f.fn_sig := fun X0 types l hb hr => by
    obtain ⟨X, col, r, hrel, hem⟩ := allocationRounds_spec cfg ctx _ _ 0 ∅ hr
    have hx := (buildXTL_shaped cfg f types hb).of_rel ((eliminateDeadCode_rel X0 l).trans hrel)
    rw [(emitLTL_spec X col hem).sig, hx.sig]
  unfold allocate at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | exact key _ _ _ (by assumption) h

theorem annot_eq (ef : external_function) : isAnnotOrDebug ef = annotLike ef := by
  cases ef <;> rfl

theorem debug_eq (ef : external_function) : isDebug ef = isDebugEF ef := by
  cases ef <;> rfl

theorem leaf_of {env : Env} {ef : external_function} {r : Reg} {l : loc}
    (h : ArgLeaf env ef r l) : ELeaf env ef (annotLike ef) r l := by
  obtain ⟨h0, hs, hr, _, hc⟩ := h
  exact ⟨h0, hs, by rw [← annot_eq]; exact hr, hc⟩

theorem arg_of {env : Env} {ef : external_function} {a : builtin_arg Reg} {b : builtin_arg loc}
    (h : ArgMatch (ArgLeaf env ef) a b) : argMatchP (ELeaf env ef (annotLike ef)) a b := by
  induction h with
  | BA hp => exact leaf_of hp
  | BA_splitlong _ _ ih1 ih2 | BA_addptr _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | _ => simp only [argMatchP] <;> trivial

theorem args_of {env : Env} {ef : external_function} {a : List (builtin_arg Reg)}
    {b : List (builtin_arg loc)} (h : ArgsMatch (ArgLeaf env ef) a b) :
    argsMatchP (ELeaf env ef (annotLike ef)) a b := by
  induction h with
  | nil => trivial
  | cons hx _ ih => exact ⟨arg_of hx, ih⟩

theorem res_of {env : RTLtyping.regenv} {a : builtin_res Reg} {b : builtin_res mreg}
    (h : ResMatch (ResLeaf env) a b) : resMatchP (fun _ m => m ≠ .FP0) a b := by
  induction h with
  | BR hp => exact hp.1
  | BR_none => trivial
  | BR_splitlong _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

/-- **The emission facts of `allocate` output.** -/
theorem emissionMatches_of_allocate (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (f : RTL.function) {tf : LTL.function} {stats : AllocationStats}
    (h : allocate cfg ctx f = .ok (tf, stats)) (env : RTLtyping.regenv)
    (henv : RTLtyping.type_function cfg f = .OK env) : EmissionMatches f env tf := by
  refine ⟨allocate_sig cfg ctx f h, fun pc L hL ef args res hi => ?_⟩
  obtain ⟨rargs, rres, s, pc', hpc, ⟨rargs', hsub, hd, ha⟩, hr, hrc, h1, h2⟩ :=
    allocate_builtins cfg ctx f h env henv pc L hL ef args res hi
  exact ⟨rargs, rres, s, pc', hpc,
    ⟨rargs', hsub, fun e => hd (by rw [debug_eq]; exact e), args_of ha⟩, res_of hr, hrc, h1, h2⟩

/-- **`LTLBuiltinsOK` of `allocate` output**, from RTL readiness of its source. -/
theorem ltlBuiltinsOK_of_allocate (cfg : Config.CompilerConfig) (ctx : AllocationContext)
    (f : RTL.function) {tf : LTL.function} {stats : AllocationStats}
    (h : allocate cfg ctx f = .ok (tf, stats)) (env : RTLtyping.regenv)
    (henv : RTLtyping.type_function cfg f = .OK env) (hf : RTLBuiltinsReady f env) :
    LTLBuiltinsOK tf = true :=
  ltlBuiltinsOK_of_emission f env tf hf (emissionMatches_of_allocate cfg ctx f h env henv)

end CompCert4Lean.Allocator.Complete.BuiltinEmission
