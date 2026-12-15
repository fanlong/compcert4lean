import CompCert4Lean.Backend.RTLtyping

/-!
# The `NoAny32` premise

Asmgen has no 64-bit code for a `Tany32` stack access (`AsmgenReady.stackReady`, as CompCert's
`loadind`/`storeind`), so the allocator's slots must not have type `Tany32`. A slot's type is a
variable's type, and a variable's type comes from the RTL typing or from a signature's argument
types. In `AST`, `Tany32` arises only from the `Many32` chunk and the `Xany32` signature type,
neither of which C produces; `NoAny32` states exactly that the allocator's input has neither.
-/

namespace CompCert4Lean.Allocator.Complete.AsmgenNoAny32

open CompCert4Lean.Common.AST CompCert4Lean.Backend CompCert4Lean.Lib.Maps

/-- No argument of `sg` has type `Xany32`. -/
def SigNoAny32 (sg : signature) : Prop := ∀ t ∈ sg.sig_args, t ≠ .Xany32

/-- **The allocator's input never types anything `Tany32`.** The inferred register typing has no
`Tany32`, and neither has the function's own signature nor any call or tail call signature. -/
def NoAny32 (cfg : Config.CompilerConfig) (f : RTL.function) : Prop :=
  (∀ env, RTLtyping.type_function cfg f = .OK env → ∀ r, env r ≠ .Tany32) ∧
  SigNoAny32 f.fn_sig ∧
  ∀ pc sg ros args, (∃ res s, PTree.get pc f.fn_code = some (.Icall sg ros args res s)) ∨
      PTree.get pc f.fn_code = some (.Itailcall sg ros args) → SigNoAny32 sg

end CompCert4Lean.Allocator.Complete.AsmgenNoAny32
