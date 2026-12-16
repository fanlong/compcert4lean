import CompCert4Lean.Allocator.Complete.KeyTypesStart

/-!
# Typed moves of the initial XTL

`MovesTyped`: every move of the XTL `buildXTL` builds (before dead-code elimination and
spilling) copies between variables of one own type, into a fixed machine register, or from a
fixed machine register into a range root. `EndTypedAll` follows from it through dead-code
elimination and the spill rounds (`KeyTypesEnd`).
-/

namespace CompCert4Lean.Allocator.Complete.KeyTypesMoves

open CompCert4Lean.Backend CompCert4Lean.Backend.Locations CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation KeyTypesStart
open CompCert4Lean.Config (CompilerConfig)

/-- `z` is fixed to a machine register. -/
def FixedReg (X : XFunction) (z : Nat) : Prop := ∃ m, (variableInfo X z).fixed = some (.R m)

/-- A move from `s` to `d` keeps own types: the same own type, a fixed machine-register
destination of type `Tany64`, or a fixed machine-register source into a range root. -/
def MoveTyped (origin : Array (List Nat)) (X : XFunction) (s d : Nat) : Prop :=
  (variableInfo X s).type = (variableInfo X d).type ∨
    (FixedReg X d ∧ (variableInfo X d).type = .Tany64) ∨
    (FixedReg X s ∧ isRoot origin d = true)

/-- Every move of an instruction is typed. -/
def MovesOK (origin : Array (List Nat)) (X : XFunction) : XInstruction → Prop
  | .move s d => MoveTyped origin X s d
  | .parmove ss ds _ _ => ∀ p ∈ ss.zip ds, MoveTyped origin X p.1 p.2
  | _ => True

/-- **Allocator statement.** Every move of every block of the initial XTL is typed, with own
types and roots of the final function. -/
def MovesTyped (cfg : CompilerConfig) (context : AllocationContext) (f : RTL.function) : Prop :=
  ∀ t origin, allocateTrace cfg context f = .ok t → rangeOrigins t = .ok origin →
    ∀ (i : Nat) (b : XBlock), t.initial.blocks[i]? = some b →
      ∀ x ∈ b.instructions, MovesOK origin t.function x

end CompCert4Lean.Allocator.Complete.KeyTypesMoves
