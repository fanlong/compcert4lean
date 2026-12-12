import CompCert4Lean.Allocator.EntryPremises
import CompCert4Lean.Allocator.ColoringSound

/-!
# Variable-layout facts the entry obligation uses (completeness plan §5.8)

`EntryLayoutFacts` (E7) collects the data-level facts about the final round's variables and
coloring that the entry obligation (`EntryObligation`) needs besides `EntryBlockFacts` (E1) and
`EntryLiveRootsFacts` (E4):

* the XTL entry block has no predecessors (so `holdsAtBlocks` starts it empty);
* range keys are RTL register keys (positive); no range root is fixed; the entry parallel
  move's temporaries are unfixed and not range roots, and its destinations are distinct;
* a live range of RTL register `r` has `r`'s type;
* an unfixed variable is colored to a register other than `FP0` or to a local slot of its own
  type at a nonnegative offset;
* a reload temporary in the entry block is colored to a register;
* every parameter has a live range (`splitRanges`' `parameters` map).
-/

namespace CompCert4Lean.Allocator.EntryLayout

open CompCert4Lean.Backend CompCert4Lean.Backend.Locations CompCert4Lean.Backend.Registers
open CompCert4Lean.Common.AST CompCert4Lean.X86.Machregs
open CompCert4Lean.Allocator BudgetAnnotation XTLFixed EntryPremises ColoringSound
open CompCert4Lean.Foundation.Numbers.Rocq.Coq

/-- **E7.** Layout facts of every successful trace of `f` typed by `env`. -/
structure EntryLayout (cfg : Config.CompilerConfig) (f : RTL.function) (env : RTLtyping.regenv)
    (t : Trace) : Prop where
  entry_preds : ∀ b : XBlock, t.function.blocks[t.function.entry]? = some b → b.predecessors = []
  range_unfixed : ∀ (x k : Nat), RangeOf t x k → fixedAt t.function.variables x = none
  range_key : ∀ (x k : Nat), RangeOf t x k → 0 < k
  temps_fresh : ∀ eb : EntryBlock cfg f t,
    t.ranges.parents.size ≤ eb.integerTemp ∧ t.ranges.parents.size ≤ eb.floatTemp ∧
      fixedAt t.function.variables eb.integerTemp = none ∧
      fixedAt t.function.variables eb.floatTemp = none
  pairs_nodup : ∀ eb : EntryBlock cfg f t, (eb.pairs.map Prod.snd).Nodup
  range_type : ∀ (x k : Nat), RangeOf t x k →
    x < t.ranges.parents.size ∧ x < t.function.variables.size ∧
      ∀ r : reg, regKey r = k → (variableInfo t.function x).type = env r
  colour : ∀ x : Nat, x < t.function.variables.size → fixedAt t.function.variables x = none →
    (∃ m, locOf t.coloring x = .R m ∧ m ≠ FP0) ∨
      ∃ ofs, 0 ≤ intOfZ ofs ∧ locOf t.coloring x = .S .Local ofs (variableInfo t.function x).type
  reload_reg : ∀ (b : XBlock) (s tmp : Nat) (rest : List XInstruction),
    t.function.blocks[t.function.entry]? = some b → b.instructions = .reload s tmp :: rest →
    ∃ m, locOf t.coloring tmp = .R m
  params_mapped : ∀ r ∈ f.fn_params, ∃ i, t.parameters[regKey r]? = some i

def EntryLayoutFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) (env : RTLtyping.regenv) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → EntryLayout cfg f env t

end CompCert4Lean.Allocator.EntryLayout
