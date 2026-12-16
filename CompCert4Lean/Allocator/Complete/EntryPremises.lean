import CompCert4Lean.Allocator.Complete.BudgetAnnotation
import CompCert4Lean.Allocator.Complete.XTLFixed

/-!
# Data-level facts about the function entry (completeness plan §5.8)

Two statements the entry obligation (`BudgetObligation.entry`) is reduced to, about the final
round of a successful allocation trace:

* `EntryBlockFacts` (E1): the XTL entry block is the final spill round's rewriting of the
  parameter moves followed by a branch to the RTL entry; each move copies a parameter's location
  into the parameter's live-range root; every parameter root live after the block keeps its
  move; the LTL entry block is the rewritten moves' emitted code followed by that branch; and
  block sources are unique.

A spill round can rewrite the entry moves: a single move between two spilled variables (a
stack-passed parameter whose root is coloured to the stack) becomes a reload into a fresh
temporary followed by a spill (`[reload s t, spill t d]`). This is the only rewriting:
`spillInstruction` emits a parallel move unchanged, and the entry block is rewritten first, from
no equations, so the reload's temporary is fresh (`moves_shape`).
* `EntryLiveRootsFacts` (E4): a variable live at the start of the RTL entry block that is a range
  of a parameter is that parameter's root.
-/

namespace CompCert4Lean.Allocator.Complete.EntryPremises

open CompCert4Lean.Backend CompCert4Lean.Backend.Registers CompCert4Lean.Common.AST
open CompCert4Lean.Allocator.Complete BudgetAnnotation XTLFixed

/-- The XTL code of the entry moves for the pairs `(source, destination)` that survive dead-code
elimination (as `parallel` and `eliminateInstruction` build it). -/
def entryCode (pairs : List (Nat × Nat)) (integerTemp floatTemp : Nat) : List XInstruction :=
  match pairs with
  | [] => []
  | [(source, destination)] => [.move source destination]
  | _ => [.parmove (pairs.map Prod.fst) (pairs.map Prod.snd) integerTemp floatTemp]

/-- `code` (with the slot counter going from `slot` to `slot'`) is the concatenation of
`emitInstruction`'s outputs for `instructions`, as `emitLTL` threads them. -/
inductive EmitsAll (c : Coloring) : List XInstruction → Nat → List LTL.instruction → Nat → Prop
  | nil (slot : Nat) : EmitsAll c [] slot [] slot
  | cons (ins : XInstruction) (rest : List XInstruction) (slot middle slot' : Nat)
      (first others : List LTL.instruction) :
      emitInstruction c ins slot = .ok (first, middle) → EmitsAll c rest middle others slot' →
      EmitsAll c (ins :: rest) slot (first ++ others) slot'

/-- The live-range root of parameter `r` (`splitRanges`' `parameters` map). -/
def paramRoot (t : Trace) (r : reg) : Nat :=
  rangeRoot t.ranges.parents ((t.parameters[regKey r]?).getD 0)

/-- The XTL and LTL entry blocks of a trace. -/
structure EntryBlock (cfg : Config.CompilerConfig) (f : RTL.function) (t : Trace) where
  block : XBlock
  pairs : List (Nat × Nat)
  integerTemp : Nat
  floatTemp : Nat
  /-- The entry moves as the final spill round rewrote them. -/
  moves : List XInstruction
  successor : Nat
  successorBlock : XBlock
  code : List LTL.instruction
  slot : Nat
  slot' : Nat
  block_get : t.function.blocks[t.function.entry]? = some block
  /-- A spill round leaves the entry moves alone, except that a single move between two
  spilled variables becomes a reload into a fresh temporary and a spill. -/
  moves_shape : moves = entryCode pairs integerTemp floatTemp ∨
    ∃ s d tmp, pairs = [(s, d)] ∧ moves = [.reload s tmp, .spill tmp d] ∧
      t.ranges.parents.size ≤ tmp ∧ tmp ≠ s ∧ tmp ≠ d
  /-- The parallel-move temporaries are fresh, unfixed variables. -/
  temps_fresh : t.ranges.parents.size ≤ integerTemp ∧ t.ranges.parents.size ≤ floatTemp ∧
    fixedAt t.function.variables integerTemp = none ∧ fixedAt t.function.variables floatTemp = none
  block_code : block.instructions = moves ++ [.branch f.fn_entrypoint]
  block_successors : block.successors = [successor]
  successor_get : t.function.blocks[successor]? = some successorBlock
  successor_source : successorBlock.source = f.fn_entrypoint
  successor_ne : successor ≠ t.function.entry
  /-- Each move copies parameter `i`'s location into parameter `i`'s root. -/
  pairs_params : ∀ p ∈ pairs, ∃ i, ∃ (hi : i < f.fn_params.length), ∃ l,
    (Conventions.loc_parameters cfg f.fn_sig)[i]? = some (.One l) ∧
      fixedAt t.function.variables p.1 = some l ∧ p.2 = paramRoot t f.fn_params[i]
  /-- A parameter root live after the entry block keeps its move. -/
  pairs_live : ∀ i (hi : i < f.fn_params.length),
    paramRoot t f.fn_params[i] ∈ t.liveness.after[t.function.entry]?.getD {} →
      ∃ s, (s, paramRoot t f.fn_params[i]) ∈ pairs
  /-- The LTL entry block is the rewritten moves' emitted code followed by the branch. -/
  target_code : Lib.Maps.PTree.get t.target.fn_entrypoint t.target.fn_code =
    some (code ++ [.Lbranch f.fn_entrypoint])
  slot_above : allocatedStackWords t.coloring ≤ slot
  emitted : EmitsAll t.coloring moves slot code slot'
  /-- Distinct blocks have distinct sources. -/
  sources_unique : ∀ (i i' : Nat) (b b' : XBlock), t.function.blocks[i]? = some b → t.function.blocks[i']? = some b' →
    b.source = b'.source → i = i'

/-- **E1.** Every successful trace has entry-block data. -/
def EntryBlockFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t → Nonempty (EntryBlock cfg f t)

/-- `x` is the root of a live range of the RTL register with key `k` (any map `rangeOrigins`
reads). -/
def RangeOf (t : Trace) (x k : Nat) : Prop :=
  ∃ m ∈ t.parameters :: t.ranges.entries.toList.flatMap (fun e : RangeInfo =>
      [e.before, e.after, e.uses, e.definitions]),
    ∃ i, m[k]? = some i ∧ rangeRoot t.ranges.parents i = x

/-- **E4.** At the start of the RTL entry block, a live range of a parameter is the parameter's
root. -/
def EntryLiveRootsFacts (cfg : Config.CompilerConfig) (context : AllocationContext)
    (f : RTL.function) : Prop :=
  ∀ t, allocateTrace cfg context f = .ok t →
    ∀ (j : Nat) (bj : XBlock), t.function.blocks[j]? = some bj → bj.source = f.fn_entrypoint →
      ∀ x ∈ t.liveness.before[j]?.getD {}, ∀ r ∈ f.fn_params, RangeOf t x (regKey r) →
        x = paramRoot t r

end CompCert4Lean.Allocator.Complete.EntryPremises
