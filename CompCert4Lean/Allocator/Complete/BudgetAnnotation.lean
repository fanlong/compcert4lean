import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Backend.AllocationMonotone
import CompCert4Lean.Allocator.Complete.LivenessSound
import CompCert4Lean.Allocator.Complete.ColoringSound
import CompCert4Lean.Allocator.Complete.ColoringProper

/-!
# Equation budgets read off the allocator

`AllocationComplete.AllocationBudget` asks for an equation set at the start of
every block (`before`) and at its end (`after`). The allocator determines a
canonical candidate. At a block boundary, every XTL variable `x` live there
(final-round `Liveness`) contributes `ekind := Full, ereg := r,
eloc := coloring.locations[x]` for each RTL register `r` whose value `x`
holds:

* a live-range root holds the RTL register it splits (`SplitRanges`);
* a reload or spill temporary holds the values of the spilled variable it
  copies (`Spilling`), including EBB reload temporaries live across blocks.

`annotationProblems` checks the budget fields on this annotation
executably, and `budget_of_annotation` shows an empty result gives an
`AllocationBudget`. Monotonicity (`AllocationMonotone`) reduces the `Within`
quantifiers to one transfer per block. §5.2–§5.8 of the completeness plan are
meant to prove that this annotation always passes.

`allocateTrace` repeats `Allocator.Complete.allocate` and keeps the final XTL,
liveness and coloring. It is a diagnostic and must track `allocate`.
-/

namespace CompCert4Lean.Allocator.Complete.BudgetAnnotation

open Backend Backend.Allocation Backend.AllocationComplete Backend.Registers Backend.Locations
open Lib.Maps Common.AST Common.Errors
open Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Backend.RTLtyping (regenv)
open CompCert4Lean.Config (CompilerConfig)

structure Trace where
  initial : XFunction
  initialLiveness : Liveness
  ranges : RangeState
  parameters : IndexMap
  function : XFunction
  liveness : Liveness
  coloring : Coloring
  target : LTL.function
  /-- The RTL function allocated. -/
  source : RTL.function

/-- `allocationRounds`, keeping the final round's internals. -/
def roundsTrace (cfg : CompilerConfig) (context : AllocationContext) (original : XFunction)
    (round : Nat) (spilled : IndexSet) :
    Except String (XFunction × Liveness × Coloring × LTL.function) := do
  let (function, _) ← if round == 0 then pure (original, 0) else insertSpills original spilled round
  let liveness ← analyzeLiveness function
  let coloring ← findColoring cfg context function liveness
  let needed ← neededSpills function coloring
  if needed.isEmpty then
    let (result, _, _) ← emitLTL function coloring
    return (function, liveness, coloring, result)
  else
    if needed.toList.any (fun index => index >= original.variables.size) then
      throw "spill temporary could not be allocated"
    if h : spilled.size < (setUnion spilled needed).size ∧
        (setUnion spilled needed).size ≤ original.variables.size then
      roundsTrace cfg context original (round + 1) (setUnion spilled needed)
    else
      throw noProgressError
termination_by original.variables.size - spilled.size
decreasing_by omega

/-- `allocate`, keeping the range map and the final round's internals. -/
def allocateTrace (cfg : CompilerConfig) (context : AllocationContext) (source : RTL.function) :
    Except String Trace := do
  let types ← match RTLtyping.type_function cfg source with
    | .OK types => pure types
    | .Error _ => throw "register allocator received ill-typed RTL"
  let (ranges, parameters, _) ← splitLiveRanges source types
  let initial ← buildXTL cfg source types
  let liveness ← analyzeLiveness initial
  let initialLiveness := liveness
  let (original, _) := eliminateDeadCode initial liveness
  let (function, liveness, coloring, target) ← roundsTrace cfg context original 0 {}
  return ⟨initial, initialLiveness, ranges, parameters, function, liveness, coloring, target,
    source⟩

/-- The RTL register key of each live-range root (`SplitRanges`). -/
def rangeOrigins (t : Trace) : Except String (Array (List Nat)) := do
  let mut origin : Array (List Nat) := Array.replicate t.function.variables.size []
  let maps := t.parameters :: t.ranges.entries.toList.flatMap fun entry =>
    [entry.before, entry.after, entry.uses, entry.definitions]
  for map in maps do
    for (key, index) in map.toList do
      let root := rangeRoot t.ranges.parents index
      match origin[root]? with
      | some [] => origin := origin.set! root [key]
      | some [previous] =>
          if previous != key then
            throw s!"live range {root} splits two RTL registers {previous} and {key}"
      | _ => pure ()
  return origin

/-- RTL register keys held by variables that are not range roots (reload and
spill temporaries, fixed registers), at one program point. -/
abbrev Holds := Std.TreeMap Nat (List Nat)

def holdsOf (origin : Array (List Nat)) (holds : Holds) (x : Nat) : List Nat :=
  match origin[x]? with
  | some (key :: rest) => key :: rest
  | _ => holds.getD x []

/-- `x` receives a value holding `keys`. Redefining a range root kills its
register in every temporary (as `killValue` does for reload equations). -/
def setHolds (origin : Array (List Nat)) (x : Nat) (keys : List Nat) (holds : Holds) : Holds :=
  match origin[x]? with
  | some defined@(_ :: _) => holds.map fun _ held => held.filter (!defined.contains ·)
  | _ => holds.insert x keys

/-- Forward effect of one instruction on `Holds`. -/
def holdsStep (origin : Array (List Nat)) (holds : Holds) : XInstruction → Holds
  | .move source destination | .reload source destination =>
      setHolds origin destination (holdsOf origin holds source) holds
  | .spill temporary value =>
      let holds := setHolds origin value [] holds
      let keys := holdsOf origin holds temporary
      let extra := (holdsOf origin holds value).filter (!keys.contains ·)
      setHolds origin temporary (keys ++ extra) holds
  | .parmove sources destinations _ _ =>
      let values := sources.map (holdsOf origin holds)
      (destinations.zip values).foldl (fun holds (d, keys) => setHolds origin d keys holds) holds
  | .op _ _ destination | .load _ _ _ destination => setHolds origin destination [] holds
  | .call _ _ _ results => results.foldl (fun holds d => setHolds origin d [] holds) holds
  | .builtin _ _ result =>
      (params_of_builtin_res result).foldl (fun holds d => setHolds origin d [] holds) holds
  | _ => holds

/-- Mark the single-predecessor successors of a block as starting with `out`, and queue them. -/
def pushSingles (blocks : Array XBlock) (out : Holds) (successors : List Nat) (start : Array Holds) :
    Array Holds :=
  successors.foldl (fun start successor =>
    if (blocks[successor]?.map (·.predecessors.length == 1)).getD false then
      start.set! successor out else start) start

/-- The holds at the end of `block` from `start`: the instruction step `step` over its
instructions, then `close` at the block end. -/
def blockHolds (step : Holds → XInstruction → Holds) (close : XBlock → Holds → Holds)
    (block : XBlock) (start : Holds) : Holds :=
  close block (block.instructions.foldl step start)

/-- The successors of `block` with a single predecessor, in order. -/
def singleSuccessors (blocks : Array XBlock) (block : XBlock) : List Nat :=
  block.successors.filter fun successor =>
    (blocks[successor]?.map (·.predecessors.length == 1)).getD false

/-- The worklist behind `holdsAtBlocks`, in `spillTraversal`'s order: visit a block, record its
end holds, and pass them on to its single-predecessor successors, which are visited next. -/
def holdsTraversal (blocks : Array XBlock) (step : Holds → XInstruction → Holds)
    (close : XBlock → Holds → Holds) (pending : List Nat) (visited : IndexSet) (start finish : Array Holds) : Array Holds × Array Holds :=
  match pending with
  | [] => (start, finish)
  | index :: rest =>
      if hvisited : visited.contains index then
        holdsTraversal blocks step close rest visited start finish
      else
        match hblock : blocks[index]? with
        | none => holdsTraversal blocks step close rest visited start finish
        | some block =>
            holdsTraversal blocks step close (singleSuccessors blocks block ++ rest) (visited.insert index)
              (pushSingles blocks (blockHolds step close block (start[index]?.getD {})) block.successors start)
              (finish.set! index (blockHolds step close block (start[index]?.getD {})))
termination_by (Measures.unvisited visited blocks.size, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp hblock).1
    · exact Bool.eq_false_iff.mpr hvisited

/-- The variables an XTL instruction defines (as `SlotSeparation.instrDefs`). -/
def xtlDefs : XInstruction → List Nat
  | .move _ d | .reload _ d | .spill _ d => [d]
  | .parmove _ ds _ _ => ds
  | .op _ _ r | .load _ _ _ r => [r]
  | .call _ _ _ res => res
  | .builtin _ _ res => params_of_builtin_res res
  | _ => []

/-- The keys among `keys` that no instruction of `xs` defines as a range root: an RTL definition
the XTL block does not realise (dead-code elimination removed it). -/
def lostDefs (origin : Array (List Nat)) (xs : List XInstruction) (keys : List Nat) : List Nat :=
  let rootKeys := (xs.flatMap xtlDefs).flatMap fun z => origin[z]?.getD []
  keys.filter fun k => !rootKeys.contains k

/-- An RTL self-move `r := r`: it changes no value, and splitting may give its definition the
range of its use, so that `makeBlock` drops it. -/
def selfMove : RTL.instruction → Bool
  | .Iop op args d _ =>
      match X86.Op.is_move_operation op args with
      | some r => r == d
      | none => false
  | _ => false

/-- The RTL definitions a block must realise: those of its RTL instruction, unless that is a
self-move. -/
def closedDefs (ins : RTL.instruction) : List Nat :=
  if selfMove ins then [] else (RTL.instr_defs ins).toList.map regKey

/-- The holds at the end of `block`, after its instructions: a register its RTL instruction
defines but the block does not realise is held by no non-root variable (a self-move defines
nothing new). The instruction step never sees such a definition. -/
def holdsClose (t : Trace) (origin : Array (List Nat)) (block : XBlock) (holds : Holds) : Holds :=
  match PTree.get block.source t.source.fn_code with
  | none => holds
  | some ins =>
      let keys := lostDefs origin block.instructions (closedDefs ins)
      holds.map fun z held =>
        if (origin[z]?.getD []).isEmpty then held.filter (!keys.contains ·) else held

/-- `Holds` at the start and end of each block. Values flow only along edges
into single-predecessor blocks, as reload equations do (`spillTraversal`, same order). -/
def holdsAtBlocks (t : Trace) (origin : Array (List Nat)) : Array Holds × Array Holds :=
  let blocks := t.function.blocks
  let roots := t.function.entry :: (List.range blocks.size).filter fun index =>
    (blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false
  holdsTraversal blocks (holdsStep origin) (holdsClose t origin) (roots ++ List.range blocks.size) {}
    (Array.replicate blocks.size {}) (Array.replicate blocks.size {})

/-- The equations at one program point: `key = location(x)` for each live variable `x` with a
location and each RTL key it holds. Variables holding no key relate no RTL register to a
location, so they contribute nothing. -/
def equationsOf (t : Trace) (origin : Array (List Nat)) (holds : Holds) (live : IndexSet)
    (_where : String) : Except String eqs := do
  let mut e := empty_eqs
  for x in live.toList do
    let some location := t.coloring.locations[x]? | continue
    for key in holdsOf origin holds x do
      e := add_equation { ekind := .Full, ereg := PArith.BinPos.Pos.of_nat key, eloc := location } e
  return e

/-- The allocator's annotation: equation sets at the start and end of each
RTL node's block. -/
def annotation (t : Trace) : Except String (PTree.t eqs × PTree.t eqs) := do
  let origin ← rangeOrigins t
  let (start, finish) := holdsAtBlocks t origin
  let mut before := PTree.empty eqs
  let mut after := PTree.empty eqs
  for index in [:t.function.blocks.size] do
    if index == t.function.entry then continue
    let some block := t.function.blocks[index]? | throw "invalid block"
    let where_ := s!"node {regKey block.source}"
    before := PTree.set block.source (← equationsOf t origin (start[index]?.getD {})
      (t.liveness.before[index]?.getD {}) (where_ ++ " (start)")) before
    after := PTree.set block.source (← equationsOf t origin (finish[index]?.getD {})
      (t.liveness.after[index]?.getD {}) (where_ ++ " (end)")) after
  return (before, after)

def typText : typ → String
  | .Tint => "i" | .Tfloat => "f" | .Tlong => "l" | .Tsingle => "s"
  | .Tany32 => "a32" | .Tany64 => "a64"

def locText : loc → String
  | .R m => s!"R{machineIndex m}"
  | .S sl ofs ty =>
      let kind := match sl with | .Local => "L" | .Incoming => "I" | .Outgoing => "O"
      s!"S{kind}{intOfZ ofs}:{typText ty}"

def equationText (q : equation) : String :=
  let kind := match q.ekind with | .Full => "" | .Low => ".lo" | .High => ".hi"
  s!"x{posToNat q.ereg}{kind}@{locText q.eloc}"

/-- Equations of `e` missing from `e'`. -/
def diffText (e e' : eqs) : String :=
  String.intercalate ", " (((EqSet.elements e.eqs1).filter fun q => !EqSet.mem q e'.eqs1).map
    equationText)

/-- Executable check of the `AllocationBudget` fields, with
`live n := (PTree.get n (pair_codes f tf)).isSome`. -/
def annotationProblems (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) (before after : RTL.node → eqs) : List String := Id.run do
  let bsh := pair_codes f tf
  let mut problems : List String := []
  if (PTree.get f.fn_entrypoint bsh).isNone then
    problems := "entry node has no block shape" :: problems
  for (n, sh) in PTree.elements bsh do
    match transfer_aux cfg f env sh (after n) with
    | none =>
        let detail := match analyze true cfg f env bsh with
          | some an => match PMap.get n an with
            | OK e => s!"; checker has [{diffText e (after n)}] not in annotation, annotation has [{diffText (after n) e}] beyond checker"
            | Error _ => ""
          | none => ""
        problems := s!"node {posToNat n}: transfer fails on the annotation{detail}" :: problems
    | some r =>
        unless EqSet.subset r.eqs1 (before n).eqs1 do
          problems := s!"node {posToNat n}: transfer needs {diffText r (before n)} beyond the start annotation" :: problems
    for s in successors_block_shape sh do
      if (PTree.get s bsh).isNone then
        problems := s!"node {posToNat n}: successor {posToNat s} has no block shape" :: problems
      unless EqSet.subset (before s).eqs1 (after n).eqs1 do
        problems := s!"edge {posToNat n}->{posToNat s}: {diffText (before s) (after n)} missing at the end" :: problems
  if (check_entrypoints_aux cfg f tf env (before f.fn_entrypoint)).isNone then
    problems := "entry: check_entrypoints_aux rejects the entry annotation" :: problems
  return problems.reverse

/-- Boolean form of `annotationProblems`, for `budget_of_annotation`. -/
def annotationOk (cfg : CompilerConfig) (f : RTL.function) (tf : LTL.function)
    (env : regenv) (before after : RTL.node → eqs) : Bool :=
  let bsh := pair_codes f tf
  (PTree.get f.fn_entrypoint bsh).isSome &&
  (PTree.elements bsh).all (fun (n, sh) =>
    (match transfer_aux cfg f env sh (after n) with
      | some r => EqSet.subset r.eqs1 (before n).eqs1
      | none => false) &&
    (successors_block_shape sh).all fun s =>
      (PTree.get s bsh).isSome && EqSet.subset (before s).eqs1 (after n).eqs1) &&
  (check_entrypoints_aux cfg f tf env (before f.fn_entrypoint)).isSome

theorem eqsLe_of_subset {e e' : eqs} (h : EqSet.subset e.eqs1 e'.eqs1 = true) : EqsLe e e' :=
  EqSet.subset_2 _ _ h

/-- A passing annotation is an equation budget, so the checker accepts. -/
theorem budget_of_annotation {cfg : CompilerConfig} {f : RTL.function} {tf : LTL.function}
    {env : regenv} {before after : RTL.node → eqs}
    (h : annotationOk cfg f tf env before after = true) :
    Nonempty (AllocationBudget cfg f tf env) := by
  simp only [annotationOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hentry, hnodes⟩, hcheck⟩ := h
  have node : ∀ n sh, PTree.get n (pair_codes f tf) = some sh →
      (∃ r, transfer_aux cfg f env sh (after n) = some r ∧ EqsLe r (before n)) ∧
      ∀ s ∈ successors_block_shape sh,
        (PTree.get s (pair_codes f tf)).isSome = true ∧ EqsLe (before s) (after n) := by
    intro n sh hsh
    obtain ⟨ht, hs⟩ := hnodes (n, sh) (PTree.elements_correct_proof _ n hsh)
    refine ⟨?_, fun s hs' => ?_⟩
    · revert ht
      cases transfer_aux cfg f env sh (after n) with
      | none => intro ht; cases ht
      | some r => intro ht; exact ⟨r, rfl, eqsLe_of_subset ht⟩
    · obtain ⟨h1, h2⟩ := hs s hs'
      exact ⟨h1, eqsLe_of_subset h2⟩
  refine ⟨{
    live := fun n => (PTree.get n (pair_codes f tf)).isSome = true
    after, before
    live_entry := hentry
    live_succ := fun n sh s _ hsh hs => ((node n sh hsh).2 s hs).1
    shape := ?_
    edge := fun n sh s _ hsh hs => ((node n sh hsh).2 s hs).2
    entry := ?_ }⟩
  · intro n hn
    cases hsh : PTree.get n (pair_codes f tf) with
    | none => rw [hsh] at hn; cases hn
    | some sh =>
        refine ⟨sh, rfl, fun e he => ?_⟩
        obtain ⟨r, hr, hle⟩ := (node n sh hsh).1
        obtain ⟨r', hr', hle'⟩ := transferMonotone_all cfg f env sh e _ _ he hr
        exact ⟨r', hr', hle'.trans hle⟩
  · intro e he
    revert hcheck
    cases hc : check_entrypoints_aux cfg f tf env (before f.fn_entrypoint) with
    | none => intro h; cases h
    | some u => intro _; exact entryAntitone cfg f tf env e _ he hc

/-- Annotate and check one allocation; returns the problems found. -/
def checkAllocation (cfg : CompilerConfig) (context : AllocationContext) (source : RTL.function) :
    Except String (List String) := do
  let t ← allocateTrace cfg context source
  let types ← match RTLtyping.type_function cfg source with
    | .OK types => pure types
    | .Error _ => throw "ill-typed RTL"
  let (before, after) ← annotation t
  let get := fun (m : PTree.t eqs) n => (PTree.get n m).getD empty_eqs
  let problems := annotationProblems cfg source t.target types (get before) (get after)
  if problems.isEmpty != annotationOk cfg source t.target types (get before) (get after) then
    throw "annotationProblems and annotationOk disagree"
  return LivenessSound.predWFProblems t.initial ++
    ColoringSound.coloringProblems cfg t.function t.liveness t.coloring ++
    ColoringProper.premiseProblems cfg t.function t.liveness ++
    LivenessSound.livenessProblems t.initial t.initialLiveness ++
    LivenessSound.livenessProblems t.function t.liveness ++ problems

end CompCert4Lean.Allocator.Complete.BudgetAnnotation
