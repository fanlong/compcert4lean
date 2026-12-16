import CompCert4Lean.Allocator.Complete.Allocator
import CompCert4Lean.Allocator.Complete.ColorabilityProof

/-! Diagnostic only: measures unspillable register demand per allocation round.
It replays `allocationRounds` without changing allocation decisions. -/

namespace CompCert4Lean.Allocator.Complete.Demand

open Backend Backend.Locations Common.AST X86.Machregs

structure ClassStat where
  /-- pool size of the class for this context -/
  capacity : Nat := 0
  /-- max over instructions of unspillable nodes (plus fixed machine registers) used, defined or
  live across one instruction -/
  pointwise : Nat := 0
  pointwiseAt : String := ""
  /-- min over unspillable select-phase nodes of (pool size - registers blocked by colored
  neighbours); `none` if no unspillable node was colored -/
  minSlack : Option Nat := none
  minSlackAt : String := ""
  /-- max size of the merged range (number of coalesced members) of an unspillable representative -/
  maxMergedUnspillable : Nat := 0
  /-- unspillable representatives whose range also contains a non-unspillable original node -/
  unspillableWithSpillableMember : Nat := 0
  /-- size of the `capacity`-core of the unspillable/precolored subgraph -/
  core : Nat := 0
  /-- the same core for the initial (uncoalesced) graph -/
  initialCore : Nat := 0
  /-- `Colorability.selectBound` holds for the state handed to `assignColors` (all classes) -/
  selectBound : Bool := true
  /-- every spill/reload temporary in the graph has an unspillable range representative -/
  freshUnspillable : Bool := true
  /-- every spill-branch choice of `colorWorklists` was spillable (all classes) -/
  spillPicksSpillable : Bool := true
  /-- where the first unspillable spill choice happened -/
  spillPickAt : String := ""
  deriving Inhabited

structure RoundStat where
  round : Nat
  classes : Array ClassStat
  outcome : String
  deriving Inhabited

def classOfNode (function : XFunction) (graph : Interference) (index : Nat) : Nat :=
  match (variableInfo function index).fixed with
  | some (.R register) => machineClass register
  | some (.S ..) => 2
  | none => if (graph.costs[index]?.getD {}).stackOnly then 2
      else registerClass (variableInfo function index).type

def instructionNodes : XInstruction → List Nat
  | .parmove _ _ integerTemp floatTemp => [integerTemp, floatTemp]
  | .reload _ destination => [destination]
  | .spill source _ => [source]
  | instruction => requiresRegister instruction

def instructionText : XInstruction → String
  | .move .. => "move" | .reload .. => "reload" | .spill .. => "spill"
  | .parmove sources .. => s!"parmove/{sources.length}"
  | .op _ arguments _ => s!"op/{arguments.length}"
  | .load _ _ arguments _ => s!"load/{arguments.length}"
  | .store _ _ arguments _ => s!"store/{arguments.length}"
  | .call .. => "call" | .tailcall .. => "tailcall"
  | .builtin external arguments _ =>
      let kind := match external with
        | .EF_inline_asm .. => "inline_asm" | .EF_memcpy .. => "memcpy"
        | .EF_vstore .. => "vstore" | .EF_vload .. => "vload" | .EF_builtin .. => "builtin"
        | .EF_annot_val .. => "annot_val" | _ => "other"
      s!"builtin:{kind}/{(params_of_builtin_args arguments).length}"
  | .cond _ arguments _ _ => s!"cond/{arguments.length}"
  | .jumptable .. => "jumptable" | .ret .. => "ret" | .branch .. => "branch"

def bump (stats : Array ClassStat) (classId : Nat) (f : ClassStat → ClassStat) : Array ClassStat :=
  if classId < stats.size then stats.modify classId f else stats

/-- Pointwise demand: unspillable nodes and fixed machine registers that are used, defined or live
across an instruction, counted per class. -/
def pointwise (function : XFunction) (liveness : Liveness) (graph : Interference)
    (stats : Array ClassStat) (round : Nat) : Array ClassStat := Id.run do
  let mut stats := stats
  for index in [:function.blocks.size] do
    if let some block := function.blocks[index]? then
      let mut live := liveness.after[index]?.getD {}
      let mut position := block.instructions.length
      for instruction in block.instructions.reverse do
        position := position - 1
        let before := liveBefore function instruction live
        let mut nodes : IndexSet := {}
        for node in instructionNodes instruction ++ live.toList do
          let unspillable := (graph.costs[node]?.getD {}).unspillable
          let fixedRegister := match (variableInfo function node).fixed with
            | some (.R _) => true | _ => false
          if unspillable || fixedRegister then nodes := nodes.insert node
        for classId in [0, 1] do
          let count := nodes.toList.countP fun node => classOfNode function graph node == classId
          stats := bump stats classId fun stat =>
            if count > stat.pointwise then
              { stat with pointwise := count,
                          pointwiseAt := s!"round {round} block {index} #{position} {instructionText instruction}" }
            else stat
        live := before
  return stats

/-- Size of the `capacity`-core of the subgraph induced on unspillable representatives together with
precolored unreserved machine registers of the class (the nodes `countsNeighbor` counts). -/
def core (context : AllocationContext) (function : XFunction) (state : ColoringState) (classId capacity : Nat) : Nat := Id.run do
  let graph := state.graph
  let mut members : IndexSet := {}
  for index in [:function.variables.size] do
    if rangeRoot state.parents index == index && graph.present.contains index &&
        classOfNode function graph index == classId then
      let unspillable := (graph.costs[index]?.getD {}).unspillable
      let fixedRegister := match (variableInfo function index).fixed with
        | some (.R register) => !context.reserved.any (regEqual register) | _ => false
      if unspillable || fixedRegister then members := members.insert index
  let mut changed := true
  let mut guard := members.size + 1
  while changed && guard > 0 do
    changed := false
    guard := guard - 1
    for index in members.toList do
      if (variableInfo function index).fixed.isNone then
        let neighbors := (graph.adjacency[index]?.getD {}).toList.filter members.contains
        if neighbors.length < capacity then
          members := members.erase index
          changed := true
  return (members.toList.filter fun index => (variableInfo function index).fixed.isNone).length

/-- Replays `assignColors`, recording slack for unspillable nodes. Returns the same coloring. -/
def selectSlack (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (original : Nat) (stats : Array ClassStat) (round : Nat) : Array ClassStat := Id.run do
  let mut stats := stats
  let slotTypes := classTypes function state.parents
  let mut colors := function.variables.map Variable.fixed
  let mut starts : Array Nat := #[0, 0]
  let mut members : Array Nat := Array.replicate function.variables.size 0
  let mut mixed : Array Bool := Array.replicate function.variables.size false
  for index in [:function.variables.size] do
    let root := rangeRoot state.parents index
    members := members.modify root (· + 1)
    if index < original && (variableInfo function index).fixed.isNone &&
        !(state.graph.costs[index]?.getD {}).unspillable then
      mixed := mixed.set! root true
  for index in state.stack do
    let conflicts := (state.graph.adjacency[index]?.getD {}).toList.filterMap fun neighbor =>
      (colors[rangeRoot state.parents neighbor]?).join
    let availableLocation := fun location => conflicts.all (locDisjoint location)
    let classId := nodeClass function state.graph index
    let preferred := if classId == 2 then [] else preferredRegisters context classId
    let start := starts[classId]?.getD 0
    let pool := preferred.drop start ++ preferred.take start ++
      (if classId == 2 then [] else remainingRegisters context classId)
    let unspillable := (state.graph.costs[index]?.getD {}).unspillable
    if unspillable && classId < 2 then
      let free := pool.countP fun register => availableLocation (.R register)
      let merged := members[index]?.getD 1
      let isMixed := mixed[index]?.getD false
      stats := bump stats classId fun stat =>
        let stat := if merged > stat.maxMergedUnspillable then { stat with maxMergedUnspillable := merged } else stat
        let stat := if isMixed then { stat with unspillableWithSpillableMember := stat.unspillableWithSpillableMember + 1 } else stat
        match stat.minSlack with
        | some slack => if free < slack then
              { stat with minSlack := some free, minSlackAt := s!"round {round} node {index} merged {merged}" }
            else stat
        | none => { stat with minSlack := some free, minSlackAt := s!"round {round} node {index} merged {merged}" }
    let found := pool.find? (fun register => availableLocation (.R register))
    if let some register := found then
      if preferred.any (regEqual register) then
        starts := starts.set! classId ((start + 1) % preferred.length)
    let location : Option loc := match found with
      | some register => some (.R register)
      | none =>
          if unspillable then none else
          let reused := (state.graph.preferences[index]?.getD {}).toList.findSome? fun neighbor =>
            match (colors[rangeRoot state.parents neighbor]?).join with
            | some (.S .Local offset type) =>
                let ownType := classSlotType slotTypes function index
                let location := loc.S .Local offset ownType
                if slotWords ownType <= slotWords type &&
                    (Foundation.Numbers.Rocq.Coq.intOfZ offset).toNat % slotAlignment ownType == 0 &&
                    availableLocation location then some location else none
            | _ => none
          some (reused.getD (lowestSlot conflicts (classSlotType slotTypes function index)))
    colors := colors.set! index location
  return stats

/-- Replays `colorWorklists` (same branch order), reporting the first spill-branch choice that
is unspillable, with the number of active nodes and the choice's degree and capacity. -/
def spillPicks (context : AllocationContext) (function : XFunction) :
    Nat → ColoringState → Option String
  | 0, _ => some "fuel exhausted"
  | fuel + 1, state =>
    match state.simplify.min? with
    | some index => spillPicks context function fuel (removeNode context function index state)
    | none =>
    match state.workMoves.min? with
    | some move => spillPicks context function fuel (coalesceMove context function move state)
    | none =>
    match state.freeze.min? with
    | some index => spillPicks context function fuel (freezeMoves context function index state)
    | none =>
    match state.spill.min? with
    | some first =>
        let index := state.spill.foldl (fun best candidate =>
          if cheaperSpill context function state candidate best then candidate else best) first
        if (state.graph.costs[index]?.getD {}).unspillable then
          some s!"node {index} active {state.active.size} spill {state.spill.size} degree {degree context function state index} capacity {nodeCapacity context function state index}"
        else
          spillPicks context function fuel
            (removeNode context function index (freezeMoves context function index state))
    | none => none

def roundStats (configuration : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (liveness : Liveness) (original round : Nat) :
    Except String (Array ClassStat) := do
  let graph := buildInterference configuration function liveness
  let initial := initialColoring context function graph
  let state := colorWorklists context function initial (initialColoring_work context function graph)
  let capacities := [0, 1].toArray.map fun classId => (registerPool context classId).length
  let mut stats := capacities.map fun capacity => ({ capacity } : ClassStat)
  stats := pointwise function liveness graph stats round
  stats := selectSlack context function state original stats round
  let selectOk := Colorability.selectBound context function state
  let pick := spillPicks context function
    (64 * (function.variables.size + initial.moves.size + 16) * (initial.moves.size + 1)) initial
  let fresh := (List.range' original (function.variables.size - original)).all fun index =>
    !state.graph.present.contains index ||
      (state.graph.costs[rangeRoot state.parents index]?.getD {}).unspillable
  for classId in [0, 1] do
    let size := core context function state classId (capacities[classId]?.getD 0)
    let initialSize := core context function initial classId (capacities[classId]?.getD 0)
    stats := bump stats classId fun stat =>
      { stat with core := size, initialCore := initialSize, selectBound := selectOk, freshUnspillable := fresh, spillPicksSpillable := pick.isNone, spillPickAt := pick.getD "" }
  return stats

/-- Replays `allocationRounds`, with the same progress test and measure. -/
def rounds (configuration : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (round : Nat) (spilled : IndexSet) (acc : Array RoundStat) :
    Array RoundStat :=
      let step : Except String (Array ClassStat × Option IndexSet) := do
        let (function, _) ← if round == 0 then pure (original, 0) else insertSpills original spilled round
        let liveness ← analyzeLiveness function
        let stats ← roundStats configuration context function liveness original.variables.size round
        match findColoring configuration context function liveness with
        | .error message => return (stats.push { pointwiseAt := s!"error: {message}" }, none)
        | .ok coloring =>
            let needed ← neededSpills function coloring
            if needed.isEmpty then return (stats, none)
            if needed.toList.any (fun index => index >= original.variables.size) then
              return (stats.push { pointwiseAt := "error: spill temporary could not be allocated" }, none)
            return (stats, some (setUnion spilled needed))
      match step with
      | .error message => acc.push { round, classes := #[], outcome := s!"error: {message}" }
      | .ok (stats, next) =>
          let (classes, outcome) := if stats.size > 2 then (stats.extract 0 2, (stats[2]!).pointwiseAt)
            else (stats, if next.isSome then "spill" else "done")
          let acc := acc.push { round, classes, outcome }
          match next with
          | some next =>
              if outcome == "spill" then
                if h : spilled.size < next.size ∧ next.size ≤ original.variables.size then
                  rounds configuration context original (round + 1) next acc
                else acc.push { round := round + 1, classes := #[], outcome := s!"error: {noProgressError}" }
              else acc
          | none => acc
termination_by original.variables.size - spilled.size
decreasing_by omega

def measure (configuration : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) : Except String (Array RoundStat) := do
  let types ← match RTLtyping.type_function configuration source with
    | .OK types => pure types
    | .Error _ => throw "ill-typed RTL"
  let initial ← buildXTL configuration source types
  let liveness ← analyzeLiveness initial
  let (original, _) := eliminateDeadCode initial liveness
  return rounds configuration context original 0 {} #[]

def classJson (stat : ClassStat) : Lean.Json :=
  .mkObj [("capacity", Lean.toJson stat.capacity), ("pointwise", Lean.toJson stat.pointwise),
    ("pointwiseAt", .str stat.pointwiseAt),
    ("minSlack", match stat.minSlack with | some value => Lean.toJson value | none => .null),
    ("minSlackAt", .str stat.minSlackAt),
    ("maxMergedUnspillable", Lean.toJson stat.maxMergedUnspillable),
    ("unspillableWithSpillableMember", Lean.toJson stat.unspillableWithSpillableMember),
    ("core", Lean.toJson stat.core), ("initialCore", Lean.toJson stat.initialCore), ("selectBound", Lean.toJson stat.selectBound),
    ("freshUnspillable", Lean.toJson stat.freshUnspillable),
    ("spillPicksSpillable", Lean.toJson stat.spillPicksSpillable),
    ("spillPickAt", Lean.toJson stat.spillPickAt)]

def roundJson (stat : RoundStat) : Lean.Json :=
  .mkObj [("round", Lean.toJson stat.round), ("outcome", .str stat.outcome),
    ("classes", .arr (stat.classes.map classJson))]

end CompCert4Lean.Allocator.Complete.Demand
