import CompCert4Lean.Allocator.Complete.Analyses
import CompCert4Lean.Allocator.IndexSetCache

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend.Locations X86.Machregs Foundation.Numbers.Rocq.Coq

structure ColoringState where
  graph : Interference
  parents : Array Nat
  active : IndexSet
  activeCache : IndexSetCache active := IndexSetCache.empty active
  simplify : IndexSet := {}
  freeze : IndexSet := {}
  spill : IndexSet := {}
  moves : Array (Nat × Nat) := #[]
  nodeMoves : Array IndexSet
  workMoves : IndexSet := {}
  activeMoves : IndexSet := {}
  stack : List Nat := []
  coalesced : Nat := 0
  degrees : Array Nat := #[]

@[inline] def nodeClass (function : XFunction) (graph : Interference) (index : Nat) : Nat :=
  match (variableInfo function index).fixed with
  | some (.R register) => machineClass register
  | _ => if (graph.costs[index]?.getD {}).stackOnly then 2
      else registerClass (variableInfo function index).type

def nodeCapacity (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (index : Nat) : Nat :=
  let classId := nodeClass function state.graph index
  if classId == 2 then 0 else
  if context.reserved.isEmpty then
    if classId == 0 then integerPreferred.length + integerRemaining.length else floatRegisters.length
  else
    let allowed := fun register => !context.reserved.any (regEqual register)
    if classId == 0 then integerPreferred.countP allowed + integerRemaining.countP allowed
    else floatRegisters.countP allowed

@[inline] def precolored (function : XFunction) (index : Nat) : Bool :=
  (variableInfo function index).fixed.isSome

@[inline] def registerNode (function : XFunction) (index : Nat) : Bool :=
  match (variableInfo function index).fixed with
  | some (.S ..) => false
  | _ => true

@[inline] def countsNeighbor (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (classId other : Nat) : Bool :=
  let info := variableInfo function other
  match info.fixed with
  -- A reserved register never holds a coloured node, so it takes no capacity.
  | some (.R register) => machineClass register == classId && !context.reserved.any (regEqual register)
  | some (.S ..) => false
  | none => IndexSetCache.contains state.active state.activeCache other &&
      (if (state.graph.costs[other]?.getD {}).stackOnly then 2
       else registerClass info.type) == classId

def adjacent (context : AllocationContext) (function : XFunction) (state : ColoringState) (index : Nat) : IndexSet :=
  let classId := nodeClass function state.graph index
  (state.graph.adjacency[index]?.getD {}).foldl (fun result other =>
    if countsNeighbor context function state classId other
    then result.insert other else result) {}

def uncachedDegree (context : AllocationContext) (function : XFunction) (state : ColoringState) (index : Nat) : Nat :=
  let classId := nodeClass function state.graph index
  (state.graph.adjacency[index]?.getD {}).foldl (fun count other =>
    if countsNeighbor context function state classId other
    then count + 1 else count) 0

def degree (context : AllocationContext) (function : XFunction) (state : ColoringState) (index : Nat) : Nat :=
  match state.degrees[index]? with
  | some value => value
  | none => uncachedDegree context function state index

def refreshDegrees (context : AllocationContext) (function : XFunction) (indices : IndexSet) (state : ColoringState) : ColoringState :=
  let updates := indices.toList.map (fun index => (index, uncachedDegree context function state index))
  let degrees := updates.foldl (fun degrees (index, value) => degrees.set! index value) state.degrees
  { state with degrees }

def pendingMoves (state : ColoringState) (index : Nat) : IndexSet :=
  (state.nodeMoves[index]?.getD {}).foldl (fun result move =>
    if state.workMoves.contains move || state.activeMoves.contains move then result.insert move else result) {}

def hasPendingMoves (state : ColoringState) (index : Nat) : Bool :=
  (state.nodeMoves[index]?.getD {}).any fun move =>
    state.workMoves.contains move || state.activeMoves.contains move

def classify (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) : ColoringState :=
  if !IndexSetCache.contains state.active state.activeCache index then
    { state with
      simplify := state.simplify.erase index
      freeze := state.freeze.erase index, spill := state.spill.erase index }
  else if degree context function state index >= nodeCapacity context function state index then
    { state with
      simplify := state.simplify.erase index
      freeze := state.freeze.erase index, spill := state.spill.insert index }
  else if hasPendingMoves state index then
    { state with
      simplify := state.simplify.erase index
      freeze := state.freeze.insert index, spill := state.spill.erase index }
  else
    { state with
      simplify := state.simplify.insert index
      freeze := state.freeze.erase index, spill := state.spill.erase index }

def enableMoves (indices : IndexSet) (state : ColoringState) : ColoringState :=
  if state.activeMoves.isEmpty then state else
  indices.foldl (fun state index =>
    let moves := state.nodeMoves[index]?.getD {}
    if state.activeMoves.size < moves.size then
      state.activeMoves.foldl (fun state move =>
        if moves.contains move then
          { state with activeMoves := state.activeMoves.erase move, workMoves := state.workMoves.insert move }
        else state) state
    else
      moves.foldl (fun state move =>
        if state.activeMoves.contains move then
          { state with activeMoves := state.activeMoves.erase move, workMoves := state.workMoves.insert move }
        else state) state) state

def refreshNodes (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) : ColoringState :=
  indices.foldl (fun state index => classify context function index state) state

def removeNode (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) : ColoringState :=
  let neighbors := adjacent context function state index
  let state := { state with
    active := state.active.erase index
    activeCache := IndexSetCache.erase state.active state.activeCache index
    stack := index :: state.stack }
  let degrees := neighbors.foldl (fun degrees neighbor =>
    degrees.set! neighbor ((degrees[neighbor]?.getD 0) - 1)) state.degrees
  let state := { state with degrees }
  let state := enableMoves (neighbors.insert index) state
  refreshNodes context function (neighbors.insert index) state

def freezeMove (acc : ColoringState × IndexSet) (move : Nat) : ColoringState × IndexSet :=
  let state := acc.1
  let affected := match state.moves[move]? with
    | some (source, destination) =>
        (acc.2.insert (rangeRoot state.parents source)).insert (rangeRoot state.parents destination)
    | none => acc.2
  ({ state with workMoves := state.workMoves.erase move, activeMoves := state.activeMoves.erase move },
    affected)

def freezeMoves (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) : ColoringState :=
  let result := (pendingMoves state index).toList.foldl freezeMove (state, {index})
  refreshNodes context function result.2 result.1

def briggs (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool := Id.run do
  let capacity := nodeCapacity context function state left
  if capacity == 0 then return false
  let leftClass := nodeClass function state.graph left
  let rightClass := nodeClass function state.graph right
  let leftNeighbors := state.graph.adjacency[left]?.getD {}
  let rightNeighbors := state.graph.adjacency[right]?.getD {}
  let mut high := 0
  for neighbor in leftNeighbors do
    let neighborDegree := degree context function state neighbor
    if (neighborDegree > capacity || precolored function neighbor ||
        (neighborDegree == capacity &&
          !(rightNeighbors.contains neighbor && countsNeighbor context function state rightClass neighbor))) &&
        countsNeighbor context function state leftClass neighbor then
      high := high + 1
      if high >= capacity then return false
  for neighbor in rightNeighbors do
    if (degree context function state neighbor >= capacity || precolored function neighbor) &&
        countsNeighbor context function state rightClass neighbor &&
        !(leftNeighbors.contains neighbor && countsNeighbor context function state leftClass neighbor) then
      high := high + 1
      if high >= capacity then return false
  return true

def george (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool :=
  let classId := nodeClass function state.graph right
  let capacity := nodeCapacity context function state left
  let leftFixed := precolored function left
  let neighbors := state.graph.adjacency[left]?.getD {}
  (state.graph.adjacency[right]?.getD {}).all fun neighbor =>
    !countsNeighbor context function state classId neighbor ||
      (if precolored function neighbor then leftFixed || neighbors.contains neighbor
       else degree context function state neighbor < capacity || neighbors.contains neighbor)

def canCoalesce (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool :=
  if precolored function left then george context function state left right
  else
    let leftCost := state.graph.costs[left]?.getD {}
    let rightCost := state.graph.costs[right]?.getD {}
    -- Never merge an unspillable range with another non-precolored node: each unspillable range
    -- stays a single spill/reload/parmove temporary, so its register demand stays bounded.
    !leftCost.unspillable && !rightCost.unspillable &&
      (briggs context function state left right ||
        (rightCost.accesses <= 3 && george context function state left right) ||
        (leftCost.accesses <= 3 && george context function state right left))

def combineGraph (left right : Nat) (graph : Interference) : Interference := Id.run do
  let neighbors := graph.adjacency[right]?.getD {}
  let mut graph := graph
  for neighbor in neighbors.toList do
    graph := { graph with adjacency := graph.adjacency.modify neighbor (·.erase right) }
    if neighbor != left then graph := graphEdge left neighbor graph
  for neighbor in (graph.preferences[right]?.getD {}).toList do
    graph := { graph with preferences := graph.preferences.modify neighbor (·.erase right) }
    if neighbor != left then graph := graphPreference left neighbor graph
  let leftCost := graph.costs[left]?.getD {}
  let rightCost := graph.costs[right]?.getD {}
  return { graph with costs := graph.costs.set! left {
    amount := leftCost.amount + rightCost.amount
    accesses := leftCost.accesses + rightCost.accesses
    unspillable := leftCost.unspillable || rightCost.unspillable
    stackOnly := leftCost.stackOnly || rightCost.stackOnly } }

def combineNodes (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) : ColoringState :=
  let neighbors := state.graph.adjacency[right]?.getD {}
  let previousCounts := neighbors.foldl (fun counts neighbor =>
    if neighbor == left || neighbor == right then counts else
      let oldClass := nodeClass function state.graph neighbor
      let removedRight := if countsNeighbor context function state oldClass right then 1 else 0
      let removedLeft := if (state.graph.adjacency[neighbor]?.getD {}).contains left &&
          countsNeighbor context function state oldClass left then 1 else 0
      counts.push (neighbor, degree context function state neighbor - removedRight - removedLeft)) #[]
  -- Detach the graph before updating it so its arrays stay uniquely referenced.
  let graph := state.graph
  let state := { state with graph := { adjacency := #[], preferences := #[], costs := #[] } }
  let graph := combineGraph left right graph
  let combinedMoves := setUnion (state.nodeMoves[left]?.getD {}) (state.nodeMoves[right]?.getD {})
  let state := { state with
    graph
    parents := state.parents.set! right left
    active := state.active.erase right
    activeCache := IndexSetCache.erase state.active state.activeCache right
    nodeMoves := state.nodeMoves.set! left combinedMoves
    coalesced := state.coalesced + 1 }
  let state := enableMoves (neighbors.insert left) state
  let affected := (neighbors.insert left).insert right
  let updates := previousCounts.map fun (neighbor, count) =>
    let newClass := nodeClass function state.graph neighbor
    let addedLeft := if countsNeighbor context function state newClass left then 1 else 0
    (neighbor, count + addedLeft)
  let degrees := updates.foldl (fun degrees (neighbor, value) => degrees.set! neighbor value) state.degrees
  let state := { state with degrees }
  let state := refreshDegrees context function (setOfList [left, right]) state
  refreshNodes context function affected state

def coalesceMove (context : AllocationContext) (function : XFunction)
    (move : Nat) (state : ColoringState) : ColoringState :=
  let state := { state with workMoves := state.workMoves.erase move }
  let (source, destination) := state.moves[move]?.getD (0, 0)
  let source := rangeRoot state.parents source
  let destination := rangeRoot state.parents destination
  let (left, right) := if precolored function destination then (destination, source) else (source, destination)
  if left == right || precolored function right ||
      (state.graph.adjacency[left]?.getD {}).contains right then
    refreshNodes context function (setOfList [left, right]) state
  else if canCoalesce context function state left right then
    combineNodes context function left right state
  else { state with activeMoves := state.activeMoves.insert move }

def cheaperSpill (context : AllocationContext) (function : XFunction) (state : ColoringState) (left right : Nat) : Bool :=
  let leftCost := state.graph.costs[left]?.getD {}
  let rightCost := state.graph.costs[right]?.getD {}
  if leftCost.unspillable != rightCost.unspillable then !leftCost.unspillable
  else
    let leftDegree := max 1 (degree context function state left)
    let rightDegree := max 1 (degree context function state right)
    leftCost.amount * rightDegree * rightDegree < rightCost.amount * leftDegree * leftDegree

end CompCert4Lean.Allocator.Complete

namespace CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete
open CompCert4Lean.Backend.Locations

@[inline] def neighborAllowed (context : AllocationContext) (function : XFunction) (state : ColoringState)
    (classId capacity : Nat) (leftFixed : Bool) (neighbors : IndexSet) (neighbor : Nat) : Bool :=
  let info := variableInfo function neighbor
  match info.fixed with
  | some (.R register) =>
      !(machineClass register == classId && !context.reserved.any (regEqual register)) ||
        (leftFixed || neighbors.contains neighbor)
  | some (.S ..) => true
  | none =>
      !(IndexSetCache.contains state.active state.activeCache neighbor &&
        (if (state.graph.costs[neighbor]?.getD {}).stackOnly then 2
         else registerClass info.type) == classId) ||
        (degree context function state neighbor < capacity || neighbors.contains neighbor)

theorem neighborAllowed_eq (function : XFunction) (state : ColoringState)
    (classId capacity : Nat) (leftFixed : Bool) (neighbors : IndexSet) (neighbor : Nat) :
    neighborAllowed context function state classId capacity leftFixed neighbors neighbor =
      (!countsNeighbor context function state classId neighbor ||
        (if precolored function neighbor then leftFixed || neighbors.contains neighbor
         else degree context function state neighbor < capacity || neighbors.contains neighbor)) := by
  cases fixed : (variableInfo function neighbor).fixed with
  | none => simp [neighborAllowed, countsNeighbor, precolored, fixed]
  | some location =>
      cases location <;> simp [neighborAllowed, countsNeighbor, precolored, fixed]

def georgeOnce (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool :=
  let classId := nodeClass function state.graph right
  let capacity := nodeCapacity context function state left
  let leftFixed := precolored function left
  let neighbors := state.graph.adjacency[left]?.getD {}
  (state.graph.adjacency[right]?.getD {}).all
    (neighborAllowed context function state classId capacity leftFixed neighbors)

theorem georgeOnce_eq (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) :
    georgeOnce context function state left right = george context function state left right := by
  simp only [georgeOnce, george]
  congr 1
  funext neighbor
  exact neighborAllowed_eq function state _ _ _ _ neighbor


end CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup

namespace CompCert4Lean.Allocator.Complete.CompilerOptimization.BoundedTreeCount

open Std.DTreeMap.Internal
open Std.DTreeMap.Internal.Impl

universe keyLevel valueLevel

@[specialize] def countRaw {Key : Type keyLevel} {Value : Key → Type valueLevel}
    (predicate : (key : Key) → Value key → Bool) (limit initial : Nat)
    (values : @& Impl Key Value) : Nat :=
  match values with
  | .leaf => initial
  | .inner _ key value left right =>
      let leftCount := countRaw predicate limit initial left
      if leftCount >= limit then leftCount else
      let updated := if predicate key value then leftCount + 1 else leftCount
      if updated >= limit then updated else countRaw predicate limit updated right

def countStep {Key : Type keyLevel} {Value : Key → Type valueLevel}
    (predicate : (key : Key) → Value key → Bool) (limit : Nat)
    (key : Key) (value : Value key) (state : Option Bool × Nat) :
    Id (ForInStep (Option Bool × Nat)) :=
  if predicate key value then
    let updated := state.2 + 1
    if updated >= limit then .done (some false, updated) else .yield (none, updated)
  else .yield (none, state.2)

def outcome (limit count : Nat) : ForInStep (Option Bool × Nat) :=
  if count >= limit then .done (some false, count) else .yield (none, count)

theorem countRaw_loop {Key : Type keyLevel} {Value : Key → Type valueLevel}
    (predicate : (key : Key) → Value key → Bool) (limit initial : Nat)
    (values : Impl Key Value) (valid : initial < limit) :
    values.forInStep (countStep predicate limit) (none, initial) =
      outcome limit (countRaw predicate limit initial values) := by
  induction values generalizing initial with
  | leaf => simp [Impl.forInStep, countRaw, outcome, Nat.not_le.mpr valid, pure]
  | inner size key value left right leftHypothesis rightHypothesis =>
      simp only [Impl.forInStep, leftHypothesis initial valid, bind, pure]
      by_cases leftFull : countRaw predicate limit initial left >= limit
      · simp [outcome, leftFull, countRaw]
      · have leftValid : countRaw predicate limit initial left < limit := Nat.lt_of_not_ge leftFull
        cases rootResult : predicate key value with
        | false =>
            simpa [outcome, countStep, rootResult, leftFull, countRaw, bind, pure] using
              rightHypothesis (countRaw predicate limit initial left) leftValid
        | true =>
            by_cases rootFull : countRaw predicate limit initial left + 1 >= limit
            · simp [outcome, countStep, rootResult, leftFull, rootFull, countRaw, bind, pure]
            · have rootValid : countRaw predicate limit initial left + 1 < limit :=
                Nat.lt_of_not_ge rootFull
              simpa [outcome, countStep, rootResult, leftFull, rootFull, countRaw, bind, pure] using
                rightHypothesis (countRaw predicate limit initial left + 1) rootValid

theorem countRaw_forIn {Key : Type keyLevel} {Value : Key → Type valueLevel}
    (predicate : (key : Key) → Value key → Bool) (limit initial : Nat)
    (values : Impl Key Value) (valid : initial < limit) :
    values.forIn (m := Id)
      (fun key value (state : Option Bool × Nat) =>
        if predicate key value then
          if state.2 + 1 >= limit then .done (some false, state.2 + 1)
          else .yield (none, state.2 + 1)
        else .yield (none, state.2)) (none, initial) =
      if countRaw predicate limit initial values >= limit
      then (some false, countRaw predicate limit initial values)
      else (none, countRaw predicate limit initial values) := by
  change values.forIn (countStep predicate limit) (none, initial) = _
  simp only [Impl.forIn, countRaw_loop predicate limit initial values valid, outcome, bind, pure]
  by_cases full : countRaw predicate limit initial values >= limit <;> simp [full]

open CompCert4Lean.Allocator CompCert4Lean.Allocator.Complete

@[inline] def countSet (predicate : Nat → Bool) (limit initial : Nat) (values : IndexSet) : Nat :=
  countRaw (fun key _ => predicate key) limit initial values.inner.inner.inner

def briggsCount (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool :=
  let capacity := nodeCapacity context function state left
  if capacity == 0 then false else
  let leftClass := nodeClass function state.graph left
  let rightClass := nodeClass function state.graph right
  let leftNeighbors := state.graph.adjacency[left]?.getD {}
  let rightNeighbors := state.graph.adjacency[right]?.getD {}
  let leftPredicate := fun neighbor =>
    let neighborDegree := degree context function state neighbor
    (neighborDegree > capacity || precolored function neighbor ||
      (neighborDegree == capacity &&
        !(rightNeighbors.contains neighbor && countsNeighbor context function state rightClass neighbor))) &&
      countsNeighbor context function state leftClass neighbor
  let high := countSet leftPredicate capacity 0 leftNeighbors
  if high >= capacity then false else
  let rightPredicate := fun neighbor =>
    (degree context function state neighbor >= capacity || precolored function neighbor) &&
      countsNeighbor context function state rightClass neighbor &&
      !(leftNeighbors.contains neighbor && countsNeighbor context function state leftClass neighbor)
  countSet rightPredicate capacity high rightNeighbors < capacity

theorem briggsCount_eq (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) :
    briggsCount context function state left right = briggs context function state left right := by
  simp only [briggsCount, briggs]
  generalize capacityEq : nodeCapacity context function state left = capacity
  cases capacity with
  | zero => rfl
  | succ capacity =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, Bool.false_eq_true, if_false,
        ForIn.forIn, Std.TreeSet.forIn, Std.TreeMap.forIn, Std.DTreeMap.forIn, pure]
      rw [countRaw_forIn _ _ _ _ (Nat.succ_pos capacity)]
      simp only [countSet, bind, Id.run]
      split
      · rename_i full
        simp_all
      · rename_i notFull
        rw [countRaw_forIn _ _ _ _ (Nat.lt_of_not_ge notFull)]
        simp_all [apply_ite] <;> split <;> simp_all <;> omega

def canCoalesceCount (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) : Bool :=
  if precolored function left then CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup.georgeOnce context function state left right
  else
    let leftCost := state.graph.costs[left]?.getD {}
    let rightCost := state.graph.costs[right]?.getD {}
    !leftCost.unspillable && !rightCost.unspillable &&
      (briggsCount context function state left right ||
        (rightCost.accesses <= 3 && CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup.georgeOnce context function state left right) ||
        (leftCost.accesses <= 3 && CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup.georgeOnce context function state right left))

theorem canCoalesceCount_eq (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (left right : Nat) :
    canCoalesceCount context function state left right =
      canCoalesce context function state left right := by
  simp only [canCoalesceCount, canCoalesce, briggsCount_eq,
    CompCert4Lean.Allocator.Complete.CompilerOptimization.GeorgeSingleLookup.georgeOnce_eq]

def coalesceMoveCount (context : AllocationContext) (function : XFunction)
    (move : Nat) (state : ColoringState) : ColoringState :=
  let state := { state with workMoves := state.workMoves.erase move }
  let (source, destination) := state.moves[move]?.getD (0, 0)
  let source := rangeRoot state.parents source
  let destination := rangeRoot state.parents destination
  let (left, right) := if precolored function destination then (destination, source) else (source, destination)
  if left == right || precolored function right ||
      (state.graph.adjacency[left]?.getD {}).contains right then
    refreshNodes context function (setOfList [left, right]) state
  else if canCoalesceCount context function state left right then
    combineNodes context function left right state
  else { state with activeMoves := state.activeMoves.insert move }

theorem coalesceMoveCount_eq (context : AllocationContext) (function : XFunction)
    (move : Nat) (state : ColoringState) :
    coalesceMoveCount context function move state = coalesceMove context function move state := by
  simp only [coalesceMoveCount, coalesceMove, canCoalesceCount_eq]

@[csimp] theorem briggsCount_csimp : briggs = briggsCount := by
  funext context function state left right
  exact (briggsCount_eq context function state left right).symm

@[csimp] theorem canCoalesceCount_csimp : canCoalesce = canCoalesceCount := by
  funext context function state left right
  exact (canCoalesceCount_eq context function state left right).symm

@[csimp] theorem coalesceMoveCount_csimp : coalesceMove = coalesceMoveCount := by
  funext context function move state
  exact (coalesceMoveCount_eq context function move state).symm

end CompCert4Lean.Allocator.Complete.CompilerOptimization.BoundedTreeCount

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend.Locations X86.Machregs Foundation.Numbers.Rocq.Coq

section ColoringTermination

theorem any_toList (set : IndexSet) (p : Nat → Bool) : set.any p = set.toList.any p := by
  have : set.any p = Id.run (do
      for a in set do
        if p a then return true
      return false) := rfl
  rw [this, Std.TreeSet.forIn_eq_forIn_toList]
  generalize set.toList = values
  induction values with
  | nil => rfl
  | cons head tail ih =>
      by_cases h : p head
      · simp [h]
      · simp [h]; exact ih

/-- A node on a worklist is still active. -/
def WorkAt (state : ColoringState) (index : Nat) : Prop :=
  (state.simplify.contains index || state.freeze.contains index ||
    state.spill.contains index) = true → state.active.contains index = true

def WorkInv (state : ColoringState) : Prop := ∀ index, WorkAt state index

theorem contains_erase_ne (set : IndexSet) {index query : Nat} (h : index ≠ query) :
    (set.erase index).contains query = set.contains query := by
  rw [Std.TreeSet.contains_erase]; simp [h]

theorem contains_insert_ne (set : IndexSet) {index query : Nat} (h : index ≠ query) :
    (set.insert index).contains query = set.contains query := by
  rw [Measures.contains_insert]; simp [h]

theorem classify_shape (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    ∃ simplify freeze spill, classify context function index state =
      { state with simplify, freeze, spill } := by
  unfold classify
  split
  · exact ⟨_, _, _, rfl⟩
  · split
    · exact ⟨_, _, _, rfl⟩
    · split <;> exact ⟨_, _, _, rfl⟩

theorem classify_self (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    WorkAt (classify context function index state) index := by
  unfold classify WorkAt
  rw [IndexSetCache.contains_eq]
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

theorem classify_other (context : AllocationContext) (function : XFunction)
    (index query : Nat) (state : ColoringState) (hne : index ≠ query)
    (hat : WorkAt state query) : WorkAt (classify context function index state) query := by
  unfold classify WorkAt at *
  split
  · simpa [contains_erase_ne _ hne] using hat
  · split
    · simpa [contains_erase_ne _ hne, contains_insert_ne _ hne] using hat
    · split <;> simpa [contains_erase_ne _ hne, contains_insert_ne _ hne] using hat

theorem refreshNodes_shape (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) :
    ∃ simplify freeze spill, refreshNodes context function indices state =
      { state with simplify, freeze, spill } := by
  unfold refreshNodes
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  generalize indices.toList = values
  suffices ∀ (current : ColoringState), (∃ simplify freeze spill,
      current = { state with simplify, freeze, spill }) →
      ∃ simplify freeze spill, values.foldl (fun state index => classify context function index state)
        current = { state with simplify, freeze, spill } from this state ⟨_, _, _, rfl⟩
  induction values with
  | nil => intro current h; exact h
  | cons head tail ih =>
      intro current ⟨a, b, c, h⟩
      apply ih
      obtain ⟨a', b', c', h'⟩ := classify_shape context function head current
      exact ⟨a', b', c', by simp only []; rw [h', h]⟩

theorem refreshNodes_work (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState)
    (houter : ∀ query, indices.contains query = false → WorkAt state query) :
    WorkInv (refreshNodes context function indices state) := by
  unfold refreshNodes
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hmem : ∀ query, query ∉ indices.toList → WorkAt state query := by
    intro query h
    apply houter
    rw [Bool.eq_false_iff]
    intro hc
    exact h (Std.TreeSet.mem_toList.mpr (Std.TreeSet.mem_iff_contains.mpr hc))
  clear houter
  generalize indices.toList = values at hmem
  induction values generalizing state with
  | nil => intro query; exact hmem query (by simp)
  | cons head tail ih =>
      apply ih
      intro query hq
      by_cases hh : head = query
      · subst hh; exact classify_self context function head state
      · exact classify_other context function head query state hh
          (hmem query (by simp [Ne.symm hh, hq]))


theorem size_pos_of_contains (set : IndexSet) {index : Nat} (h : set.contains index = true) :
    0 < set.size := by
  have := Std.TreeSet.isEmpty_eq_false_of_contains h
  rw [Std.TreeSet.isEmpty_eq_size_eq_zero] at this
  simp at this; omega

theorem size_erase_lt (set : IndexSet) {index : Nat} (h : set.contains index = true) :
    (set.erase index).size < set.size := by
  have := size_pos_of_contains set h
  rw [Std.TreeSet.size_erase]; simp only [h, ↓reduceIte]; omega

theorem refreshNodes_active (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) :
    (refreshNodes context function indices state).active = state.active := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices state; rw [h]

theorem refreshNodes_workMoves (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) :
    (refreshNodes context function indices state).workMoves = state.workMoves := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices state; rw [h]

theorem refreshNodes_activeMoves (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) :
    (refreshNodes context function indices state).activeMoves = state.activeMoves := by
  obtain ⟨_, _, _, h⟩ := refreshNodes_shape context function indices state; rw [h]

/-- `moveCount` is the number of moves still awaiting a decision. -/
def moveCount (state : ColoringState) : Nat := state.workMoves.size + state.activeMoves.size

/-- A state that differs from `state` only in its move worklists, with no more pending moves. -/
def MovesOnly (state result : ColoringState) : Prop :=
  ∃ workMoves activeMoves, result = { state with workMoves, activeMoves } ∧
    workMoves.size + activeMoves.size ≤ moveCount state

theorem MovesOnly.refl (state : ColoringState) : MovesOnly state state :=
  ⟨_, _, rfl, Nat.le_refl _⟩

theorem enable_le (state : ColoringState) (move : Nat)
    (h : state.activeMoves.contains move = true) :
    (state.workMoves.insert move).size + (state.activeMoves.erase move).size ≤ moveCount state := by
  have := size_erase_lt state.activeMoves h
  have := Std.TreeSet.size_insert_le (t := state.workMoves) (k := move)
  unfold moveCount; omega

theorem MovesOnly.enable {state current : ColoringState} (move : Nat)
    (hcur : MovesOnly state current) (h : current.activeMoves.contains move = true) :
    MovesOnly state
      { current with activeMoves := current.activeMoves.erase move, workMoves := current.workMoves.insert move } := by
  obtain ⟨w, a, rfl, hle⟩ := hcur
  refine ⟨_, _, rfl, ?_⟩
  have := enable_le { state with workMoves := w, activeMoves := a } move h
  simp only [moveCount] at this hle ⊢; omega

theorem enableMoves_spec (indices : IndexSet) (state : ColoringState) :
    MovesOnly state (enableMoves indices state) := by
  unfold enableMoves
  split
  · exact MovesOnly.refl state
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  generalize indices.toList = values
  suffices ∀ current, MovesOnly state current → MovesOnly state (values.foldl (fun state index =>
      let moves := state.nodeMoves[index]?.getD {}
      if state.activeMoves.size < moves.size then
        state.activeMoves.foldl (fun state move =>
          if moves.contains move then
            { state with activeMoves := state.activeMoves.erase move, workMoves := state.workMoves.insert move }
          else state) state
      else
        moves.foldl (fun state move =>
          if state.activeMoves.contains move then
            { state with activeMoves := state.activeMoves.erase move, workMoves := state.workMoves.insert move }
          else state) state) current) from this state (MovesOnly.refl state)
  induction values with
  | nil => intro current h; exact h
  | cons head tail ih =>
      intro current hcur
      apply ih
      dsimp only
      generalize current.nodeMoves[head]?.getD {} = moves
      split
      · rename_i hsize; clear hsize
        rw [Std.TreeSet.foldl_eq_foldl_toList]
        have hsub : ∀ move ∈ current.activeMoves.toList, current.activeMoves.contains move = true :=
          fun move hm => Std.TreeSet.mem_iff_contains.mp (Std.TreeSet.mem_toList.mp hm)
        have hnodup : current.activeMoves.toList.Nodup := by
          have := Std.TreeSet.distinct_toList (t := current.activeMoves)
          exact this.imp fun h e => h (by subst e; simp)
        generalize current.activeMoves.toList = list at hsub hnodup
        induction list generalizing current with
        | nil => exact hcur
        | cons move rest ihl =>
            simp only [List.foldl_cons]
            have hmove := hsub move (by simp)
            split
            · apply ihl
              · exact hcur.enable move hmove
              · intro other ho
                have hne : move ≠ other := fun e => (List.nodup_cons.mp hnodup).1 (e ▸ ho)
                simp only [contains_erase_ne _ hne]; exact hsub other (by simp [ho])
              · exact (List.nodup_cons.mp hnodup).2
            · exact ihl current hcur (fun other ho => hsub other (by simp [ho]))
                (List.nodup_cons.mp hnodup).2
      · rename_i hsize; clear hsize
        rw [Std.TreeSet.foldl_eq_foldl_toList]
        generalize moves.toList = list
        induction list generalizing current with
        | nil => exact hcur
        | cons move rest ihl =>
            simp only [List.foldl_cons]
            split
            · exact ihl _ (hcur.enable move (by assumption))
            · exact ihl _ hcur


theorem MovesOnly.active {state result : ColoringState} (h : MovesOnly state result) :
    result.active = state.active := by obtain ⟨_, _, rfl, _⟩ := h; rfl

theorem MovesOnly.freeze {state result : ColoringState} (h : MovesOnly state result) :
    result.freeze = state.freeze := by obtain ⟨_, _, rfl, _⟩ := h; rfl

theorem MovesOnly.le {state result : ColoringState} (h : MovesOnly state result) :
    moveCount result ≤ moveCount state := by obtain ⟨_, _, rfl, h⟩ := h; exact h

theorem MovesOnly.workAt {state result : ColoringState} (h : MovesOnly state result)
    (index : Nat) : WorkAt result index ↔ WorkAt state index := by
  obtain ⟨_, _, rfl, _⟩ := h; exact Iff.rfl

theorem refreshNodes_moveCount (context : AllocationContext) (function : XFunction)
    (indices : IndexSet) (state : ColoringState) :
    moveCount (refreshNodes context function indices state) = moveCount state := by
  simp only [moveCount, refreshNodes_workMoves, refreshNodes_activeMoves]

theorem not_contains_insert {set : IndexSet} {index query : Nat}
    (h : (set.insert index).contains query = false) : index ≠ query := by
  intro e; subst e; simp at h

theorem removeNode_active (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    (removeNode context function index state).active = state.active.erase index := by
  unfold removeNode
  simp only [refreshNodes_active]
  rw [(enableMoves_spec _ _).active]

theorem removeNode_moveCount (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    moveCount (removeNode context function index state) ≤ moveCount state := by
  unfold removeNode
  simp only [refreshNodes_moveCount]
  exact (enableMoves_spec _ _).le

theorem removeNode_work (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) (hinv : WorkInv state) :
    WorkInv (removeNode context function index state) := by
  unfold removeNode
  apply refreshNodes_work
  intro query hquery
  rw [(enableMoves_spec _ _).workAt]
  have hne := not_contains_insert hquery
  have := hinv query
  unfold WorkAt at this ⊢
  simpa [contains_erase_ne _ hne] using this


theorem refreshDegrees_workAt (function : XFunction) (indices : IndexSet) (state : ColoringState)
    (index : Nat) : WorkAt (refreshDegrees context function indices state) index ↔ WorkAt state index :=
  Iff.rfl

theorem combineNodes_active (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) :
    (combineNodes context function left right state).active = state.active.erase right := by
  unfold combineNodes
  simp only [refreshNodes_active]
  exact (enableMoves_spec _ _).active

theorem combineNodes_moveCount (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) :
    moveCount (combineNodes context function left right state) ≤ moveCount state := by
  unfold combineNodes
  simp only [refreshNodes_moveCount]
  exact (enableMoves_spec _ _).le

theorem combineNodes_work (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) (hinv : WorkInv state) :
    WorkInv (combineNodes context function left right state) := by
  unfold combineNodes
  apply refreshNodes_work
  intro query hquery
  rw [refreshDegrees_workAt]
  show WorkAt (enableMoves _ _) query
  rw [(enableMoves_spec _ _).workAt]
  have hne := not_contains_insert hquery
  have := hinv query
  unfold WorkAt at this ⊢
  simpa [contains_erase_ne _ hne] using this


theorem MovesOnly.trans {state middle result : ColoringState} (first : MovesOnly state middle)
    (second : MovesOnly middle result) : MovesOnly state result := by
  obtain ⟨w, a, rfl, h⟩ := first
  obtain ⟨w', a', rfl, h'⟩ := second
  exact ⟨w', a', rfl, by simp only [moveCount] at h h' ⊢; omega⟩

theorem freezeMove_spec (acc : ColoringState × IndexSet) (move : Nat) :
    MovesOnly acc.1 (freezeMove acc move).1 ∧
      ((acc.1.workMoves.contains move || acc.1.activeMoves.contains move) = true →
        moveCount (freezeMove acc move).1 < moveCount acc.1) := by
  have h1 := Std.TreeSet.size_erase_le (t := acc.1.workMoves) (k := move)
  have h2 := Std.TreeSet.size_erase_le (t := acc.1.activeMoves) (k := move)
  refine ⟨⟨_, _, rfl, by unfold moveCount; omega⟩, ?_⟩
  intro h
  simp only [freezeMove, moveCount]
  cases hw : acc.1.workMoves.contains move
  · simp only [hw, Bool.false_or] at h
    have := size_erase_lt _ h; omega
  · have := size_erase_lt _ hw; omega

theorem freezeFold_spec (moves : List Nat) (acc : ColoringState × IndexSet) :
    MovesOnly acc.1 (moves.foldl freezeMove acc).1 := by
  induction moves generalizing acc with
  | nil => exact MovesOnly.refl _
  | cons move rest ih => exact (freezeMove_spec acc move).1.trans (ih _)

theorem contains_foldl_filter (set init : IndexSet) (predicate : Nat → Bool) (query : Nat)
    (h : set.contains query = true) (hp : predicate query = true) :
    (set.foldl (fun result value => if predicate value then result.insert value else result)
      init).contains query = true := by
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hmem : query ∈ set.toList := Std.TreeSet.mem_toList.mpr (Std.TreeSet.mem_iff_contains.mpr h)
  generalize set.toList = values at hmem
  suffices ∀ (start : IndexSet), (query ∈ values ∨ start.contains query = true) →
      (values.foldl (fun result value => if predicate value then result.insert value else result)
        start).contains query = true from this init (Or.inl hmem)
  clear hmem
  induction values with
  | nil => intro start h; simpa using h
  | cons head tail ih =>
      intro start h
      apply ih
      simp only [List.mem_cons] at h
      rcases h with (rfl | h) | h
      · right; simp [hp]
      · left; exact h
      · right; dsimp only; split
        · simp [h]
        · exact h

theorem mem_foldl_filter (set init : IndexSet) (predicate : Nat → Bool) (query : Nat)
    (h : (set.foldl (fun result value => if predicate value then result.insert value else result)
      init).contains query = true) : init.contains query = true ∨ predicate query = true := by
  rw [Std.TreeSet.foldl_eq_foldl_toList] at h
  generalize set.toList = values at h
  induction values generalizing init with
  | nil => left; simpa using h
  | cons head tail ih =>
      rcases ih _ h with h | h
      · dsimp only at h
        split at h
        · rw [Measures.contains_insert] at h
          rcases Bool.or_eq_true_iff.mp h with h | h
          · right; simp at h; subst h; assumption
          · left; exact h
        · left; exact h
      · right; exact h

theorem pendingMoves_mem (state : ColoringState) (index move : Nat)
    (h : move ∈ (pendingMoves state index).toList) :
    (state.workMoves.contains move || state.activeMoves.contains move) = true := by
  have hc := Std.TreeSet.mem_iff_contains.mp (Std.TreeSet.mem_toList.mp h)
  unfold pendingMoves at hc
  rcases mem_foldl_filter _ _ _ _ hc with h | h
  · simp at h
  · exact h

theorem hasPendingMoves_false (state : ColoringState) (index : Nat)
    (h : (pendingMoves state index).toList = []) : hasPendingMoves state index = false := by
  unfold hasPendingMoves
  rw [any_toList, Bool.eq_false_iff]
  intro hany
  obtain ⟨move, hmem, hp⟩ := List.any_eq_true.mp hany
  have hc := contains_foldl_filter _ {}
    (fun move => state.workMoves.contains move || state.activeMoves.contains move) _
    (Std.TreeSet.mem_iff_contains.mp (Std.TreeSet.mem_toList.mp hmem)) hp
  have : move ∈ (pendingMoves state index).toList :=
    Std.TreeSet.mem_toList.mpr (Std.TreeSet.mem_iff_contains.mpr hc)
  rw [h] at this; simp at this

theorem toList_singleton (index : Nat) : ({index} : IndexSet).toList = [index] := by
  have hlen : ({index} : IndexSet).toList.length = 1 := by
    rw [Std.TreeSet.length_toList, Std.TreeSet.singleton_eq_insert, Std.TreeSet.size_insert,
      Std.TreeSet.contains_emptyc, Std.TreeSet.size_emptyc]
    rfl
  have hmem : ∀ value ∈ ({index} : IndexSet).toList, value = index := by
    intro value hv
    have := Std.TreeSet.mem_iff_contains.mp (Std.TreeSet.mem_toList.mp hv)
    rw [Std.TreeSet.singleton_eq_insert, Measures.contains_insert] at this
    simp only [Std.TreeSet.contains_emptyc, Bool.or_false, beq_iff_eq] at this
    exact this.symm
  match hlist : ({index} : IndexSet).toList, hlen with
  | [value], _ => rw [hmem value (by rw [hlist]; simp)]

theorem foldl_select_mem (set : IndexSet) (better : Nat → Nat → Bool) (first : Nat)
    (hfirst : set.contains first = true) :
    set.contains (set.foldl (fun best candidate =>
      if better candidate best then candidate else best) first) = true := by
  rw [Std.TreeSet.foldl_eq_foldl_toList]
  have hall : ∀ value ∈ set.toList, set.contains value = true :=
    fun value hv => Std.TreeSet.mem_iff_contains.mp (Std.TreeSet.mem_toList.mp hv)
  generalize set.toList = values at hall
  induction values generalizing first with
  | nil => exact hfirst
  | cons head tail ih =>
      apply ih
      · dsimp only; split
        · exact hall head (by simp)
        · exact hfirst
      · intro value hv; exact hall value (by simp [hv])


/-- Active nodes, undecided moves, moves awaiting coalescing, and frozen candidates. -/
def coloringMeasure (state : ColoringState) : Nat × Nat × Nat × Nat :=
  (state.active.size, moveCount state, state.workMoves.size, state.freeze.size)

def Lex4 : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem lex4_first {a b : Nat × Nat × Nat × Nat} (h : a.1 < b.1) : Lex4 a b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only [Lex4, Prod.lex_def] at h ⊢; omega

theorem lex4_second {a b : Nat × Nat × Nat × Nat} (h1 : a.1 ≤ b.1) (h : a.2.1 < b.2.1) :
    Lex4 a b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only [Lex4, Prod.lex_def] at h1 h ⊢; omega

theorem lex4_third {a b : Nat × Nat × Nat × Nat} (h1 : a.1 ≤ b.1) (h2 : a.2.1 ≤ b.2.1)
    (h : a.2.2.1 < b.2.2.1) : Lex4 a b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only [Lex4, Prod.lex_def] at h1 h2 h ⊢; omega

theorem lex4_fourth {a b : Nat × Nat × Nat × Nat} (h1 : a.1 ≤ b.1) (h2 : a.2.1 ≤ b.2.1)
    (h3 : a.2.2.1 ≤ b.2.2.1) (h : a.2.2.2 < b.2.2.2) : Lex4 a b := by
  obtain ⟨_, _, _, _⟩ := a; obtain ⟨_, _, _, _⟩ := b
  simp only [Lex4, Prod.lex_def] at h1 h2 h3 h ⊢; omega

theorem simplify_step (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (index : Nat) (hmin : state.simplify.min? = some index)
    (hinv : WorkInv state) :
    Lex4 (coloringMeasure (removeNode context function index state)) (coloringMeasure state) := by
  apply lex4_first
  simp only [coloringMeasure, removeNode_active]
  exact size_erase_lt _ (hinv index (by simp [Std.TreeSet.contains_min? hmin]))

theorem coalesceMove_cases (context : AllocationContext) (function : XFunction)
    (move : Nat) (state : ColoringState) :
    let base := { state with workMoves := state.workMoves.erase move }
    ∃ indices left right,
      coalesceMove context function move state = refreshNodes context function indices base ∨
      coalesceMove context function move state = combineNodes context function left right base ∨
      coalesceMove context function move state =
        { base with activeMoves := base.activeMoves.insert move } := by
  intro base
  unfold coalesceMove
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨_, 0, 0, Or.inl rfl⟩
    | exact ⟨{}, _, _, Or.inr (Or.inl rfl)⟩
    | exact ⟨{}, 0, 0, Or.inr (Or.inr rfl)⟩

theorem coalesce_step (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (move : Nat) (hmin : state.workMoves.min? = some move)
    (hinv : WorkInv state) :
    Lex4 (coloringMeasure (coalesceMove context function move state)) (coloringMeasure state) ∧
      WorkInv (coalesceMove context function move state) := by
  have hcontains := Std.TreeSet.contains_min? hmin
  have hwork := size_erase_lt _ hcontains
  have hbase : WorkInv { state with workMoves := state.workMoves.erase move } := hinv
  obtain ⟨indices, left, right, h | h | h⟩ := coalesceMove_cases context function move state <;>
    rw [h]
  · refine ⟨lex4_second ?_ ?_, refreshNodes_work _ _ _ _ fun query _ => hbase query⟩
    · simp [coloringMeasure, refreshNodes_active]
    · simp only [coloringMeasure, refreshNodes_workMoves, refreshNodes_activeMoves, moveCount]
      omega
  · refine ⟨lex4_second ?_ ?_, combineNodes_work _ _ _ _ _ hbase⟩
    · simp only [coloringMeasure, combineNodes_active]; exact Std.TreeSet.size_erase_le
    · have := combineNodes_moveCount context function left right
        { state with workMoves := state.workMoves.erase move }
      simp only [coloringMeasure, moveCount] at this ⊢; omega
  · refine ⟨lex4_third (Nat.le_refl _) ?_ ?_, hbase⟩
    · have := Std.TreeSet.size_insert_le (t := state.activeMoves) (k := move)
      simp only [coloringMeasure, moveCount]; omega
    · exact hwork

theorem freezeMoves_shape (index : Nat) (state : ColoringState) :
    MovesOnly state ((pendingMoves state index).toList.foldl freezeMove (state, {index})).1 :=
  freezeFold_spec _ _

theorem freezeMoves_active (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    (freezeMoves context function index state).active = state.active := by
  unfold freezeMoves
  rw [refreshNodes_active, (freezeMoves_shape index state).active]

theorem freezeMoves_work (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) (hinv : WorkInv state) :
    WorkInv (freezeMoves context function index state) := by
  unfold freezeMoves
  exact refreshNodes_work _ _ _ _ fun query _ =>
    ((freezeMoves_shape index state).workAt query).mpr (hinv query)

theorem refreshNodes_singleton (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) :
    refreshNodes context function {index} state = classify context function index state := by
  unfold refreshNodes
  rw [Std.TreeSet.foldl_eq_foldl_toList, toList_singleton]
  rfl

theorem freeze_step (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (index : Nat) (hmin : state.freeze.min? = some index)
    (hinv : WorkInv state) :
    Lex4 (coloringMeasure (freezeMoves context function index state)) (coloringMeasure state) := by
  have hfreeze := Std.TreeSet.contains_min? hmin
  have hactive := hinv index (by simp [hfreeze])
  cases hpending : (pendingMoves state index).toList with
  | nil =>
      have hresult : freezeMoves context function index state = classify context function index state := by
        unfold freezeMoves; rw [hpending]; exact refreshNodes_singleton _ _ _ _
      have hno := hasPendingMoves_false state index hpending
      have hfrozen : (classify context function index state).freeze = state.freeze.erase index := by
        unfold classify
        rw [IndexSetCache.contains_eq, hactive]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hno]
        split <;> rfl
      obtain ⟨_, _, _, hshape⟩ := classify_shape context function index state
      rw [hresult]
      refine lex4_fourth ?_ ?_ ?_ ?_
      · rw [hshape]; exact Nat.le_refl _
      · rw [hshape]; exact Nat.le_refl _
      · rw [hshape]; exact Nat.le_refl _
      · simp only [coloringMeasure, hfrozen]; exact size_erase_lt _ hfreeze
  | cons move rest =>
      have hmove := pendingMoves_mem state index move (by rw [hpending]; simp)
      unfold freezeMoves
      rw [hpending]
      refine lex4_second ?_ ?_
      · simp only [coloringMeasure, refreshNodes_active, List.foldl_cons,
          (freezeFold_spec rest (freezeMove (state, {index}) move)).active]
        exact Nat.le_refl _
      · simp only [coloringMeasure, refreshNodes_moveCount, List.foldl_cons]
        have := (freezeFold_spec rest (freezeMove (state, {index}) move)).le
        have : moveCount (freezeMove (state, {index}) move).1 < moveCount state :=
          (freezeMove_spec (state, {index}) move).2 hmove
        omega

theorem spill_step (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (first : Nat) (hmin : state.spill.min? = some first)
    (hinv : WorkInv state) :
    let index := state.spill.foldl (fun best candidate =>
      if cheaperSpill context function state candidate best then candidate else best) first
    Lex4 (coloringMeasure (removeNode context function index
      (freezeMoves context function index state))) (coloringMeasure state) := by
  intro index
  have hspill := foldl_select_mem state.spill (fun candidate best =>
    cheaperSpill context function state candidate best) first (Std.TreeSet.contains_min? hmin)
  apply lex4_first
  simp only [coloringMeasure, removeNode_active]
  rw [← freezeMoves_active context function index state]
  apply size_erase_lt
  rw [freezeMoves_active]
  exact hinv index (by simp [hspill, index])

/-- Iterated register coalescing. Each step removes an active node, settles a move, defers a
move, or unfreezes a node, so `coloringMeasure` decreases lexicographically. It is defined after
the `@[csimp]` lemmas above so its compiled code already uses the counting coalescing test. -/
def colorWorklists (context : AllocationContext) (function : XFunction)
    (state : ColoringState) (hinv : WorkInv state) : ColoringState :=
  match _hsimplify : state.simplify.min? with
  | some index =>
      colorWorklists context function (removeNode context function index state)
        (removeNode_work context function index state hinv)
  | none =>
  match hwork : state.workMoves.min? with
  | some move =>
      colorWorklists context function (coalesceMove context function move state)
        (coalesce_step context function state move hwork hinv).2
  | none =>
  match _hfreeze : state.freeze.min? with
  | some index =>
      colorWorklists context function (freezeMoves context function index state)
        (freezeMoves_work context function index state hinv)
  | none =>
  match _hspill : state.spill.min? with
  | some first =>
      let index := state.spill.foldl (fun best candidate =>
        if cheaperSpill context function state candidate best then candidate else best) first
      colorWorklists context function
        (removeNode context function index (freezeMoves context function index state))
        (removeNode_work context function index _
          (freezeMoves_work context function index state hinv))
  | none => state
termination_by coloringMeasure state
decreasing_by
  · exact simplify_step context function state index _hsimplify hinv
  · exact (coalesce_step context function state move hwork hinv).1
  · exact freeze_step context function state index _hfreeze hinv
  · exact spill_step context function state first _hspill hinv

end ColoringTermination

def initialMoves (context : AllocationContext) (function : XFunction)
    (graph : Interference) : ColoringState := Id.run do
  let active := graph.present.foldl (fun result index =>
    if precolored function index then result else result.insert index) {}
  let mut state : ColoringState := {
    graph, active
    activeCache := IndexSetCache.ofSet active function.variables.size
    parents := (List.range function.variables.size).toArray
    nodeMoves := Array.replicate function.variables.size {} }
  for left in graph.present.toList do
    for right in (graph.preferences[left]?.getD {}).toList do
      if left < right && nodeClass function graph left == nodeClass function graph right &&
          registerNode function left && registerNode function right &&
          !(precolored function left && precolored function right) then
        let allowed := fun index => match (variableInfo function index).fixed with
          | some (.R register) => (registerPool context (machineClass register)).any (regEqual register)
          | _ => true
        if allowed left && allowed right then
          let move := state.moves.size
          let leftMoves := (state.nodeMoves[left]?.getD {}).insert move
          let rightMoves := (state.nodeMoves[right]?.getD {}).insert move
          let nodeMoves := state.nodeMoves.set! left leftMoves
          state := { state with
            moves := state.moves.push (left, right)
            workMoves := state.workMoves.insert move
            nodeMoves := nodeMoves.set! right rightMoves }
  let degrees := (List.range function.variables.size).toArray.map (uncachedDegree context function state)
  return { state with degrees }

/-- The worklists start empty; classifying every active node fills them. -/
def initialColoring (context : AllocationContext) (function : XFunction)
    (graph : Interference) : ColoringState :=
  let state := initialMoves context function graph
  refreshNodes context function state.active { state with simplify := {}, freeze := {}, spill := {} }

theorem initialColoring_work (context : AllocationContext) (function : XFunction)
    (graph : Interference) : WorkInv (initialColoring context function graph) :=
  refreshNodes_work _ _ _ _ fun _ _ => by simp [WorkAt]

def slotWords (type : typ) : Nat := (intOfZ (Backend.Locations.typesize type)).toNat
def slotAlignment (type : typ) : Nat := (intOfZ (Backend.Locations.typealign type)).toNat

def lowestSlot (conflicts : List loc) (type : typ) : loc := Id.run do
  let slots := conflicts.filterMap fun
    | .S .Local offset type => some ((intOfZ offset).toNat, slotWords type)
    | _ => none
  let slots := slots.mergeSort (fun left right => left.1 <= right.1)
  let alignment := slotAlignment type
  let mut current := 0
  for (offset, size) in slots do
    if current + slotWords type <= offset then
      return .S .Local (ZArith.BinInt.Z.of_nat current) type
    current := max current ((offset + size + alignment - 1) / alignment * alignment)
  return .S .Local (ZArith.BinInt.Z.of_nat current) type

structure Coloring where
  locations : Array loc
  coalesced : Nat

/-- The join of two types for a shared stack slot: equal types stay, mixed types widen to
`Tany64`, which every x86-64 type is a subtype of. -/
def joinSlotType (left right : typ) : typ := if left == right then left else .Tany64

/-- For each range root, the join of its members' types: a coalesced class's stack slot must
hold a value of any member's type (a two-address operation can coalesce `Tint` with `Tlong`). -/
def classTypes (function : XFunction) (parents : Array Nat) : Array (Option typ) := Id.run do
  let mut types : Array (Option typ) := Array.replicate function.variables.size none
  for index in [:function.variables.size] do
    let root := rangeRoot parents index
    let own := (variableInfo function index).type
    types := types.modify root fun
      | some type => some (joinSlotType type own)
      | none => some own
  return types

/-- The slot type of the class rooted at `index`. -/
@[inline] def classSlotType (types : Array (Option typ)) (function : XFunction) (index : Nat) : typ :=
  (types[index]?).join.getD (variableInfo function index).type

def assignColors (context : AllocationContext) (function : XFunction)
    (state : ColoringState) : Except String Coloring := do
  let slotTypes := classTypes function state.parents
  let mut colors := function.variables.map Variable.fixed
  let mut starts : Array Nat := #[0, 0]
  for index in state.stack do
    let conflicts := (state.graph.adjacency[index]?.getD {}).toList.filterMap fun neighbor =>
      (colors[rangeRoot state.parents neighbor]?).join
    let availableLocation := fun location => conflicts.all (locDisjoint location)
    let classId := nodeClass function state.graph index
    let preferred := if classId == 2 then [] else preferredRegisters context classId
    let start := starts[classId]?.getD 0
    let pool := preferred.drop start ++ preferred.take start ++
      (if classId == 2 then [] else remainingRegisters context classId)
    let location ← match pool.find? (fun register => availableLocation (.R register)) with
      | some register =>
          if preferred.any (regEqual register) then
            starts := starts.set! classId ((start + 1) % preferred.length)
          pure (.R register)
      | none => do
          if (state.graph.costs[index]?.getD {}).unspillable then
            throw "unspillable temporary has no available machine register"
          let reused := (state.graph.preferences[index]?.getD {}).toList.findSome? fun neighbor =>
            match (colors[rangeRoot state.parents neighbor]?).join with
            | some (.S .Local offset type) =>
                let ownType := classSlotType slotTypes function index
                let location := loc.S .Local offset ownType
                if slotWords ownType <= slotWords type &&
                    (intOfZ offset).toNat % slotAlignment ownType == 0 && availableLocation location then some location else none
            | _ => none
          pure (reused.getD (lowestSlot conflicts (classSlotType slotTypes function index)))
    colors := colors.set! index (some location)
  let mut locations := #[]
  for index in [:function.variables.size] do
    let location ← match (colors[rangeRoot state.parents index]?).join with
      | some location => pure location
      | none =>
          if state.graph.present.contains index then throw "missing color for an interference node"
          else match (registerPool context (registerClass (variableInfo function index).type)).head? with
            | some register => pure (.R register)
            | none => throw "empty machine register class"
    locations := locations.push location
  return { locations, coalesced := state.coalesced }

def findColoring (configuration : Config.CompilerConfig) (context : AllocationContext)
    (function : XFunction) (liveness : Liveness) : Except String Coloring := do
  let graph := buildInterference configuration function liveness
  let initial := initialColoring context function graph
  let state := colorWorklists context function initial (initialColoring_work context function graph)
  assignColors context function state

end CompCert4Lean.Allocator.Complete
