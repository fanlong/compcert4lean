import CompCert4Lean.Allocator.Complete.Coloring
import CompCert4Lean.Allocator.Complete.Measures

namespace CompCert4Lean.Allocator.Complete

open Common.AST Backend.Locations

def allocatedLocation (coloring : Coloring) (index : Nat) : Except String loc :=
  match coloring.locations[index]? with
  | some location => .ok location
  | none => .error "allocation references an invalid variable index"

def allocatedRegister (coloring : Coloring) (index : Nat) : Except String X86.Machregs.mreg := do
  match ← allocatedLocation coloring index with
  | .R register => return register
  | .S .. => throw "machine register required for an allocated operand"

def requiresRegister : XInstruction → List Nat
  | .op _ arguments result | .load _ _ arguments result | .store _ _ arguments result => result :: arguments
  | .call _ target _ _ | .tailcall _ target _ => targetUses target
  | .builtin (.EF_annot ..) _ result | .builtin (.EF_debug ..) _ result => params_of_builtin_res result
  | .builtin _ arguments result => params_of_builtin_args arguments ++ params_of_builtin_res result
  | .cond _ arguments _ _ => arguments
  | .jumptable argument _ => [argument]
  | _ => []

def neededSpills (function : XFunction) (coloring : Coloring) : Except String IndexSet := do
  let mut result : IndexSet := {}
  for block in function.blocks do
    for instruction in block.instructions do
      for index in requiresRegister instruction do
        if let .S .. := ← allocatedLocation coloring index then result := result.insert index
      match instruction with
      | .move source destination =>
          let sourceLocation ← allocatedLocation coloring source
          let destinationLocation ← allocatedLocation coloring destination
          match sourceLocation, destinationLocation with
          | .S .., .S .. =>
              if !locEqual sourceLocation destinationLocation then result := (result.insert source).insert destination
          | _, _ => pure ()
      | .reload _ destination => let _ ← allocatedRegister coloring destination; pure ()
      | .spill source _ => let _ ← allocatedRegister coloring source; pure ()
      | .parmove _ _ integerTemp floatTemp =>
          let _ ← allocatedRegister coloring integerTemp
          let _ ← allocatedRegister coloring floatTemp
          pure ()
      | _ => pure ()
  return result

structure Equation where
  value : Nat
  temporary : Nat
  age : Nat := 0

structure SpillState where
  variables : Array Variable
  equations : List Equation := []
  code : Array XInstruction := #[]
  reloadsReused : Nat := 0

abbrev SpillM := StateT SpillState (Except String)

def killEquation (value : Nat) (equations : List Equation) : List Equation :=
  equations.filter fun equation => equation.value != value && equation.temporary != value

def killValue (value : Nat) : SpillM Unit :=
  modify fun state => { state with equations := killEquation value state.equations }

def rememberValue (value temporary : Nat) : SpillM Unit :=
  modify fun state => { state with equations := { value, temporary } :: state.equations }

def emitSpill (instruction : XInstruction) : SpillM Unit :=
  modify fun state => { state with code := state.code.push instruction }

def spillTemporary (value : Nat) : SpillM Nat := do
  let state ← get
  let some info := state.variables[value]? | throw "spill references an invalid variable"
  let index := state.variables.size
  set { state with variables := state.variables.push { type := info.type } }
  return index

/-- The register class a variable needs: its fixed register's, or its type's. -/
def reuseClass (variables : Array Variable) (index : Nat) : Nat :=
  let info := variables[index]?.getD { type := .Tint }
  match info.fixed with
  | some (.R register) => machineClass register
  | _ => registerClass info.type

def reloadValue (spilled : IndexSet) (value : Nat) : SpillM Nat := do
  if !spilled.contains value then return value
  let state ← get
  -- Reuse only a temporary of the value's register class.
  if let some equation := state.equations.find? (fun equation => equation.value == value &&
      reuseClass state.variables equation.temporary == reuseClass state.variables value) then
    modify fun state => { state with reloadsReused := state.reloadsReused + 1 }
    return equation.temporary
  let temporary ← spillTemporary value
  emitSpill (.reload value temporary)
  rememberValue value temporary
  return temporary

def saveValue (spilled : IndexSet) (value : Nat) : SpillM (Nat × List XInstruction) := do
  killValue value
  if !spilled.contains value then return (value, [])
  let temporary ← spillTemporary value
  rememberValue value temporary
  return (temporary, [.spill temporary value])

def reloadBuiltin (spilled : IndexSet) : builtin_arg Nat → SpillM (builtin_arg Nat)
  | .BA value => return .BA (← reloadValue spilled value)
  | .BA_splitlong high low => return .BA_splitlong (← reloadBuiltin spilled high) (← reloadBuiltin spilled low)
  | .BA_addptr left right => return .BA_addptr (← reloadBuiltin spilled left) (← reloadBuiltin spilled right)
  | argument => return argument

def saveBuiltin (spilled : IndexSet) : builtin_res Nat → SpillM (builtin_res Nat × List XInstruction)
  | .BR value => do
      let (temporary, code) ← saveValue spilled value
      return (.BR temporary, code)
  | .BR_none => return (.BR_none, [])
  | .BR_splitlong high low => do
      let (high, highCode) ← saveBuiltin spilled high
      let (low, lowCode) ← saveBuiltin spilled low
      return (.BR_splitlong high low, highCode ++ lowCode)

def trimEquations : Nat → Nat → List Equation → List Equation
  | 0, _, _ => []
  | _, _, [] => []
  | count + 1, maxAge, equation :: rest =>
      if equation.age <= maxAge then
        { equation with age := equation.age + 1 } :: trimEquations count maxAge rest
      else []

/-- A machine register other than `AX`, `CX` and `DX`. -/
def fixedOutside (index : Nat) : Bool :=
  X86.Machregs.all_mregs.any fun register => machineIndex register == index &&
    !(regEqual register .AX || regEqual register .CX || regEqual register .DX)

/-- Builtins around which no reload equation survives. -/
def clearsAroundBuiltin : external_function → Bool
  | .EF_inline_asm .. | .EF_memcpy .. => true
  | _ => false

def spillInstruction (spilled : IndexSet) (maxAge : Nat) (instruction : XInstruction) : SpillM Unit := do
  modify fun state => { state with equations := trimEquations 3 maxAge state.equations }
  match instruction with
  | .move source destination =>
      -- No reload temporary stays live across a move into a machine register other than AX, CX
      -- and DX (memcpy's and the long builtins' operands): only AX, CX and DX meet a reload
      -- temporary live across instructions.
      if fixedOutside destination && !spilled.contains destination then
        modify fun state => { state with equations := [] }
        emitSpill instruction
        modify fun state => { state with equations := [] }
      else if spilled.contains source && spilled.contains destination then
        let temporary ← reloadValue spilled source
        emitSpill (.spill temporary destination)
        killValue destination
        rememberValue destination temporary
      else
        emitSpill instruction
        killValue destination
  | .reload .. | .spill .. => throw "spill rounds must restart from original XTL"
  | .parmove _ destinations _ _ =>
      emitSpill instruction
      destinations.forM killValue
  | .op operation arguments result =>
      match twoAddress operation, arguments with
      | true, first :: rest =>
          match spilled.contains result, spilled.contains first with
          | false, false =>
              let rest ← rest.mapM (reloadValue spilled)
              emitSpill (.op operation (first :: rest) result)
              killValue result
          | true, false =>
              let temporary ← spillTemporary result
              let rest ← rest.mapM (reloadValue spilled)
              emitSpill (.move first temporary)
              emitSpill (.op operation (temporary :: rest) temporary)
              emitSpill (.spill temporary result)
              killValue result
              rememberValue result temporary
          | false, true =>
              killValue result
              rememberValue first result
              emitSpill (.move first result)
              let rest ← rest.mapM (reloadValue spilled)
              emitSpill (.op operation (result :: rest) result)
              killValue result
          | true, true =>
              let temporary ← spillTemporary result
              rememberValue first temporary
              emitSpill (.reload first temporary)
              let rest ← rest.mapM (reloadValue spilled)
              emitSpill (.op operation (temporary :: rest) temporary)
              emitSpill (.spill temporary result)
              killValue result
              killValue temporary
              rememberValue result temporary
      | _, _ =>
          let arguments ← arguments.mapM (reloadValue spilled)
          let (result, after) ← saveValue spilled result
          emitSpill (.op operation arguments result)
          after.forM emitSpill
  | .load chunk address arguments destination =>
      let arguments ← arguments.mapM (reloadValue spilled)
      let (destination, after) ← saveValue spilled destination
      emitSpill (.load chunk address arguments destination)
      after.forM emitSpill
  | .store chunk address arguments source =>
      let arguments ← arguments.mapM (reloadValue spilled)
      let source ← reloadValue spilled source
      emitSpill (.store chunk address arguments source)
  | .call sign target arguments results =>
      -- The target is reloaded afresh: equations are cleared before it, as they are after the
      -- call. A reused reload temporary would be live across the argument parallel move and
      -- conflict with every argument register; reuse through branch arms could then build an
      -- unspillable clique beyond the register file (the `jumpArms` regression).
      modify fun state => { state with equations := [] }
      let target ← match target with
        | .inl value => Sum.inl <$> reloadValue spilled value
        | .inr symbol => pure (Sum.inr symbol)
      emitSpill (.call sign target arguments results)
      modify fun state => { state with equations := [] }
  | .tailcall sign target arguments =>
      -- The target is reloaded afresh: equations are cleared before it, as they are after the
      -- call. A reused reload temporary would be live across the argument parallel move and
      -- conflict with every argument register; reuse through branch arms could then build an
      -- unspillable clique beyond the register file (the `jumpArms` regression).
      modify fun state => { state with equations := [] }
      let target ← match target with
        | .inl value => Sum.inl <$> reloadValue spilled value
        | .inr symbol => pure (Sum.inr symbol)
      emitSpill (.tailcall sign target arguments)
      modify fun state => { state with equations := [] }
  | .builtin external@(.EF_annot ..) arguments result =>
      -- Annotation arguments may stay on the stack; LTL builtin results are registers.
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill
  | .builtin external@(.EF_debug ..) arguments result =>
      -- Debug arguments may stay on the stack. Their reload equations are dropped: a later use
      -- reloads the value instead of reusing a temporary, so the value stays live across the
      -- annotation, which names its location.
      (params_of_builtin_args arguments).forM killValue
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill
  | .builtin external arguments result =>
      -- Inline assembly reloads its operands afresh: a reload reused from before it could reach
      -- several statements whose clobbers together cover the whole class. Likewise memcpy, whose
      -- scratch registers include SI, DI and X7.
      if clearsAroundBuiltin external then
        modify fun state => { state with equations := [] }
      let arguments ← arguments.mapM (reloadBuiltin spilled)
      let (result, after) ← saveBuiltin spilled result
      emitSpill (.builtin external arguments result)
      after.forM emitSpill
      -- No reload temporary stays live across inline assembly; `builtinDemand` relies on this.
      if clearsAroundBuiltin external then
        modify fun state => { state with equations := [] }
  | .cond condition arguments ifTrue ifFalse =>
      let arguments ← arguments.mapM (reloadValue spilled)
      emitSpill (.cond condition arguments ifTrue ifFalse)
  | .jumptable argument targets =>
      let argument ← reloadValue spilled argument
      emitSpill (.jumptable argument targets)
  | .ret _ =>
      emitSpill instruction
      modify fun state => { state with equations := [] }
  | .branch _ => emitSpill instruction

/-- A block that names or clobbers a machine register other than AX, CX and DX. -/
def touchesOutside (block : XBlock) : Bool :=
  block.instructions.any fun instruction =>
    (instructionUses instruction ++ (match instruction with
      | .move _ d | .op _ _ d | .load _ _ _ d | .reload _ d | .spill _ d => [d]
      | .parmove _ ds _ _ | .call _ _ _ ds => ds
      | .builtin _ _ r => Common.AST.params_of_builtin_res r
      | _ => [])).any fixedOutside ||
      match instruction with
      | .call .. | .tailcall .. | .parmove .. => true
      | .builtin external .. => clearsAroundBuiltin external
      | _ => false

/-- One instruction of a block. In a block that `touchesOutside`, no reload equation survives into
or out of any instruction, so a reload temporary lives within the instruction that creates it.
Elsewhere this is `spillInstruction`. -/
def spillStep (spilled : IndexSet) (maxAge : Nat) (isolate : Bool) (instruction : XInstruction) :
    SpillM Unit :=
  if isolate then do
    modify fun state => { state with equations := [] }
    spillInstruction spilled maxAge instruction
    modify fun state => { state with equations := [] }
  else spillInstruction spilled maxAge instruction

def spillTraversal (original : XFunction) (spilled : IndexSet) (maxAge : Nat)
    (pending : List (Nat × List Equation)) (visited : IndexSet) (blocks : Array XBlock)
    (state : SpillState) : Except String (Array XBlock × SpillState × IndexSet) :=
  match pending with
  | [] => .ok (blocks, state, visited)
  | (index, equations) :: pending =>
      if hvisited : visited.contains index then
        spillTraversal original spilled maxAge pending visited blocks state
      else
        match hblock : original.blocks[index]? with
        | none => throw "invalid block in spill traversal"
        | some block => do
            let state := { state with equations, code := #[] }
            let (_, state) ← (block.instructions.forM (spillStep spilled maxAge (touchesOutside block))).run state
            let blocks := blocks.set! index { block with instructions := state.code.toList }
            let next := block.successors.filterMap fun successor =>
              match original.blocks[successor]? with
              | some next => if next.predecessors.length == 1 then some (successor, state.equations) else none
              | none => none
            spillTraversal original spilled maxAge (next ++ pending) (visited.insert index) blocks state
termination_by (Measures.unvisited visited original.blocks.size, pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · apply Prod.Lex.left
    apply Measures.unvisited_insert_lt
    · exact (Array.getElem?_eq_some_iff.mp hblock).1
    · exact Bool.eq_false_iff.mpr hvisited

def insertSpills (original : XFunction) (spilled : IndexSet) (round : Nat)
    : Except String (XFunction × Nat) := do
  let maxAge := if round <= 10 then 3 else if round <= 20 then 1 else 0
  let roots := original.entry :: (List.range original.blocks.size).filter fun index =>
    (original.blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false
  let pending := (roots ++ List.range original.blocks.size).map fun index => (index, [])
  let (blocks, state, _) ← spillTraversal original spilled maxAge pending {} original.blocks
    { variables := original.variables }
  return ({ original with blocks, variables := state.variables }, state.reloadsReused)

end CompCert4Lean.Allocator.Complete
