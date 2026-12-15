import CompCert4Lean.Allocator.Complete.LTL
import CompCert4Lean.Backend.Allocation

namespace CompCert4Lean.Allocator.Complete

open Backend Common.Errors Common.AST

def allocationStatistics (function : XFunction) (target : LTL.function) (coloring : Coloring)
    (rounds reused removed words dead : Nat)
    : AllocationStats := Id.run do
  let mut stats : AllocationStats := {
    pseudoRegisters := function.variables.size - X86.Machregs.all_mregs.length
    rounds, reloadsReused := reused, movesRemoved := removed, stackWords := words
    coalesced := coloring.coalesced, deadInstructions := dead }
  let mut machine : IndexSet := {}
  let mut slots : IndexSet := {}
  for (_, block) in Lib.Maps.PTree.elements target.fn_code do
    for instruction in (show List LTL.instruction from block) do
      for location in emittedLocations instruction do
        match location with
        | .R register => machine := machine.insert (machineIndex register)
        | .S .Local offset _ => slots := slots.insert (Foundation.Numbers.Rocq.Coq.intOfZ offset).toNat
        | _ => pure ()
      match instruction with
      | .Lsetstack _ .Local .. => stats := { stats with spills := stats.spills + 1 }
      | .Lgetstack .Local .. => stats := { stats with reloads := stats.reloads + 1 }
      | _ => pure ()
  return { stats with machineRegisters := machine.size, stackSlots := slots.size }

/-- The error `allocationRounds` raises if a round's spill requests are all spilled already or
lie outside the original variables. Under `SpillReady` it is unreachable
(`SpillLoop.allocationRounds_retry`). -/
def noProgressError : String := "spill round made no progress"

/-- Allocation rounds. Round 0 colors `original`; each later round rebuilds the spill code from
`original` for the accumulated `spilled` set. The loop stops when no spill is needed. Every retry
adds an original variable to `spilled`, which only holds original variables, so the recursion is
on `original.variables.size - spilled.size`. -/
def allocationRounds (configuration : Config.CompilerConfig) (context : AllocationContext)
    (original : XFunction) (dead : Nat) (round : Nat) (spilled : IndexSet) :
    Except String (LTL.function × AllocationStats) := do
  let (function, reused) ← if round == 0 then pure (original, 0) else insertSpills original spilled round
  let liveness ← analyzeLiveness function
  let coloring ← findColoring configuration context function liveness
  let needed ← neededSpills function coloring
  if needed.isEmpty then
    let (result, removed, words) ← emitLTL function coloring
    return (result, allocationStatistics function result coloring (round + 1) reused removed words dead)
  else
    if needed.toList.any (fun index => index >= original.variables.size) then
      throw "spill temporary could not be allocated"
    if h : spilled.size < (setUnion spilled needed).size ∧
        (setUnion spilled needed).size ≤ original.variables.size then
      allocationRounds configuration context original dead (round + 1) (setUnion spilled needed)
    else
      throw noProgressError
termination_by original.variables.size - spilled.size
decreasing_by omega

/-- Distinct registers of one class among `registers`. -/
def classDemand (types : RTLtyping.regenv) (classId : Nat)
    (registers : List Registers.reg) : Nat :=
  (registers.filter fun register => registerClass (types register) == classId).eraseDups.length

/-- The registers among `registers` at positions `constraints` leaves unpinned (`none` or past
its end). `buildXTL` pins builtin operands positionally (`constrainBuiltinArgs`). -/
def unpinnedRegisters : List Registers.reg → List (Option X86.Machregs.mreg) → List Registers.reg
  | registers, [] => registers
  | [], _ :: _ => []
  | register :: rest, none :: constraints => register :: unpinnedRegisters rest constraints
  | _ :: rest, some _ :: constraints => unpinnedRegisters rest constraints

/-- The machine registers `constraints` pins among the positions of `registers`. -/
def pinnedRegisters : List Registers.reg → List (Option X86.Machregs.mreg) → List X86.Machregs.mreg
  | [], _ => []
  | _ :: _, [] => []
  | _ :: rest, constraint :: constraints => constraint.toList ++ pinnedRegisters rest constraints

/-- Register demand of the operands `registers` in one class, with `constraints` pinning
positions: distinct unpinned registers of the class, by their type, plus the distinct pool
registers of the class pinned. A pinned operand occupies its pinned register whatever its RTL
type. -/
def operandDemand (context : AllocationContext) (types : RTLtyping.regenv) (classId : Nat)
    (registers : List Registers.reg) (constraints : List (Option X86.Machregs.mreg)) : Nat :=
  classDemand types classId (unpinnedRegisters registers constraints) +
    ((registerPool context classId).filter fun register =>
      (pinnedRegisters registers constraints).any (regEqual register)).length

/-- Register demand of one builtin in one class, as `(needed, available)`.

The condition `needed ≤ available` is what every unspillable temporary at the builtin needs to
receive a register, and it is exact up to sharing between arguments and results:

* Every register parameter of a builtin's arguments and result (other than annotation and debug
  builtins, which may use stack locations) must be a machine register (`requiresRegister`).
  Spilled operands become unspillable reload/spill temporaries (`reloadBuiltin`, `saveBuiltin`).
* Positions `pins` (`builtinConstraints`) pins hold their pinned register, which competes in that
  register's class whatever the RTL register's type; they are counted by register
  (`operandDemand`).
* All uses of one RTL register at one instruction denote one XTL variable, and a spilled value is
  reloaded at most once per instruction (`reloadValue` reuses its equation), so registers are
  counted without duplicates.
* Arguments are pairwise live before the builtin; results pairwise interfere (`graphPairwise`)
  and otherwise interfere only with values live after it (`instructionInterference`). Arguments
  and results may share registers, giving a demand of `max arguments results`.
* `destroyed` (`destroyed_by_builtin`: the clobbers of inline assembly, and the scratch registers
  of the other builtins) conflicts with what lives across the builtin, so each destroyed register
  of the class in the allocatable pool is unavailable to it; reserved and non-pool registers cost
  nothing.

Inline assembly additionally clears reload equations before and after (`spillInstruction`), so
no earlier reload temporary is live across it. -/
def builtinDemand (context : AllocationContext) (types : RTLtyping.regenv)
    (classId : Nat) (arguments : List (builtin_arg Registers.reg)) (result : builtin_res Registers.reg)
    (pins : List (Option X86.Machregs.mreg) × List (Option X86.Machregs.mreg))
    (destroyed : List X86.Machregs.mreg) : Nat × Nat :=
  let pool := registerPool context classId
  let clobbered := (pool.filter fun register => destroyed.any (regEqual register)).length
  (max (operandDemand context types classId (params_of_builtin_args arguments) pins.1)
      (operandDemand context types classId (params_of_builtin_res result) pins.2) + clobbered,
    pool.length)

/-- Does the builtin keep its operands in registers? Annotation and debug builtins do not. -/
def builtinNeedsRegisters : external_function → Bool
  | .EF_annot .. | .EF_debug .. => false
  | _ => true

/-- First builtin whose demand exceeds its class pool, as `(node, class, needed, available)`.
Annotation and debug builtins are exempt. -/
def builtinOverflow (context : AllocationContext) (types : RTLtyping.regenv)
    (function : RTL.function) : Option (Lib.Maps.PTree.elt × Nat × Nat × Nat) :=
  (Lib.Maps.PTree.elements function.fn_code).findSome? fun (node, instruction) =>
    match instruction with
    | .Ibuiltin external arguments result _ =>
        if builtinNeedsRegisters external then
          [0, 1].findSome? fun classId =>
            let (needed, available) := builtinDemand context types classId arguments result
              (builtinConstraints external) (X86.Machregs.destroyed_by_builtin external)
            if needed > available then some (node, classId, needed, available) else none
        else none
    | _ => none

/-- Every builtin fits in the allocatable register file; checked by `allocate` and a premise of
the completeness theorem. -/
def builtinFits (context : AllocationContext) (types : RTLtyping.regenv)
    (function : RTL.function) : Bool :=
  (builtinOverflow context types function).isNone

@[deprecated builtinFits (since := "2026-12-12")]
abbrev asmFits := builtinFits

def allocate (configuration : Config.CompilerConfig) (context : AllocationContext)
    (source : RTL.function) : Except String (LTL.function × AllocationStats) := do
  if X86_64.Archi.win64 configuration then throw "allocator requires the System V x86-64 profile"
  unless reservedWellFormed context do throw "invalid reserved-register allocation context"
  let types ← match RTLtyping.type_function configuration source with
    | .OK types => pure types
    | .Error _ => throw "register allocator received ill-typed RTL"
  if let some (node, classId, needed, available) := builtinOverflow context types source then
    throw s!"builtin at RTL node {regKey node} needs {needed} \
      {if classId == 0 then "integer" else "floating-point"} registers but only {available} are available"
  let initial ← buildXTL configuration source types
  let liveness ← analyzeLiveness initial
  let (original, dead) := eliminateDeadCode initial liveness
  allocationRounds configuration context original dead 0 {}

def regalloc (configuration : Config.CompilerConfig) (context : AllocationContext)
    : Allocation.RegallocOracle := fun source =>
  match allocate configuration context source with
  | .ok (result, _) => .OK result
  | .error message => .Error (msg (message.toUTF8.toList.foldr .String .EmptyString))

end CompCert4Lean.Allocator.Complete
