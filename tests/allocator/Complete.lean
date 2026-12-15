import CompCert4Lean.Prototype.Services
import CompCert4Lean.Backend.AllocationComplete
import CompCert4Lean.Allocator.Complete.BudgetAnnotation
import CompCert4Lean.Allocator.Complete.AsmgenReady
import CompCert4Lean.Allocator.Complete.BridgeCompat
import CompCert4Lean.Allocator.Complete.BridgeLTL
import CompCert4Lean.Allocator.Complete.Demand
import CompCert4Lean.Allocator.Complete.ShapeKeys
import CompCert4Lean.Allocator.Complete.BuiltinFitsStrict

namespace AllocatorTests

open CompCert4Lean CompCert4Lean.Allocator.Complete Common.AST Backend Backend.Registers Backend.Locations
open CompCert4Lean.Allocator (IndexSet IndexMap AllocationContext AllocationStats regEqual locEqual locDisjoint typeEqual registerClass machineClass integerPreferred integerRemaining floatRegisters available preferredRegisters remainingRegisters registerPool reservedWellFormed operationConstraints stringEqual builtinConstraints twoAddress machineIndex setOfList setUnion setRemove IndexSetCache)
open Foundation.Numbers.Rocq.Coq Lib.Maps Lib.Integers X86.Machregs X86.Op

theorem mem_insertFold (values : List Nat) (initial : IndexSet) (element : Nat) :
    element ∈ values.foldl (fun result value => result.insert value) initial ↔
      element ∈ initial ∨ element ∈ values := by
  induction values generalizing initial with
  | nil => simp
  | cons value values induction =>
      simp only [List.foldl_cons, induction, Std.TreeSet.mem_insert, List.mem_cons,
        Std.LawfulEqOrd.compare_eq_iff_eq]
      constructor
      · rintro ((same | present) | member)
        · exact Or.inr (Or.inl same.symm)
        · exact Or.inl present
        · exact Or.inr (Or.inr member)
      · rintro (present | same | member)
        · exact Or.inl (Or.inr present)
        · exact Or.inl (Or.inl same.symm)
        · exact Or.inr member

theorem setUnion_preserves_order (left right : IndexSet) :
    (setUnion left right).toList =
      (right.foldl (fun result value => result.insert value) left).toList := by
  apply Std.TreeSet.equiv_iff_toList_eq.mp
  apply Std.TreeSet.Equiv.of_forall_mem_iff
  intro element
  simp [setUnion, Std.TreeSet.mem_union_iff, Std.TreeSet.foldl_eq_foldl_toList,
    mem_insertFold]

theorem setChange_preserves_liveness (left right : IndexSet) :
    (left.size != right.size || left.toList != right.toList) =
      (left.toList != right.toList) := by
  by_cases same : left.toList = right.toList
  · have sizes := congrArg List.length same
    simp only [Std.TreeSet.length_toList] at sizes
    simp [same, sizes]
  · simp [same]

def testFixedLocationLookup : Except String Unit := do
  let mut locations := X86.Machregs.all_mregs.map loc.R
  for slot in [slot.Local, slot.Incoming, slot.Outgoing] do
    for offset in [-16, 0, 8, 64] do
      for type in [typ.Tint, typ.Tlong, typ.Tsingle, typ.Tfloat, typ.Tany32, typ.Tany64] do
        locations := locations ++ [.S slot (zOfInt offset) type]
  for count in [0, 1, 32, 1024] do
    let repeated := loc.S .Incoming (zOfInt 8) .Tlong
    let duplicate : Variable := { type := .Tlong, fixed := some repeated }
    let variables := (Array.replicate count { type := .Tint }).push duplicate |>.push duplicate
    let action : BuildM Unit := do
      for _ in [:3] do
        for location in repeated :: locations do
          let before ← get
          let expected := (List.range before.variables.size).find? fun index =>
            match (before.variables[index]?.getD { type := .Tint }).fixed with
            | some previous => locEqual previous location
            | none => false
          let actual ← fixed location
          unless actual == expected.getD before.variables.size do
            throw "fixed-location lookup changed the earliest matching index"
          let after ← get
          let expectedSize := before.variables.size + if expected.isSome then 0 else 1
          unless after.variables.size == expectedSize do
            throw "fixed-location lookup changed variable creation"
          match (after.variables[actual]?.getD { type := .Tint }).fixed with
          | some previous =>
              unless locEqual previous location do
                throw "fixed-location lookup returned the wrong location"
          | none => throw "fixed-location lookup returned a pseudo-register"
        let _ ← fresh .Tfloat
        let _ ← fresh .Tint
    let _ ← action.run { variables }
    let machineVariables : Array Variable := X86.Machregs.all_mregs.toArray.map fun register =>
      { type := X86.Machregs.mreg_type register, fixed := some (.R register) }
    let _ ← action.run {
      variables := machineVariables ++ Array.replicate count { type := .Tint }
      fixedLocations := some fixedMachineLocations }
  return ()

def positiveOf (value : Nat) : positive := PArith.BinPos.Pos.of_nat value
def number (value : Nat) := ZArith.BinInt.Z.of_nat value
def text (value : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  value.toUTF8.toList.foldr .String .EmptyString
def sign (arguments : List xtype := []) (result : xtype := .Xint) : signature :=
  { sig_args := arguments, sig_res := result, sig_cc := cc_default }

def linear (signature : signature) (parameters : List Nat)
    (instructions : List (RTL.node → RTL.instruction)) : RTL.function :=
  { fn_sig := signature
    fn_params := parameters.map positiveOf
    fn_stacksize := number 512
    fn_entrypoint := positiveOf 1
    fn_code := instructions.zipIdx.foldl (fun code (instruction, index) =>
      PTree.set (positiveOf (index + 1)) (instruction (positiveOf (index + 2))) code)
      (PTree.empty RTL.instruction) }

def operation (op : operation) (arguments : List Nat) (destination : Nat) : RTL.node → RTL.instruction :=
  .Iop op (arguments.map positiveOf) (positiveOf destination)

def integer (value destination : Nat) := operation (.Ointconst (Lib.Integers.Int.repr (number value))) [] destination
def floating (destination : Nat) := operation (.Ofloatconst Lib.Floats.Float.zero) [] destination
def copy (source destination : Nat) := operation .Omove [source] destination
def ret (source : Nat) : RTL.node → RTL.instruction := fun _ => .Ireturn (some (positiveOf source))

def annotation (registers : List Nat) (type : typ := .Tint) : RTL.node → RTL.instruction :=
  .Ibuiltin (.EF_annot (positiveOf 1) (text "allocator fixture") (registers.map fun _ => type))
    (registers.map fun index => .BA (positiveOf index)) .BR_none

def require (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- §5.11: every validated allocation satisfies `AsmgenReady`, and the passes
after allocation (Tunneling, Linearize, CleanupLabels, Stacking, Asmgen) accept
it. -/
def checkAsmgenReady (name : String) (target : LTL.function) : Except String Unit := do
  unless AsmgenReady.AsmgenReady Prototype.cfg target do
    throw s!"{name}: allocated code is not AsmgenReady"
  unless BridgeLTL.LTLBuiltinsOK target do
    throw s!"{name}: allocated builtins fail LTLBuiltinsOK"
  let linear ← match Linearize.transf_function true Prototype.enumeration
      (Tunneling.tunnel_function target) with
    | .OK linear => pure (CleanupLabels.transf_function linear)
    | .Error errors => throw (name ++ ": linearize: " ++ Prototype.errorText errors)
  let mach ← match Stacking.transf_function Prototype.cfg linear with
    | .OK mach => pure mach
    | .Error errors => throw (name ++ ": stacking: " ++ Prototype.errorText errors)
  match X86.Asmgen.transf_function mach with
  | .OK _ => pure ()
  | .Error errors => throw (name ++ ": asmgen: " ++ Prototype.errorText errors)

def validate (name : String) (source : RTL.function) (context : AllocationContext := {})
    (asmgen : Bool := true) : Except String (LTL.function × AllocationStats) := do
  let (target, stats) ← (allocate Prototype.cfg context source).mapError (name ++ ": " ++ ·)
  let types ← match RTLtyping.type_function Prototype.cfg source with
    | .OK types => pure types
    | .Error errors => throw (name ++ ": typing: " ++ Prototype.errorText errors)
  match Allocation.check_function true Prototype.cfg source target types with
  | .OK () =>
      match AllocationComplete.monotonicityProbe Prototype.cfg source target types with
      | problem :: _ => throw (name ++ ": monotonicity probe: " ++ problem)
      | [] =>
          match BudgetAnnotation.checkAllocation Prototype.cfg context source with
          | .error message => throw (name ++ ": budget annotation: " ++ message)
          | .ok [] => pure ()
          | .ok (problem :: _) => throw (name ++ ": budget annotation: " ++ problem)
      -- The colorability bounds (`Colorability.selectBound`, fresh temporaries unspillable) hold
      -- on every allocation round.
      let rounds ← (Demand.measure Prototype.cfg context source).mapError (name ++ ": demand: " ++ ·)
      for round in rounds do
        for stat in round.classes do
          require stat.selectBound s!"{name}: select bound fails in round {round.round}"
          require stat.freshUnspillable s!"{name}: spill temporary not unspillable in round {round.round}"
          require (stat.maxMergedUnspillable ≤ 1)
            s!"{name}: unspillable range merged with another node in round {round.round}"
  | .Error errors => throw (name ++ ": validator: " ++ Prototype.errorText errors)
  if asmgen then checkAsmgenReady name target
  return (target, stats)

def pressureBody (count : Nat) (float : Bool) : List (RTL.node → RTL.instruction) :=
  let constants := (List.range count).map fun index =>
    if float then floating (index + 1) else integer (index + 1) (index + 1)
  let reductions := (List.range (count - 1)).map fun index =>
    operation (if float then .Oaddf else .Osub) [1, index + 2] 1
  constants ++ reductions

def pressure (count : Nat) (float : Bool) : RTL.function :=
  linear (sign [] (if float then .Xfloat else .Xint)) [] (pressureBody count float ++ [ret 1])

def instructionRegisters : LTL.instruction → List mreg
  | .Lop _ arguments result | .Lload _ _ arguments result | .Lstore _ _ arguments result => result :: arguments
  | .Lgetstack _ _ _ result | .Lsetstack result _ _ _ => [result]
  | .Lcall _ (.inl target) | .Ltailcall _ (.inl target) => [target]
  | .Lbuiltin _ arguments result =>
      (params_of_builtin_args arguments).filterMap (fun | .R register => some register | _ => none) ++
      params_of_builtin_res result
  | .Lcond _ arguments _ _ => arguments
  | .Ljumptable argument _ => [argument]
  | _ => []

def stackOperations (function : LTL.function) : Nat :=
  (PTree.elements function.fn_code).foldl (fun count (_, block) =>
    block.foldl (fun count instruction => match instruction with
      | .Lgetstack .. | .Lsetstack .. => count + 1
      | _ => count) count) 0

def copies (function : LTL.function) : Nat :=
  (PTree.elements function.fn_code).foldl (fun count (_, block) =>
    block.foldl (fun count instruction => match instruction with
      | .Lop .Omove _ _ => count + 1
      | _ => count) count) 0

def locationKey : loc → Nat
  | .R register => machineIndex register
  | .S .Local offset _ => 100 + (intOfZ offset).toNat
  | .S .Incoming offset _ => 1000 + (intOfZ offset).toNat
  | .S .Outgoing offset _ => 2000 + (intOfZ offset).toNat

def simulateMoves (code : List LTL.instruction) : Except String (Std.TreeMap Nat Nat) := do
  let mut values : Std.TreeMap Nat Nat := {}
  for instruction in code do
    let (source, destination) ← match instruction with
      | .Lop .Omove [source] destination => pure (loc.R source, loc.R destination)
      | .Lgetstack slot offset type destination => pure (.S slot offset type, .R destination)
      | .Lsetstack source slot offset type => pure (.R source, .S slot offset type)
      | _ => throw "unexpected instruction in parallel move test"
    values := values.insert (locationKey destination) ((values[locationKey source]?).getD (locationKey source))
  return values

def checkParallel (sources destinations : List loc) : Except String Unit := do
  let (code, _) ← resolveParallelMoves sources destinations .R11 .X15 40
  let values ← simulateMoves code
  for (source, destination) in sources.zip destinations do
    require (((values[locationKey destination]?).getD (locationKey destination)) == locationKey source)
      "parallel move cycle changed a value"

def testBasic : Except String Unit := do
  let source := linear (sign [.Xint]) [1]
    ([integer 999 90] ++ (List.range 8).map (fun index => copy (index + 1) (index + 2)) ++ [ret 9])
  let (target, stats) ← validate "copy chain" source
  require (stackOperations target == 0 && copies target <= 1 && stats.coalesced >= 8 && stats.deadInstructions > 0)
    "copy chain failed the optimization witness"
  let types ← match RTLtyping.type_function Prototype.cfg source with
    | .OK types => pure types
    | .Error _ => throw "copy chain typing"
  let xtl ← buildXTL Prototype.cfg source types
  let live ← analyzeLiveness xtl
  let first ← findColoring Prototype.cfg {} xtl live
  let second ← findColoring Prototype.cfg {} xtl live
  require (first.locations.size == second.locations.size &&
    (first.locations.toList.zip second.locations.toList).all (fun (left, right) => locEqual left right))
    "allocation is not deterministic"
  let corrupted := { target with fn_stacksize := number 513 }
  require (match Allocation.check_function true Prototype.cfg source corrupted types with | .Error _ => true | _ => false)
    "validator accepted corrupted allocation"
  let disconnected := linear (sign []) []
    [integer 1 1, annotation [1], integer 2 1, annotation [1], ret 1]
  let _ ← validate "disconnected ranges" disconnected
  let types ← match RTLtyping.type_function Prototype.cfg disconnected with
    | .OK types => pure types
    | .Error _ => throw "disconnected typing"
  let (ranges, _, _) ← splitLiveRanges disconnected types
  let first := ((ranges.entries[0]?.getD ({} : RangeInfo)).definitions[1]?).getD 0
  let second := ((ranges.entries[2]?.getD ({} : RangeInfo)).definitions[1]?).getD 0
  require (rangeRoot ranges.parents first != rangeRoot ranges.parents second) "independent ranges were merged"
  let sparse := linear (sign [.Xint]) [1000000000] [copy 1000000000 2000000000, ret 2000000000]
  let (_, sparseStats) ← validate "sparse register identifiers" sparse
  require (sparseStats.pseudoRegisters < 10) "source identifiers were used as array sizes"
  let debug := linear (sign []) [] [integer 17 9,
    (.Ibuiltin (.EF_debug (positiveOf 1) (positiveOf 100) [.Tint]) [.BA (positiveOf 9)] .BR_none),
    integer 0 1, ret 1]
  let (debugTarget, debugStats) ← validate "dead debug operands" debug
  require (debugStats.deadInstructions > 0 && (PTree.elements debugTarget.fn_code).any fun (_, block) =>
    block.any fun | .Lbuiltin (.EF_debug ..) arguments _ => arguments.isEmpty | _ => false)
    "debug-only values stayed live"

def testPressure : Except String (List (String × AllocationStats)) := do
  let mut results := []
  for (name, float) in [("integer pressure", false), ("float pressure", true)] do
    let source := pressure 24 float
    let (target, stats) ← validate name source
    require (stats.rounds > 1 && stackOperations target > 0) (name ++ " did not exercise spilling")
    let twice := linear source.fn_sig [] (pressureBody 24 float ++
      [annotation [1] (if float then .Tfloat else .Tint)] ++ pressureBody 24 float ++ [ret 1])
    let (_, twiceStats) ← validate (name ++ " stack reuse") twice
    require (twiceStats.stackWords < 2 * stats.stackWords) (name ++ " did not reuse stack slots")
    results := results ++ [(name, stats), (name ++ " twice", twiceStats)]
  let context : AllocationContext := { reserved := integerRemaining }
  let (target, stats) ← validate "reserved registers" (pressure 20 false) context
  require ((PTree.elements target.fn_code).all fun (_, block) =>
    block.all fun instruction => (instructionRegisters instruction).all fun register =>
      !context.reserved.any (regEqual register)) "reserved register was allocated"
  return results ++ [("reserved registers", stats)]

def testCallsAndConstraints : Except String Unit := do
  let callSign := sign [.Xint] .Xint
  let direct := linear (sign [.Xint]) [1]
    [(.Icall callSign (.inr (positiveOf 100)) [positiveOf 1] (positiveOf 2)),
     operation .Osub [1, 2] 1, ret 1]
  let _ ← validate "live across call" direct
  let indirect := linear (sign [.Xptr, .Xint]) [1, 2]
    [(.Icall callSign (.inl (positiveOf 1)) [positiveOf 2] (positiveOf 3)),
     operation .Osub [2, 3] 2, ret 2]
  let _ ← validate "indirect call" indirect
  for op in [X86.Op.operation.Odiv, .Odivu, .Omod, .Omodu, .Oshl, .Oshr, .Oshru, .Osub] do
    let _ ← validate "fixed/two-address constraint"
      (linear (sign [.Xint, .Xint]) [1, 2] [operation op [1, 2] 2, ret 2])
  for op in [X86.Op.operation.Odivl, .Odivlu, .Omodl, .Omodlu, .Osubl] do
    let _ ← validate "long fixed/two-address constraint"
      (linear (sign [.Xlong, .Xlong] .Xlong) [1, 2] [operation op [1, 2] 2, ret 2])
  for op in [X86.Op.operation.Oshll, .Oshrl, .Oshrlu] do
    let _ ← validate "long variable shift"
      (linear (sign [.Xlong, .Xint] .Xlong) [1, 2] [operation op [1, 2] 1, ret 1])
  checkParallel [.R .AX, .R .CX, .R .DX] [.R .CX, .R .DX, .R .AX]
  checkParallel [.S .Local (number 0) .Tint, .S .Local (number 1) .Tint, .S .Local (number 2) .Tint]
    [.S .Local (number 1) .Tint, .S .Local (number 2) .Tint, .S .Local (number 0) .Tint]
  checkParallel [.R .X0, .R .X1] [.R .X1, .R .X0]

def testBuiltins : Except String Unit := do
  let stack := builtin_arg.BA_addrstack (Ptrofs.repr (number 64))
  for size in [16, 128] do
    for arguments in [[.BA (positiveOf 1), .BA (positiveOf 2)],
        [.BA (positiveOf 1), .BA (positiveOf 1)], [stack, .BA (positiveOf 1)],
        [.BA (positiveOf 1), stack], [stack, stack]] do
      let source := linear (sign [.Xptr, .Xptr]) [1, 2]
        [(.Ibuiltin (.EF_memcpy (number size) (number 8)) arguments .BR_none), integer 0 3, ret 3]
      let _ ← validate "memcpy placement" source
  let variadic := { sign [.Xptr] with sig_cc := { cc_default with cc_vararg := some (number 1) } }
  let vaStart := .EF_builtin (text "__builtin_va_start") (sign [.Xptr] .Xvoid)
  let _ ← validate "va_start" (linear variadic [1]
    [(.Ibuiltin vaStart [.BA (positiveOf 1)] .BR_none), integer 0 2, ret 2])
  let annotations := linear (sign []) []
    ((List.range 30).map (fun index => integer index (index + 1)) ++ [annotation ((List.range 30).map (· + 1)), ret 1])
  let (target, _) ← validate "large annotation" annotations
  require ((PTree.elements target.fn_code).any fun (_, block) => block.any fun
    | .Lbuiltin (.EF_annot ..) arguments _ => arguments.length == 30 &&
        (params_of_builtin_args arguments).any (fun | .S .. => true | _ => false)
    | _ => false) "large annotation did not use permitted stack locations"

/-- Inline assembly over registers `1..count` (or `float` registers), optionally
with result register `count + 1`, all operands live again afterwards. `extra`
argument registers repeat earlier ones. -/
def inlineAsm (count : Nat) (float : Bool := false) (result : Bool := false)
    (clobbers : List String := []) (extra : List Nat := []) : RTL.function :=
  let type : xtype := if float then .Xfloat else .Xint
  let registers := (List.range count).map (· + 1) ++ extra
  let define := fun index => if float then floating index else integer index index
  let asm : RTL.node → RTL.instruction :=
    .Ibuiltin (.EF_inline_asm (text "nop") (sign (registers.map fun _ => type)
        (if result then type else .Xvoid)) (clobbers.map text))
      (registers.map fun index => .BA (positiveOf index))
      (if result then .BR (positiveOf (count + 1)) else .BR_none)
  let after := (List.range count).map fun index =>
    operation (if float then .Oaddf else .Osub) [1, index + 1] 1
  linear (sign [] type) [] ((List.range count).map (fun index => define (index + 1)) ++
    [asm] ++ after ++ [ret 1])

/-- Two single-predecessor arms each feed the same parameter to inline assembly that clobbers
every integer register but one, a different one in each arm. Every statement fits
(`builtinFits`), but the parameter conflicts with all 15 integer registers, so it is spilled. The
reload placed before the branch must not be reused by both statements. -/
def asmBranches : RTL.function :=
  let integerNames := ["RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "R8", "R9", "R10", "R11",
    "R12", "R13", "R14", "R15"]
  let asm (keep : String) (next : Nat) : RTL.instruction :=
    .Ibuiltin (.EF_inline_asm (text "nop") (sign [.Xint] .Xvoid)
        ((integerNames.filter (· != keep)).map text))
      [.BA (positiveOf 1)] .BR_none (positiveOf next)
  let code : List (Nat × RTL.instruction) := [
    (1, .Icond (.Ccompimm .Ceq Int.zero) [positiveOf 1] (positiveOf 2) (positiveOf 3)),
    (2, asm "RAX" 4), (3, asm "RCX" 4), (4, .Ireturn none)]
  { fn_sig := sign [.Xint] .Xvoid, fn_params := [positiveOf 1], fn_stacksize := number 0
    fn_entrypoint := positiveOf 1
    fn_code := code.foldl (fun code (node, instruction) => PTree.set (positiveOf node) instruction code)
      (PTree.empty RTL.instruction) }

/-- RTL self-moves `x := x` in a loop, under pressure: splitting gives each definition its use's
range, so `makeBlock` drops the move, and reload temporaries of spilled `x` reach the next block
through it. The annotation must not treat the self-move as a lost definition. -/
def selfMoves : RTL.function :=
  let count := 20
  let header := count + 1
  let constants : List (Nat × RTL.instruction) := (List.range count).map fun index =>
    (index + 1, .Iop (.Ointconst (Lib.Integers.Int.repr (number (index + 1)))) []
      (positiveOf (index + 1)) (positiveOf (index + 2)))
  let body : List (Nat × RTL.instruction) := (List.range count).flatMap fun index =>
    let base := header + 3 * index
    let x := positiveOf (index + 1)
    [(base + 1, .Iop .Osub [positiveOf 50, x] (positiveOf 50) (positiveOf (base + 2))),
     (base + 2, .Iop .Omove [x] x (positiveOf (base + 3))),
     (base + 3, .Iop .Omul [positiveOf 50, x] (positiveOf 50) (positiveOf (base + 4)))]
  let exit := header + 3 * count + 1
  let code : List (Nat × RTL.instruction) :=
    [(200, .Iop (.Ointconst (Lib.Integers.Int.repr (number 7))) [] (positiveOf 50) (positiveOf 1))] ++
    constants ++ [(header, .Inop (positiveOf (header + 1)))] ++ body ++
    [(exit, .Icond (.Ccompimm .Cne Int.zero) [positiveOf 50] (positiveOf header)
        (positiveOf (exit + 1))),
     (exit + 1, .Ireturn (some (positiveOf 50)))]
  { fn_sig := sign [] .Xint, fn_params := [], fn_stacksize := number 0
    fn_entrypoint := positiveOf 200
    fn_code := code.foldl (fun code (node, instruction) => PTree.set (positiveOf node) instruction code)
      (PTree.empty RTL.instruction) }

def testSelfMoves : Except String Unit := do
  let _ ← validate "self-moves under pressure in a loop" selfMoves

/-- A well-typed RTL builtin with a `BR_splitlong` result (selection never emits one). The
allocator accepts it, but the validator rejects every RTL `BR_splitlong` result
(`remove_equations_builtin_res`, as upstream), so `regalloc_complete` assumes `SimpleBuiltins`. -/
def splitlongResult : RTL.function :=
  { fn_sig := sign [.Xlong] .Xint, fn_params := [positiveOf 1], fn_stacksize := number 0
    fn_entrypoint := positiveOf 1
    fn_code := PTree.set (positiveOf 2) (.Ireturn (some (positiveOf 2)))
      (PTree.set (positiveOf 1) (.Ibuiltin (.EF_vload .Mint32) [.BA (positiveOf 1)]
          (.BR_splitlong (.BR (positiveOf 2)) (.BR (positiveOf 3))) (positiveOf 2))
        (PTree.empty RTL.instruction)) }

def testSplitlongResult : Except String Unit := do
  let name := "builtin with a BR_splitlong result"
  let types ← match RTLtyping.type_function Prototype.cfg splitlongResult with
    | .OK types => pure types
    | .Error errors => throw (name ++ ": typing: " ++ Prototype.errorText errors)
  let (target, _) ← (allocate Prototype.cfg {} splitlongResult).mapError (name ++ ": " ++ ·)
  match Allocation.check_function true Prototype.cfg splitlongResult target types with
  | .OK () => throw s!"{name}: the validator now accepts it; revisit SimpleBuiltins"
  | .Error _ => pure ()

def testAsmBranches : Except String Unit := do
  let _ ← validate "inline asm in both arms of a branch" asmBranches

def testInlineAsmFits : Except String Unit := do
  let reserved : AllocationContext := { reserved := integerRemaining }
  let accepted : List (String × RTL.function × AllocationContext) := [
    ("15 integer arguments", inlineAsm 15, {}),
    ("9 integer arguments, 6 reserved", inlineAsm 9, reserved),
    ("16 float arguments", inlineAsm 16 (float := true), {}),
    ("15 integer arguments and a result", inlineAsm 15 (result := true), {}),
    ("16 float arguments and a result", inlineAsm 16 (float := true) (result := true), {}),
    ("13 integer arguments, 2 clobbers", inlineAsm 13 (clobbers := ["RAX", "R11"]), {}),
    ("8 arguments, reserved and pool clobber", inlineAsm 8 (clobbers := ["RBX", "RAX"]), reserved),
    ("15 distinct of 17 arguments", inlineAsm 15 (extra := [1, 7]), {}),
    ("15 integer arguments, float clobbers", inlineAsm 15 (clobbers := ["XMM0", "XMM1"]), {})]
  for (name, source, context) in accepted do
    let _ ← validate ("inline asm " ++ name) source context
  let rejected : List (String × RTL.function × AllocationContext × String) := [
    ("16 integer arguments", inlineAsm 16, {}, "needs 16 integer registers but only 15"),
    ("10 integer arguments, 6 reserved", inlineAsm 10, reserved, "needs 10 integer registers but only 9"),
    ("17 float arguments", inlineAsm 17 (float := true), {}, "needs 17 floating-point registers but only 16"),
    ("14 integer arguments, 2 clobbers", inlineAsm 14 (clobbers := ["RAX", "R11"]), {},
      "needs 16 integer registers but only 15"),
    ("9 arguments, reserved and pool clobber", inlineAsm 9 (clobbers := ["RBX", "RAX"]), reserved,
      "needs 10 integer registers but only 9")]
  for (name, source, context, expected) in rejected do
    match allocate Prototype.cfg context source with
    | .ok _ => throw s!"inline asm {name}: accepted beyond the register file"
    | .error message =>
        require ((message.splitOn expected).length > 1)
          s!"inline asm {name}: unexpected error: {message}"

def testReloadReuse : Except String Unit := do
  -- Variables sit above the machine registers, as in real allocator input; an index that names
  -- a machine register outside AX, CX and DX would make the block clear its reload equations.
  let base := X86.Machregs.all_mregs.length
  let variables := Array.replicate (base + 3) { type := typ.Tint }
  let (a, b, c) := (base, base + 1, base + 2)
  let function : XFunction := {
    signature := sign [], stacksize := number 0, variables, entry := 0
    blocks := #[{
      source := positiveOf 1
      instructions := [.op .Osub [a, b] c, .branch (positiveOf 2)]
      successors := [1] }, {
      source := positiveOf 2
      instructions := [.op .Osub [a, b] c, .op .Osub [a, b] c, .ret [c]]
      predecessors := [0] }] }
  let (_, reused) ← insertSpills function (setOfList [b]) 1
  let (_, reduced) ← insertSpills function (setOfList [b]) 21
  require (reused >= 2 && reduced < reused) "reload reuse or progressive reduction failed"

def testDegreeCache : Except String Unit := do
  let source := pressure 35 false
  let types ← match RTLtyping.type_function Prototype.cfg source with
    | .OK types => pure types
    | .Error _ => throw "degree cache fixture typing"
  let function ← buildXTL Prototype.cfg source types
  let live ← analyzeLiveness function
  let graph := buildInterference Prototype.cfg function live
  let mut state := initialColoring {} function graph
  for _ in [:300] do
    for index in state.active.toList do
      require (degree {} function state index == uncachedDegree {} function state index) "stale interference degree"
    if let some move := state.workMoves.toList.head? then
      state := coalesceMove {} function move state
    else if let some index := state.active.toList.head? then
      state := removeNode {} function index (freezeMoves {} function index state)
    else break
  require state.active.isEmpty "degree cache fixture did not drain"

def checkDegrees (function : XFunction) (state : ColoringState) : Except String Unit := do
  for index in [:function.variables.size + 3] do
    require (IndexSetCache.contains state.active state.activeCache index == state.active.contains index)
      "active membership cache differs from ordered set"
  for index in state.graph.present.toList do
    if state.active.contains index || (precolored function index && registerNode function index) then
      require (degree {} function state index == uncachedDegree {} function state index)
        ("stale interference degree at " ++ toString index)
    require (hasPendingMoves state index == !(pendingMoves state index).isEmpty)
      "pending-move predicate changed"

def checkCoalescingCriteria (function : XFunction) (state : ColoringState)
    (context : AllocationContext := {}) : Except String Unit := do
  for left in state.graph.present.toList do
    for right in state.graph.present.toList do
      let capacity := nodeCapacity context function state left
      let leftAdjacent := adjacent context function state left
      let rightAdjacent := adjacent context function state right
      let high := (setUnion leftAdjacent rightAdjacent).foldl (fun count neighbor =>
        let adjustment := if leftAdjacent.contains neighbor && rightAdjacent.contains neighbor then 1 else 0
        if precolored function neighbor || degree context function state neighbor - adjustment >= capacity
          then count + 1 else count) 0
      require (briggs context function state left right == (high < capacity)) "Briggs criterion changed"
      let conservative := rightAdjacent.toList.all fun neighbor =>
        let edge := (state.graph.adjacency[left]?.getD {}).contains neighbor
        if precolored function neighbor then precolored function left || edge
        else degree context function state neighbor < capacity || edge
      require (george context function state left right == conservative) "George criterion changed"

def enableMovesReference (indices : IndexSet) (state : ColoringState) : ColoringState :=
  indices.foldl (fun state index =>
    (state.nodeMoves[index]?.getD {}).foldl (fun state move =>
      if state.activeMoves.contains move then
        { state with activeMoves := state.activeMoves.erase move, workMoves := state.workMoves.insert move }
      else state) state) state

def combineNodesReference (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) : ColoringState := Id.run do
  let previous := state
  let mut state := state
  let neighbors := state.graph.adjacency[right]?.getD {}
  let mut graph := state.graph
  for neighbor in neighbors.toList do
    graph := { graph with adjacency := graph.adjacency.set! neighbor ((graph.adjacency[neighbor]?.getD {}).erase right) }
    if neighbor != left then graph := graphEdge left neighbor graph
  for neighbor in (graph.preferences[right]?.getD {}).toList do
    graph := { graph with preferences := graph.preferences.set! neighbor ((graph.preferences[neighbor]?.getD {}).erase right) }
    if neighbor != left then graph := graphPreference left neighbor graph
  let leftCost := graph.costs[left]?.getD {}
  let rightCost := graph.costs[right]?.getD {}
  graph := { graph with costs := graph.costs.set! left {
    amount := leftCost.amount + rightCost.amount
    accesses := leftCost.accesses + rightCost.accesses
    unspillable := leftCost.unspillable || rightCost.unspillable
    stackOnly := leftCost.stackOnly || rightCost.stackOnly } }
  let combinedMoves := setUnion (state.nodeMoves[left]?.getD {}) (state.nodeMoves[right]?.getD {})
  state := { state with
    graph
    parents := state.parents.set! right left
    active := state.active.erase right
    activeCache := IndexSetCache.empty (state.active.erase right)
    nodeMoves := state.nodeMoves.set! left combinedMoves
    coalesced := state.coalesced + 1 }
  state := enableMovesReference (neighbors.insert left) state
  let affected := (neighbors.insert left).insert right
  let degrees := neighbors.foldl (fun degrees neighbor =>
    if neighbor == left || neighbor == right then degrees else
      let oldClass := nodeClass function previous.graph neighbor
      let newClass := nodeClass function state.graph neighbor
      let removedRight := if countsNeighbor context function previous oldClass right then 1 else 0
      let removedLeft := if (previous.graph.adjacency[neighbor]?.getD {}).contains left &&
          countsNeighbor context function previous oldClass left then 1 else 0
      let addedLeft := if countsNeighbor context function state newClass left then 1 else 0
      degrees.set! neighbor (degree context function previous neighbor - removedRight - removedLeft + addedLeft))
      state.degrees
  state := { state with degrees }
  let degrees := (setOfList [left, right]).foldl (fun degrees index =>
    degrees.set! index (uncachedDegree context function state index)) state.degrees
  state := { state with degrees }
  return refreshNodes context function affected state

def coloringStateKey (state : ColoringState) :=
  (state.graph.adjacency.map (fun indices => indices.toList), state.graph.preferences.map (fun indices => indices.toList),
   state.graph.costs.map (fun cost => (cost.amount, cost.accesses, cost.unspillable, cost.stackOnly)),
   state.graph.present.toList, state.parents, state.active.toList, state.simplify.toList,
   state.freeze.toList, state.spill.toList, state.moves, state.nodeMoves.map (fun indices => indices.toList),
   state.workMoves.toList, state.activeMoves.toList, state.stack, state.coalesced, state.degrees)

def checkCombine (context : AllocationContext) (function : XFunction)
    (left right : Nat) (state : ColoringState) : Except String Unit := do
  require (coloringStateKey (combineNodes context function left right state) ==
      coloringStateKey (combineNodesReference context function left right state))
    "coalescing ownership rewrite changed state"

def classifyReference (context : AllocationContext) (function : XFunction)
    (index : Nat) (state : ColoringState) : ColoringState :=
  let state := { state with
    simplify := state.simplify.erase index
    freeze := state.freeze.erase index
    spill := state.spill.erase index }
  if !state.active.contains index then state
  else if degree context function state index >= nodeCapacity context function state index then
    { state with spill := state.spill.insert index }
  else if hasPendingMoves state index then
    { state with freeze := state.freeze.insert index }
  else { state with simplify := state.simplify.insert index }

def testClassification : Except String Unit := do
  for count in [0, 1, 17, 65] do
    for seed in [:12] do
      let variables := (List.range count).toArray.map fun index =>
        ({ type := if index % 3 == 1 then .Tfloat else .Tint
           fixed := if index == 0 then some (.R .AX)
             else if index == 1 then some (.R .X0)
             else if index == 2 then some (.S .Local (number 0) .Tint) else none } : Variable)
      let function : XFunction := {
        signature := sign [], stacksize := number 0, variables, blocks := #[], entry := 0 }
      let indices := List.range (count + 3)
      let setWhere := fun predicate => setOfList (indices.filter predicate)
      let active := setWhere fun index => index % 5 != seed % 5
      for width in [0, count / 2, count + 3] do
        let state : ColoringState := {
          graph := {
            adjacency := Array.replicate count (setWhere fun index => index % 2 == seed % 2)
            preferences := #[]
            costs := indices.toArray.map fun index => { stackOnly := index % 7 == seed % 7 } }
          parents := #[], active, activeCache := IndexSetCache.ofSet active width
          nodeMoves := indices.toArray.map fun index => setOfList [index, index + 1]
          workMoves := setWhere fun index => index % 3 == seed % 3
          activeMoves := setWhere fun index => index % 7 == seed % 7
          simplify := setWhere fun index => index % 2 == seed % 2
          freeze := setWhere fun index => index % 3 == seed % 3
          spill := setWhere fun index => index % 4 == seed % 4
          degrees := (List.range (count / 2)).toArray.map fun index => index % 20 }
        for context in [({} : AllocationContext), { reserved := integerRemaining }] do
          for index in [:count + 5] do
            require (coloringStateKey (classify context function index state) ==
                coloringStateKey (classifyReference context function index state))
              "worklist classification changed state"

def testMoveActivation : Except String Unit := do
  let setWhere := fun (count : Nat) (predicate : Nat → Bool) =>
    (List.range count).foldl (fun result index =>
      if predicate index then result.insert index else result) ({} : IndexSet)
  for nodeCount in [0, 1, 4, 17, 65] do
    for moveCount in [0, 1, 4, 19, 64, 127] do
      for seed in [:12] do
        let nodeMoves := (List.range nodeCount).toArray.map fun index =>
          setWhere moveCount (fun move => (move * 13 + index * 7 + seed) % 17 < seed + 1)
        let state : ColoringState := {
          graph := { adjacency := #[], preferences := #[], costs := #[] }
          parents := #[], active := {}, nodeMoves
          activeMoves := setWhere (moveCount + 3) (fun move => move % (seed + 1) == 0)
          workMoves := setWhere (moveCount + 3) (fun move => (move + seed) % 3 == 0) }
        for indices in [{}, setWhere (nodeCount + 2) (fun _ => true),
            setWhere (nodeCount + 2) (fun index => index % 3 == seed % 3)] do
          require (coloringStateKey (enableMoves indices state) ==
              coloringStateKey (enableMovesReference indices state))
            "move reactivation changed state"

def testCoalescingDegrees : Except String Unit := do
  for seed in [:12] do
    let variables := (List.range 28).toArray.map fun index =>
      ({ type := if index % 3 == 1 then .Tfloat else .Tint
         fixed := if index == 0 then some (.R .AX)
           else if index == 1 then some (.R .X0)
           else if index == 2 then some (.S .Local (number 0) .Tint) else none } : Variable)
    let function : XFunction := {
      signature := sign [], stacksize := number 0, variables, blocks := #[], entry := 0 }
    let mut graph : Interference := {
      adjacency := Array.replicate variables.size {}
      preferences := Array.replicate variables.size {}
      costs := (List.range variables.size).toArray.map fun index =>
        { amount := index + 1, stackOnly := index > 2 && index % 7 == 0 } }
    for left in [:variables.size] do
      graph := graphTouch left graph
      for right in [:left] do
        if (left * 17 + right * 13 + seed) % 7 < seed % 5 then
          graph := graphEdge left right (graphEdge left right graph)
        else graph := graphPreference left right graph
    let mut state := initialColoring {} function graph
    checkDegrees function state
    checkCoalescingCriteria function state
    for left in [0, 1, 2, 5, 17, 27] do
      for right in [0, 1, 2, 5, 17, 27] do
        checkCombine {} function left right state
    for fixed in [0, 1] do
      if let some right := state.active.toList.find? fun right =>
          registerNode function right &&
          nodeClass function state.graph fixed == nodeClass function state.graph right &&
          !(state.graph.adjacency[fixed]?.getD {}).contains right then
        checkCombine {} function fixed right state
        state := combineNodes {} function fixed right state
        checkDegrees function state
    for _ in [:variables.size] do
      if let some left := state.active.min? then
        let partner := state.active.toList.find? fun right =>
          left != right && nodeClass function state.graph left == nodeClass function state.graph right &&
            !(state.graph.adjacency[left]?.getD {}).contains right
        if let some right := partner then
          checkCombine {} function left right state
          state := combineNodes {} function left right state
        else state := removeNode {} function left (freezeMoves {} function left state)
        checkDegrees function state
      else break
    require state.active.isEmpty "synthetic degree fixture did not drain"

def testCoalescingThresholds : Except String Unit := do
  for density in [0, 1, 4, 8, 12, 16, 17] do
    let variables := (List.range 64).toArray.map fun index =>
      ({ type := if index % 3 == 1 then .Tfloat else .Tint
         fixed := if index == 0 then some (.R .AX)
           else if index == 1 then some (.R .X0)
           else if index == 2 then some (.S .Local (number 0) .Tint) else none } : Variable)
    let function : XFunction := {
      signature := sign [], stacksize := number 0, variables, blocks := #[], entry := 0 }
    let mut graph : Interference := {
      adjacency := Array.replicate variables.size {}
      preferences := Array.replicate variables.size {}
      costs := (List.range variables.size).toArray.map fun index =>
        { amount := index + 1, stackOnly := index > 2 && index % 11 == 0 } }
    for left in [:variables.size] do
      graph := graphTouch left graph
      for right in [:left] do
        if (left * 19 + right * 13) % 17 < density then
          graph := graphEdge left right graph
    let state := initialColoring {} function graph
    checkCoalescingCriteria function state
    checkCoalescingCriteria function state { reserved := integerRemaining }
    let active := state.active.filter (fun index => index % 5 != density % 5)
    let state := { state with active, activeCache := IndexSetCache.empty active, degrees := #[] }
    let degrees := (List.range variables.size).toArray.map (uncachedDegree {} function state)
    checkCoalescingCriteria function { state with degrees }

def testIndexSetCache : Except String Unit := do
  for size in [0, 1, 2, 15, 64, 257] do
    for density in [:5] do
      let indices := setOfList ((List.range (size + 5)).filter fun index => index % 5 < density)
      for width in [0, size / 2, size, size + 10] do
        let mut state : ColoringState := {
          graph := { adjacency := #[], preferences := #[], costs := #[] }
          parents := #[], active := indices, nodeMoves := #[]
          activeCache := IndexSetCache.ofSet indices width }
        for removed in (List.range (size + 5)).reverse ++ [size + 10, 0] do
          for query in [:size + 11] do
            require (IndexSetCache.contains state.active state.activeCache query == state.active.contains query)
              "bounded membership cache changed a query"
          state := { state with
            active := state.active.erase removed
            activeCache := IndexSetCache.erase state.active state.activeCache removed }

def debugInfo (arguments : List (builtin_arg positive)) : RTL.node → RTL.instruction :=
  .Ibuiltin (.EF_debug (positiveOf 1) (positiveOf 100) (arguments.map fun _ => typ.Tint)) arguments .BR_none

def debugRegister (index : Nat) : builtin_arg positive := .BA (positiveOf index)

/-- Debug annotations whose dead operands are dropped by allocator DCE. The validator matches the
retained operands greedily against the source operands (`add_equations_debug_args`), so the
retained list must not let an earlier dead operand capture a later live operand's location. -/
def debugArgumentCases : List (String × RTL.function) :=
  let body (arguments : List (builtin_arg positive)) (result : Nat := 2) :=
    linear (sign []) [] [integer 5 1, integer 7 2, integer 9 3, floating 4, debugInfo arguments,
      operation .Osub [2, 3] 2, ret result]
  [ ("debug dead before live", body [debugRegister 1, debugRegister 2]),
    ("debug live before dead", body [debugRegister 2, debugRegister 1]),
    ("debug dead between live", body [debugRegister 2, debugRegister 1, debugRegister 3]),
    ("debug duplicate live", body [debugRegister 2, debugRegister 2]),
    ("debug dead duplicate before live", body [debugRegister 1, debugRegister 1, debugRegister 2]),
    ("debug dead float before live", body [debugRegister 4, debugRegister 2]),
    ("debug constant between", body [debugRegister 1, .BA_int (Lib.Integers.Int.repr (number 3)), debugRegister 2]),
    ("debug dead addptr before live addptr",
      body [.BA_addptr (debugRegister 1) (debugRegister 4), .BA_addptr (debugRegister 2) (debugRegister 3)]),
    ("debug dead before live addptr",
      body [debugRegister 1, .BA_addptr (debugRegister 2) (debugRegister 3)]),
    ("debug all dead", body [debugRegister 1, debugRegister 4]),
    ("debug dead parameter before live",
      linear (sign [.Xint, .Xint]) [1, 2] [debugInfo [debugRegister 1, debugRegister 2], ret 2]),
    ("debug dead stack slot before live",
      linear (sign []) [] ([integer 5 1] ++ pressureBody 20 false ++
        [debugInfo [debugRegister 1, debugRegister 2, debugRegister 3], operation .Osub [2, 3] 1, ret 1])) ]

def debugArgumentCounts (target : LTL.function) : List Nat :=
  (PTree.elements target.fn_code).flatMap fun (_, block) =>
    block.filterMap fun | .Lbuiltin (.EF_debug ..) arguments _ => some arguments.length | _ => none

def testDebugArguments : Except String Unit := do
  let failures := debugArgumentCases.filterMap fun (name, source) =>
    match validate name source with
    | .ok _ => none
    | .error message => some message
  unless failures.isEmpty do throw (String.intercalate "; " failures)
  -- Retained operands: live prefixes and shape-separated operands survive.
  for (name, expected) in [("debug live before dead", [1]), ("debug dead before live", [0]),
      ("debug dead between live", [1]), ("debug duplicate live", [2]),
      ("debug constant between", [2]), ("debug dead before live addptr", [1]), ("debug all dead", [0])] do
    let some (_, source) := debugArgumentCases.find? (·.1 == name) | throw s!"missing case {name}"
    let (target, _) ← validate name source
    require (debugArgumentCounts target == expected)
      s!"{name}: retained debug operands {debugArgumentCounts target}, expected {expected}"

/-- Regression for `DebugKeys` ("last use"): twenty live values; for each `pk`, `t = t' - pk`,
`debug [pk]`, `t = t - pk`, the last use of `pk`. Before spilling killed a debug annotation's
argument equations, the use after the annotation reused the reload temporary from before it, so a
spilled `pk` was dead at its annotation in the final liveness. Every kept operand must be live. -/
def debugLastUse : RTL.function :=
  let sub := fun a b d => operation .Osub [a, b] d
  let debug := fun r => (RTL.instruction.Ibuiltin (.EF_debug (positiveOf 1) (positiveOf 7) [.Tint])
    [.BA (positiveOf r)] .BR_none : RTL.node → RTL.instruction)
  linear (sign (List.replicate 20 .Xint)) ((List.range 20).map (· + 1))
    ((List.range 20).flatMap (fun m =>
        [sub (if m = 0 then 1 else 99 + m) (m + 1) (100 + m), debug (m + 1), sub (100 + m) (m + 1) (100 + m)]) ++
      [ret 119])

def testDebugLastUse : Except String Unit := do
  let (target, _) ← validate "debug last use" debugLastUse
  require (debugArgumentCounts target == List.replicate 20 1)
    s!"debug last use: retained debug operands {debugArgumentCounts target}"
  let trace ← (BudgetAnnotation.allocateTrace Prototype.cfg {} debugLastUse).mapError
    ("debug last use: " ++ ·)
  for (block, i) in trace.function.blocks.toList.zipIdx do
    for (x, p) in block.instructions.zipIdx do
      if let XInstruction.builtin (.EF_debug ..) xargs _ := x then
        for v in params_of_builtin_args xargs do
          require ((ShapeKeys.liveAt trace i block.instructions p).contains v)
            s!"debug last use: operand v{v} dead at its annotation (block {i}, position {p})"

/-- Clobber-model audit (§1.4): the allocator's interference graph omits three
validator kill sets because no allocated location can occupy them: `FP0`
(`destroyed_by_setstack` for floats), outgoing slots across calls
(`no_caller_saves`) and `AX` for parallel-move sources beside an incoming
getstack. These fixtures stress each case and check the structural facts. -/
def clobberInvariants (name : String) (target : LTL.function) : Except String Unit := do
  for (node, block) in PTree.elements target.fn_code do
    let entry := node == target.fn_entrypoint
    for instruction in (show List LTL.instruction from block) do
      require (!(instructionRegisters instruction).any (regEqual .FP0))
        (name ++ ": allocated code mentions FP0")
      match instruction with
      | .Lgetstack .Incoming .. =>
          require entry (name ++ ": incoming slot read outside the entry block")
      | .Lgetstack .Outgoing .. => throw (name ++ ": outgoing slot read")
      | .Lsetstack _ .Incoming .. => throw (name ++ ": incoming slot written")
      | _ => pure ()
      match instruction with
      | .Lbuiltin _ arguments _ =>
          require (!(params_of_builtin_args arguments).any fun
            | .S .Outgoing .. | .S .Incoming .. => true | _ => false)
            (name ++ ": builtin operand in a frame-interface slot")
      | _ => pure ()

def testClobberModel : Except String Unit := do
  -- Eight integer and ten float parameters: two of each arrive in incoming slots.
  let integers := List.range 8 |>.map (· + 1)
  let floats := List.range 10 |>.map (· + 9)
  let parameterSign := sign (integers.map (fun _ => .Xint) ++ floats.map (fun _ => .Xfloat)) .Xint
  let parameters := integers ++ floats
  -- A permuted call forwarding every parameter, with all parameters live after it.
  let permuted := integers.reverse ++ floats.reverse
  let callSign := sign (permuted.map fun index => if index ≤ 8 then .Xint else .Xfloat) .Xint
  let uses := (integers.drop 1).map (fun index => operation .Osub [1, index] 1) ++
    (floats.drop 1).map (fun index => operation .Oaddf [9, index] 9)
  let forwarding := linear parameterSign parameters
    ([(.Icall callSign (.inr (positiveOf 100)) (permuted.map positiveOf) (positiveOf 30))] ++ uses ++
      [operation .Osub [1, 30] 1, ret 1])
  let (target, _) ← validate "incoming parameters forwarded to stack arguments" forwarding
  clobberInvariants "incoming parameters forwarded" target
  -- Back-to-back calls with outgoing arguments and float values live across both.
  let twice := linear parameterSign parameters
    ([(.Icall callSign (.inr (positiveOf 100)) (permuted.map positiveOf) (positiveOf 30)),
      (.Icall callSign (.inr (positiveOf 101)) (parameters.map positiveOf) (positiveOf 31))] ++ uses ++
      [operation .Osub [30, 31] 30, operation .Osub [1, 30] 1, ret 1])
  let (target, _) ← validate "consecutive calls with outgoing arguments" twice
  clobberInvariants "consecutive calls" target
  -- Float pressure across a call forces float spills (setstack Tfloat, which destroys FP0).
  let floatValues := List.range 24 |>.map (· + 40)
  let floatPressure := linear (sign [.Xint] .Xfloat) [1]
    (floatValues.map floating ++
      [(.Icall (sign [.Xint] .Xint) (.inr (positiveOf 100)) [positiveOf 1] (positiveOf 2))] ++
      (floatValues.drop 1).map (fun index => operation .Oaddf [40, index] 40) ++ [ret 40])
  let (target, _) ← validate "float spills across a call" floatPressure
  clobberInvariants "float spills" target
  require ((PTree.elements target.fn_code).any fun (_, block) => block.any fun
    | .Lsetstack _ .Local _ .Tfloat => true | _ => false) "float pressure did not spill"
  -- Indirect tail call through a parameter, with stack-free register arguments.
  let tailSign := sign [.Xint, .Xint, .Xint] .Xint
  let tail := linear (sign [.Xptr, .Xint, .Xint, .Xint] .Xint) [1, 2, 3, 4]
    [fun _ => .Itailcall tailSign (.inl (positiveOf 1)) [positiveOf 4, positiveOf 2, positiveOf 3]]
  let (target, _) ← validate "indirect tail call" tail
  require ((PTree.elements target.fn_code).any fun (_, block) => block.any fun
    | .Ltailcall _ (.inl register) => !X86.Conventions1.is_callee_save Prototype.cfg register &&
        !regEqual register .AX
    | _ => false) "indirect tail call target is not a caller-save non-AX register"
  -- Ocmp destroys AX and CX while other values stay live; jump-table destruction covered by Ocmp
  -- operands and results that may occupy the destroyed registers.
  let comparisons := linear (sign [.Xint, .Xint, .Xint, .Xint]) [1, 2, 3, 4]
    [operation (.Ocmp (.Ccomp .Clt)) [1, 2] 5, operation (.Ocmp (.Ccomp .Ceq)) [3, 4] 6,
     operation .Osub [5, 6] 5, operation .Osub [5, 1] 5, operation .Osub [5, 2] 5,
     operation .Osub [5, 3] 5, operation .Osub [5, 4] 5, ret 5]
  let (target, _) ← validate "comparisons destroying AX and CX" comparisons
  clobberInvariants "comparisons" target
  -- Inline assembly clobbering every caller-save integer register, with values live across it.
  let clobbers := ["RAX", "RCX", "RDX", "RSI", "RDI", "R8", "R9", "R10", "R11", "ST0"].map text
  let asm := .EF_inline_asm (text "nop") (sign [.Xint] .Xint) clobbers
  let inline := linear (sign [.Xint, .Xint, .Xint, .Xint]) [1, 2, 3, 4]
    [(.Ibuiltin asm [.BA (positiveOf 1)] (.BR (positiveOf 5))),
     operation .Osub [5, 1] 5, operation .Osub [5, 2] 5, operation .Osub [5, 3] 5,
     operation .Osub [5, 4] 5, ret 5]
  let (target, _) ← validate "inline assembly clobbers" inline
  clobberInvariants "inline assembly" target
  let destroyed := X86.Machregs.destroyed_by_clobber clobbers
  require ((PTree.elements target.fn_code).all fun (_, block) => block.all fun
    | instruction@(.Lbuiltin (.EF_inline_asm ..) _ _) =>
        !(instructionRegisters instruction).any fun register => destroyed.any (regEqual register)
    | _ => true) "inline assembly operand placed in a clobbered register"

/-- Hand-written LTL that the allocation validator's type checks cannot see
(on x86-64 every register has type `Tany64`) but Asmgen rejects: each case
must fail `AsmgenReady` and be rejected downstream. -/
def testAsmgenReadyRejects : Except String Unit := do
  let sig : signature := sign []
  let single (instruction : LTL.instruction) : LTL.function :=
    { fn_sig := sig, fn_stacksize := .Z0, fn_entrypoint := positiveOf 1
      fn_code := PTree.set (positiveOf 1) [instruction, .Lreturn] (PTree.empty LTL.bblock) }
  let cases : List (String × LTL.instruction) := [
    ("two-address result differs from first operand", .Lop .Osub [.AX, .BX] .CX),
    ("integer operation into an SSE register", .Lop .Oneg [.X0] .X0),
    ("division operand outside AX", .Lop .Odiv [.BX, .CX] .AX),
    ("shift count outside CX", .Lop .Oshl [.AX, .DX] .AX),
    ("move across register classes", .Lop .Omove [.AX] .X1),
    ("integer reload into an SSE register", .Lgetstack .Local (.Zpos (positiveOf 1)) .Tint .X2),
    ("float load into an integer register",
      .Lload .Mfloat64 (.Aindexed .Z0) [.AX] .BX)]
  for (name, instruction) in cases do
    let target := single instruction
    if AsmgenReady.AsmgenReady Prototype.cfg target then
      throw s!"AsmgenReady accepted: {name}"
    if (checkAsmgenReady name target |>.toOption).isSome then
      throw s!"downstream accepted: {name}"

/-- The Lean restatement of the bridge's `check_builtin` agrees with the
bridge's own placement fixtures (`bridge.ml`, `test_builtin_placement`). -/
def testBridgeCompat : Except String Unit := do
  let rs (text : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
    text.toUTF8.toList.foldr .String .EmptyString
  let sig : signature := sign []
  let reg (r : X86.Asm.ireg) : builtin_arg X86.Asm.preg := .BA (.IR r)
  let stack : builtin_arg X86.Asm.preg := .BA_addrstack Ptrofs.zero
  let offset (r : X86.Asm.ireg) : builtin_arg X86.Asm.preg :=
    .BA_addptr (reg r) (.BA_long (Int64.repr (.Zpos (positiveOf 8))))
  let memcpy (size : Nat) : external_function := .EF_memcpy (.Zpos (positiveOf size)) (.Zpos (positiveOf 8))
  let vaStart : external_function := .EF_builtin (rs "__builtin_va_start") sig
  let cases : List (Bool × Bool × external_function × List (builtin_arg X86.Asm.preg) ×
      builtin_res X86.Asm.preg) := [
    (true, true, memcpy 16, [reg .RAX, reg .RDX], .BR_none),
    (true, true, memcpy 16, [stack, reg .RAX], .BR_none),
    (true, true, memcpy 16, [reg .RAX, stack], .BR_none),
    (true, true, memcpy 16, [stack, stack], .BR_none),
    (false, true, memcpy 16, [reg .RCX, reg .RDX], .BR_none),
    (true, true, memcpy 128, [reg .RDI, reg .RSI], .BR_none),
    (true, true, memcpy 128, [stack, reg .RDI], .BR_none),
    (true, true, memcpy 128, [reg .RDI, stack], .BR_none),
    (true, true, memcpy 128, [offset .RDI, offset .RSI], .BR_none),
    (false, true, memcpy 128, [reg .RSI, stack], .BR_none),
    (false, true, memcpy 128, [reg .RDI, reg .RDI], .BR_none),
    (true, true, vaStart, [reg .RDX], .BR_none),
    (false, true, vaStart, [reg .RAX], .BR_none),
    (false, false, vaStart, [reg .RDX], .BR_none),
    (false, true, .EF_vstore .Many64, [reg .RAX, reg .RDX], .BR_none),
    (false, true, .EF_vload .Mint32, [.BA_int Int.zero], .BR (.IR .RAX)),
    (false, true, .EF_builtin (rs "__builtin_sqrt") sig, [reg .RAX], .BR (.IR .RAX)),
    (true, true, .EF_builtin (rs "__builtin_sqrt") sig, [.BA (.FR .XMM0)], .BR (.FR .XMM1)),
    (true, true, .EF_annot (positiveOf 1) (rs "test") (List.replicate 8 .Tint),
      List.replicate 8 (.BA_loadstack .Mint32 Ptrofs.zero), .BR_none)]
  for (index, (expected, variadic, ef, args, res)) in cases.zipIdx.map (fun (c, i) => (i, c)) do
    unless BridgeCompat.builtinCompatible variadic ef args res == expected do
      throw s!"bridge compatibility case {index} disagrees with bridge.ml"

/-- An annotation whose result is an RTL register, under enough integer pressure that the
result would otherwise be the cheapest value to leave on the stack. LTL builtin results must be
registers, so `requiresRegister` covers annotation and debug results. -/
def annotationResultPressure (count : Nat) (debug : Bool) : RTL.function :=
  let constants := (List.range count).map fun index => integer (index + 1) (index + 1)
  let reductions := (List.range (count - 1)).map fun index => operation .Osub [1, index + 2] 1
  let ef := if debug then .EF_debug (positiveOf 1) (positiveOf 100) [] else
    .EF_annot (positiveOf 1) (text "annotation result") []
  linear (sign [] .Xint) [] (constants ++ [.Ibuiltin ef [] (.BR (positiveOf 100))] ++
    reductions ++ [ret 1])

def testAnnotationResults : Except String Unit := do
  for count in [15, 16] do
    for debug in [false, true] do
      let _ ← validate s!"annotation result {count} {debug}" (annotationResultPressure count debug)

/-- A float cycle that saves the float temporary while it holds a single-precision value: the
save slot must hold any value (`Tany64`), or the validator rejects the moves. -/
def testParallelSaveType : Except String Unit := do
  let sources := [loc.R .X0, .S .Local (number 0) .Tsingle, .S .Local (number 2) .Tsingle]
  let destinations := [loc.S .Local (number 0) .Tsingle, .S .Local (number 2) .Tsingle, .R .X0]
  let (code, _) ← resolveParallelMoves sources destinations .R11 .X15 4
  checkParallel sources destinations
  let moves := (Allocation.extract_moves_ext [] code).1
  let env : RTLtyping.regenv := fun _ => .Tsingle
  for (destination, index) in destinations.zip [1, 2, 3] do
    let equations := Allocation.add_equation
      { ekind := .Full, ereg := positiveOf index, eloc := destination } Allocation.empty_eqs
    require (Allocation.track_moves env moves equations).isSome
      "parallel move save slot cannot hold a single-precision value"

/-- A float cycle between two stack slots: breaking it saves the float temporary into a `Tany64`
slot, and the copy out of that slot into a `Tfloat` slot must go through a float register (an
integer one would give an `Lsetstack` Asmgen rejects). -/
def testParallelSaveCopyClass : Except String Unit := do
  let sources := [loc.S .Local (number 0) .Tfloat, .S .Local (number 2) .Tfloat]
  let destinations := [loc.S .Local (number 2) .Tfloat, .S .Local (number 0) .Tfloat]
  let (code, _) ← resolveParallelMoves sources destinations .R11 .X15 4
  checkParallel sources destinations
  require (code.any fun
      | .Lsetstack _ _ _ .Tany64 => true
      | _ => false) "parallel move float cycle no longer exercises the save slot"
  for instruction in code do
    match instruction with
    | .Lsetstack register _ _ type | .Lgetstack _ _ type register =>
        require (type == .Tany64 || machineClass register == registerClass type)
          "parallel move copies a stack value through a register of the wrong class"
    | _ => pure ()
  let moves := (Allocation.extract_moves_ext [] code).1
  let env : RTLtyping.regenv := fun _ => .Tfloat
  for (destination, index) in destinations.zip [1, 2] do
    let equations := Allocation.add_equation
      { ekind := .Full, ereg := positiveOf index, eloc := destination } Allocation.empty_eqs
    require (Allocation.track_moves env moves equations).isSome
      "parallel move float cycle cannot be tracked"

def testParallelCycleAnyClass : Except String Unit := do
  -- A float value in a `Tany64` colour slot swapped with a float register: the cycle break must
  -- route through the float temporary, never `Lop Omove` between register classes.
  let sources := [loc.S .Local (number 0) .Tany64, .R .X0]
  let destinations := [loc.R .X0, .S .Local (number 0) .Tany64]
  let (code, _) ← resolveParallelMoves sources destinations .R11 .X15 4
  checkParallel sources destinations
  for instruction in code do
    match instruction with
    | .Lop .Omove [source] destination =>
        require (machineClass source == machineClass destination)
          "parallel move cycle copies a float through the integer temporary"
    | _ => pure ()

/-- A `Tany64` colour slot (two coalesced copy sources of different classes share it) feeding a
float and an integer register while in a cycle: no single register temporary suits both, so
the cycle break saves the slot to a fresh `Tany64` save slot instead, and every load out of it
targets its destination register directly. -/
def testParallelCycleAnyMixed : Except String Unit := do
  let any0 := loc.S .Local (number 0) .Tany64
  let sources := [any0, any0, .R .X0]
  let destinations := [loc.R .X0, .R .AX, any0]
  let (code, next) ← resolveParallelMoves sources destinations .R11 .X15 4
  checkParallel sources destinations
  require (next ≥ 6) "Tany64 cycle break did not take a save slot"
  require (code.any fun
      | .Lsetstack .R11 .Local offset .Tany64 => offset != number 0
      | _ => false) "Tany64 cycle break no longer saves the slot through the integer temporary"
  for instruction in code do
    match instruction with
    | .Lop .Omove [source] destination =>
        require (machineClass source == machineClass destination)
          "parallel move copies between register classes"
    | .Lgetstack _ _ type register | .Lsetstack register _ _ type =>
        require (type == .Tany64 || machineClass register == registerClass type)
          "parallel move copies a stack value through a register of the wrong class"
    | _ => pure ()

/-- `count` live `Olowlong` pairs. A two-address preference coalesces each `Tlong` source with its
`Tint` result, so under register pressure a type-mixed class lands on a stack slot (in an
intermediate round), which `classTypes` widens to `Tany64`. -/
def mixedBody (count : Nat) : List (RTL.node → RTL.instruction) :=
  let lows := (List.range count).flatMap fun k =>
    [operation (.Olongconst (Int64.repr (.Zpos (positiveOf (k + 8))))) [] (100 + k),
     operation (.Oshllimm (Lib.Integers.Int.repr (number 3))) [100 + k] (100 + k),
     operation .Olowlong [100 + k] (200 + k)]
  let reductions := (List.range (count - 1)).map fun k => operation .Osub [200, 201 + k] 200
  lows ++ reductions ++ [ret 200]

def testMixedSlots : Except String Unit := do
  let reserved : AllocationContext := { reserved := integerRemaining }
  for count in [12, 24] do
    for context in [({} : AllocationContext), reserved] do
      let (target, _) ← validate s!"type-mixed coalescing {count}" (linear (sign []) [] (mixedBody count)) context
      if count == 24 then
        require (stackOperations target > 0) s!"type-mixed coalescing {count} did not spill"

/-- `count` volatile stores whose `BR` results (well-typed, never produced by the pipeline) are
live across a call. Upstream marks these results unspillable; with all callee-saved registers
reserved, or more such results than callee-saved registers, that made allocation fail. -/
def vstoreAcrossCall (count : Nat) : RTL.function :=
  let stores : List (Nat × RTL.instruction) := (List.range count).map fun index =>
    (index + 1, .Ibuiltin (.EF_vstore .Mint32) [.BA (positiveOf 1), .BA (positiveOf 2)]
      (.BR (positiveOf (index + 3))) (positiveOf (index + 2)))
  let call : Nat × RTL.instruction :=
    (count + 1, .Icall (sign [] .Xvoid) (.inr (positiveOf 77)) [] (positiveOf 50)
      (positiveOf (count + 2)))
  let sums : List (Nat × RTL.instruction) := (List.range count).map fun index =>
    (count + 2 + index, .Iop .Osub [positiveOf 2, positiveOf (index + 3)] (positiveOf 2)
      (positiveOf (count + 3 + index)))
  let code := stores ++ [call] ++ sums ++ [(2 * count + 2, .Ireturn (some (positiveOf 2)))]
  { fn_sig := sign [.Xlong, .Xint] .Xint, fn_params := [positiveOf 1, positiveOf 2]
    fn_stacksize := number 0, fn_entrypoint := positiveOf 1
    fn_code := code.foldl (fun code (node, instruction) => PTree.set (positiveOf node) instruction code)
      (PTree.empty RTL.instruction) }

/-- Asmgen expands `EF_vstore` only with a `BR_none` result, so these are not Asmgen-ready; the
allocator and its validator must still accept them. -/
def testVstoreResults : Except String Unit := do
  let _ ← validate "vstore result across a call, 6 reserved" (vstoreAcrossCall 1)
    { reserved := integerRemaining } (asmgen := false)
  let _ ← validate "7 vstore results across a call" (vstoreAcrossCall 7) (asmgen := false)

/-- A non-asm builtin with `count` integer register arguments. -/
def manyArgBuiltin (count : Nat) (external : Bool := false) : RTL.function :=
  let types := (List.range count).map fun _ => xtype.Xint
  let builtin : external_function := if external then .EF_external (text "ext") (sign types .Xvoid)
    else .EF_builtin (text "__builtin_many") (sign types .Xvoid)
  linear (sign [] .Xint) [] ((List.range count).map (fun index => integer index (index + 1)) ++
    [.Ibuiltin builtin ((List.range count).map fun index => .BA (positiveOf (index + 1))) .BR_none,
     ret 1])

/-- `builtinFits` covers every builtin that needs register operands, not only inline assembly:
without it, a builtin with more spilled register arguments than registers left no register for
an unspillable reload temporary. -/
def testBuiltinFits : Except String Unit := do
  let reserved : AllocationContext := { reserved := integerRemaining }
  let _ ← validate "builtin with 15 integer arguments" (manyArgBuiltin 15) (asmgen := false)
  let _ ← validate "builtin with 9 integer arguments, 6 reserved" (manyArgBuiltin 9) reserved
    (asmgen := false)
  let rejected : List (String × RTL.function × AllocationContext × String) := [
    ("16 integer arguments", manyArgBuiltin 16, {}, "needs 16 integer registers but only 15"),
    ("10 integer arguments, 6 reserved", manyArgBuiltin 10, reserved,
      "needs 10 integer registers but only 9"),
    ("external, 16 integer arguments", manyArgBuiltin 16 (external := true), {},
      "needs 16 integer registers but only 15")]
  for (name, source, context, expected) in rejected do
    match allocate Prototype.cfg context source with
    | .ok _ => throw s!"builtin {name}: accepted beyond the register file"
    | .error message =>
        require ((message.splitOn expected).length > 1)
          s!"builtin {name}: unexpected error: {message}"

/-- `__builtin_addl` pins its first four argument positions to `DX`, `AX`, `CX` and `BX`
(`builtinConstraints`), whatever the signature types them as. Here four float registers sit at
the pinned positions, followed by `count` integer registers. The pinned positions occupy four
integer registers, so `builtinDemand` counts them in the integer class by register: by RTL type
they would count as floats, and 15 spilled integer arguments plus the four pinned registers would
compete for 15 integer registers (the D1 counterexample). -/
def pinnedFloatBuiltin (count : Nat) : RTL.function :=
  let types := [xtype.Xfloat, .Xfloat, .Xfloat, .Xfloat] ++ (List.range count).map fun _ => xtype.Xint
  linear (sign [] .Xint) [] ((List.range 4).map (fun index => floating (index + 1)) ++
    (List.range count).map (fun index => integer index (index + 5)) ++
    [.Ibuiltin (.EF_builtin (text "__builtin_addl") (sign types .Xvoid))
      ((List.range (count + 4)).map fun index => .BA (positiveOf (index + 1))) .BR_none,
     ret 5])

def testPinnedDemand : Except String Unit := do
  for (count, needed) in [(11, 15), (15, 19)] do
    let source := pinnedFloatBuiltin count
    let types ← match RTLtyping.type_function Prototype.cfg source with
      | .OK types => pure types
      | .Error errors => throw ("pinned builtin: typing: " ++ Prototype.errorText errors)
    let found := (Lib.Maps.PTree.elements source.fn_code).filterMap fun
      | (_, .Ibuiltin ef args res _) =>
          some (builtinDemand {} types 0 args res (builtinConstraints ef) (destroyed_by_builtin ef)).1
      | _ => none
    require (found == [needed]) s!"pinned builtin {count}: integer demand {found}, expected {needed}"
  match allocate Prototype.cfg {} (pinnedFloatBuiltin 15) with
  | .ok _ => throw "pinned builtin 15: accepted beyond the register file"
  | .error message =>
      require ((message.splitOn "needs 19 integer registers but only 15").length > 1)
        s!"pinned builtin 15: unexpected error: {message}"

/-- 16 float values live across a call (so spilled), then inline assembly reading all 16 and
clobbering `clobbers`, then used. -/
def asmAcrossCall (clobbers : List String) : RTL.function :=
  let registers := (List.range 16).map (· + 1)
  let asm : RTL.node → RTL.instruction :=
    .Ibuiltin (.EF_inline_asm (text "nop") (sign (registers.map fun _ => .Xfloat) .Xvoid)
        (clobbers.map text))
      (registers.map fun index => .BA (positiveOf index)) .BR_none
  let call : RTL.node → RTL.instruction := fun next =>
    .Icall (sign [] .Xvoid) (.inr (positiveOf 77)) [] (positiveOf 50) next
  let after := (List.range 16).map fun index => operation .Oaddf [1, index + 1] 1
  linear (sign [] .Xfloat) [] ((List.range 16).map (fun index => floating (index + 1)) ++
    [call, asm] ++ after ++ [ret 1])

/-- The premise gap "inline asm clobbering ST0 at full float demand": `"ST0"` names `FP0`, an
unreserved float-class register outside the pool, so `builtinFits` (the check `allocate` runs)
accepts 16 float operands with an `"ST0"` clobber and allocation succeeds, but each operand's
reload temporary has 16 competitors against 16 registers. `builtinFitsStrict`, the completeness
premise, counts `FP0` and rejects it. -/
def testST0Gap : Except String Unit := do
  for (name, clobbers, strict) in [("no clobber", ([] : List String), true), ("ST0", ["ST0"], false)] do
    let source := asmAcrossCall clobbers
    let _ ← validate s!"asm across a call, {name}" source (asmgen := false)
    let types ← match RTLtyping.type_function Prototype.cfg source with
      | .OK types => pure types
      | .Error errors => throw ("asm across a call: typing: " ++ Prototype.errorText errors)
    require (builtinFits {} types source) s!"asm across a call, {name}: builtinFits fails"
    require (BuiltinFitsStrict.builtinFitsStrict {} types source == strict)
      s!"asm across a call, {name}: builtinFitsStrict is not {strict}"

/-- Allocate and validate `source`, and require an empty unspillable core in every round's
initial interference graph (`Degenerate`), with no spill pick of an unspillable node. -/
def validateEmptyCore (name : String) (source : RTL.function) (context : AllocationContext)
    (asmgen : Bool := true) : Except String Unit := do
  let _ ← validate name source context (asmgen := asmgen)
  let rounds ← (Demand.measure Prototype.cfg context source).mapError (name ++ ": demand: " ++ ·)
  for round in rounds do
    for stat in round.classes do
      require (stat.initialCore == 0)
        s!"{name}: unspillable core {stat.initialCore} in round {round.round}"
      require stat.spillPicksSpillable
        s!"{name}: spill pick of an unspillable node in round {round.round}"

/-- Two reload temporaries (of 1, 2) live into `arms` jumptable arms; arm `i` reloads function
pointer `10 + i` next to them and calls it with `args` arguments. With call targets reused from an
equation, the targets conflict with every argument register and with each other's propagated
temporaries, building an unspillable clique beyond the register file. -/
def jumpArms (arms args : Nat) : RTL.function := Id.run do
  let longConst := fun (value : Nat) => RTL.instruction.Iop (.Olongconst (Int64.repr (number value))) []
  let mut code : List (Nat × RTL.instruction) :=
    [(1, longConst 1 (positiveOf 1) (positiveOf 2)), (2, longConst 2 (positiveOf 2) (positiveOf 3)),
     (3, .Iop (.Ointconst (Lib.Integers.Int.repr (number 0))) [] (positiveOf 3) (positiveOf 4)),
     (4, longConst 0 (positiveOf 20) (positiveOf 5))]
  for index in [0:arms] do
    code := (5 + index, .Iload .Mint64 (.Aindexed (number (8 * index))) [positiveOf 1]
      (positiveOf (10 + index)) (positiveOf (6 + index))) :: code
  let callH := 5 + arms
  code := (callH, .Icall (sign [] .Xvoid) (.inr (positiveOf 77)) [] (positiveOf 99)
    (positiveOf (callH + 1))) :: code
  code := (callH + 1, .Istore .Mint64 (.Aindexed2 (number 0)) [positiveOf 1, positiveOf 2]
    (positiveOf 1) (positiveOf (callH + 2))) :: code
  let argumentTypes := (List.range args).map fun _ => xtype.Xlong
  let arguments := (List.range args).map fun _ => positiveOf 20
  code := (callH + 2, .Ijumptable (positiveOf 3)
    ((List.range arms).map fun index => positiveOf (100 + 10 * index))) :: code
  for index in [0:arms] do
    let node := 100 + 10 * index
    code := (node, .Istore .Mint64 (.Aindexed2 (number 0)) [positiveOf (10 + index), positiveOf 1]
      (positiveOf 2) (positiveOf (node + 1))) :: code
    code := (node + 1, .Icall (sign argumentTypes .Xvoid) (.inl (positiveOf (10 + index))) arguments
      (positiveOf 98) (positiveOf 1000)) :: code
  code := (1000, .Ireturn (some (positiveOf 20))) :: code
  return { fn_sig := sign [] .Xlong, fn_params := [], fn_stacksize := number 0,
           fn_entrypoint := positiveOf 1,
           fn_code := code.foldl (fun code (node, instruction) =>
             PTree.set (positiveOf node) instruction code) (PTree.empty RTL.instruction) }

/-- A tiny assembler for the branch-tree regressions: statements get consecutive nodes, and
`raw` statements resolve labels. -/
inductive TreeStatement where
  | plain (instruction : RTL.node → RTL.instruction)
  | raw (instruction : (Nat → Nat) → RTL.instruction)
  | label (name : Nat)

def assembleTree (program : List TreeStatement) : RTL.function := Id.run do
  let mut next := 1
  let mut labels : List (Nat × Nat) := []
  let mut nodes : List (Nat × TreeStatement) := []
  for statement in program do
    match statement with
    | .label name => labels := (name, next) :: labels
    | statement => nodes := (next, statement) :: nodes; next := next + 1
  let resolve := fun name => ((labels.find? (·.1 == name)).map (·.2)).getD 1
  let code := nodes.foldl (fun code (node, statement) => match statement with
    | .plain instruction => PTree.set (positiveOf node) (instruction (positiveOf (node + 1))) code
    | .raw instruction => PTree.set (positiveOf node) (instruction resolve) code
    | .label _ => code) (PTree.empty RTL.instruction)
  return { fn_sig := sign [] .Xlong, fn_params := [], fn_stacksize := number 0,
           fn_entrypoint := positiveOf 1, fn_code := code }

/-- Values 1..9 are loaded and then spilled by a call; 20 is zero, 40 an int selector. -/
def treePrologue : List TreeStatement :=
  [.plain (.Iop (.Olongconst (Int64.repr (number 0))) [] (positiveOf 20))] ++
  (List.range 9).map (fun index => .plain (.Iload .Mint64 (.Aindexed (number (8 * index)))
    [positiveOf 20] (positiveOf (index + 1)))) ++
  [.plain (.Iop (.Ointconst (Lib.Integers.Int.repr (number 0))) [] (positiveOf 40)),
   .plain (.Icall (sign [] .Xvoid) (.inr (positiveOf 77)) [] (positiveOf 99))]

def treeStore (base index source : Nat) : TreeStatement :=
  .plain (.Istore .Mint64 (.Aindexed2 (number 0)) [positiveOf base, positiveOf index]
    (positiveOf source))

def treeCall (target args : Nat) (tail : Bool) : List TreeStatement :=
  let types := (List.range args).map fun _ => xtype.Xlong
  let arguments := (List.range args).map fun _ => positiveOf 20
  if tail then [.raw fun _ => .Itailcall (sign types .Xlong) (.inl (positiveOf target)) arguments]
  else [.plain (.Icall (sign types .Xvoid) (.inl (positiveOf target)) arguments (positiveOf 98)),
        .raw fun resolve => .Inop (positiveOf (resolve 9999))]

/-- A depth-3 tree of conditions on the reloads of 1 and 2; each leaf stores next to a reload of
its call target and calls (or tail-calls) it with 6 arguments. -/
def condTree (tail : Bool) : RTL.function := Id.run do
  let mut program := treePrologue
  let leaves := 8
  let child := fun (k : Nat) => if k < leaves then 1000 + k else 2000 + (k - leaves)
  for k in [1:leaves] do
    program := program ++ [.label (1000 + k), .raw fun resolve =>
      .Icond (.Ccompl .Clt) [positiveOf 1, positiveOf 2] (positiveOf (resolve (child (2 * k))))
        (positiveOf (resolve (child (2 * k + 1))))]
  for leaf in [0:leaves] do
    let target := 3 + leaf % 7
    program := program ++ [.label (2000 + leaf), treeStore target 1 2] ++ treeCall target 6 tail
  program := program ++ [.label 9999, .raw fun _ => .Ireturn (some (positiveOf 20))]
  return assembleTree program

/-- Jumptable arms on the selector 40, each a store next to a reloaded call target, then a call
with 6 arguments. -/
def jumpTree (arms : Nat) : RTL.function := Id.run do
  let mut program := treePrologue ++ [treeStore 1 2 1, .raw fun resolve =>
    .Ijumptable (positiveOf 40) ((List.range arms).map fun arm => positiveOf (resolve (3000 + arm)))]
  for arm in [0:arms] do
    let target := 3 + arm % 7
    program := program ++ [.label (3000 + arm), treeStore target 1 2] ++ treeCall target 6 false
  program := program ++ [.label 9999, .raw fun _ => .Ireturn (some (positiveOf 20))]
  return assembleTree program

/-- Call and tailcall targets are reloaded with no equations in scope. Before that, with 6
registers reserved, reusing targets through branch arms built a non-empty unspillable core in
the initial interference graph (`Degenerate` failed), and these functions only allocated because
colouring happened to succeed. Every round must now have an empty unspillable core. -/
def testFreshCallTargets : Except String Unit := do
  let reserved : AllocationContext := { reserved := integerRemaining }
  let cases : List (String × RTL.function) :=
    [("jumpArms 6", jumpArms 6 6), ("jumpArms 8", jumpArms 8 6), ("jumpArms 12", jumpArms 12 6),
     ("cond tree, call", condTree false), ("cond tree, tailcall", condTree true),
     ("jumptable 8 arms", jumpTree 8), ("jumptable 12 arms", jumpTree 12)]
  for (name, source) in cases do
    validateEmptyCore s!"{name}, 6 reserved" source reserved

/-- `count` long values (registers 10..) and a pointer 1 live across a call; then a store through
the pointer (a reload of 1), a builtin taking all the values, and another store reusing the
reload of 1, so its equation crosses the builtin. `extra` values (50..) are defined before the
call and stored afterwards. -/
def builtinCross (count extra : Nat) : RTL.function := Id.run do
  let longConst := fun (value : Nat) => RTL.instruction.Iop (.Olongconst (Int64.repr (number value))) []
  let mut code : List (Nat × RTL.instruction) :=
    [(1, longConst 4096 (positiveOf 1) (positiveOf (if extra > 0 then 300 else 2)))]
  for index in [0:extra] do
    code := (300 + index, longConst (index + 100) (positiveOf (50 + index))
      (positiveOf (if index + 1 == extra then 2 else 301 + index))) :: code
  code := (2, longConst 0 (positiveOf 2) (positiveOf 3)) :: code
  for index in [0:count] do
    code := (3 + index, longConst (index + 7) (positiveOf (10 + index)) (positiveOf (4 + index))) :: code
  code := (3 + count, .Icall (sign [] .Xvoid) (.inr (positiveOf 77)) [] (positiveOf 99)
    (positiveOf 200)) :: code
  code := (200, .Istore .Mint64 (.Aindexed (number 0)) [positiveOf 1] (positiveOf 2)
    (positiveOf 201)) :: code
  let builtin : external_function :=
    .EF_builtin (text "__builtin_cross") (sign ((List.range count).map fun _ => .Xlong) .Xvoid)
  code := (201, .Ibuiltin builtin ((List.range count).map fun index => .BA (positiveOf (10 + index)))
    .BR_none (positiveOf 202)) :: code
  code := (202, .Istore .Mint64 (.Aindexed (number 8)) [positiveOf 1] (positiveOf 2)
    (positiveOf (if extra > 0 then 400 else 203))) :: code
  for index in [0:extra] do
    code := (400 + index, .Istore .Mint64 (.Aindexed (number (16 + 8 * index))) [positiveOf 2]
      (positiveOf (50 + index)) (positiveOf (if index + 1 == extra then 203 else 401 + index))) :: code
  code := (203, .Ireturn (some (positiveOf 2))) :: code
  return { fn_sig := sign [] .Xlong, fn_params := [], fn_stacksize := number 0,
           fn_entrypoint := positiveOf 1,
           fn_code := code.foldl (fun code (node, instruction) =>
             PTree.set (positiveOf node) instruction code) (PTree.empty RTL.instruction) }

/-- A reload equation may cross a builtin whose spilled arguments fill the register file: the
reloads for the builtin's arguments are pushed as fresh equations, and `trimEquations 3` at the
next instruction keeps only the 3 newest, so the crossing temporary is not live alongside a
full set of argument reloads. -/
def testBuiltinCross : Except String Unit := do
  let reserved : AllocationContext := { reserved := integerRemaining }
  for extra in [0, 4, 8, 16] do
    for count in [8, 9] do
      validateEmptyCore s!"builtin cross {count} arguments, {extra} extra, 6 reserved"
        (builtinCross count extra) reserved (asmgen := false)
    for count in [14, 15] do
      validateEmptyCore s!"builtin cross {count} arguments, {extra} extra"
        (builtinCross count extra) {} (asmgen := false)

def tests : Except String (List (String × AllocationStats)) := do
  testBuiltinCross
  testFreshCallTargets
  testBuiltinFits
  testPinnedDemand
  testST0Gap
  testVstoreResults
  testParallelSaveType
  testParallelSaveCopyClass
  testParallelCycleAnyClass
  testParallelCycleAnyMixed
  testMixedSlots
  testAnnotationResults
  testAsmgenReadyRejects
  testBridgeCompat
  testIndexSetCache
  testClassification
  testFixedLocationLookup
  testBasic
  testDebugArguments
  testDebugLastUse
  let results ← testPressure
  testCallsAndConstraints
  testBuiltins
  testInlineAsmFits
  testAsmBranches
  testSelfMoves
  testSplitlongResult
  testClobberModel
  testReloadReuse
  testMoveActivation
  testDegreeCache
  testCoalescingDegrees
  testCoalescingThresholds
  return results

end AllocatorTests

def main : IO UInt32 := do
  match AllocatorTests.tests with
  | .error message =>
      (← IO.getStderr).putStrLn ("allocator tests: FAIL: " ++ message)
      return 1
  | .ok results =>
      for (name, stats) in results do IO.println (name ++ ": " ++ reprStr stats)
      IO.println "allocator tests: PASS"
      return 0
