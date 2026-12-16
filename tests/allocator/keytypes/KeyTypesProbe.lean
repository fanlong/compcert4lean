import CompCert4Lean.Allocator.Complete.KeyTypesStart
import CompCert4Lean.Prototype.Services
import CompCert4Lean.Prototype.Main

/-! Executable check of `KeyTypesProof.KeyTypePremises` with `vt z := (variableInfo X z).type`.
Run with `lake exe keyTypesProbe path/to/csyntax.json ...`. -/

open CompCert4Lean CompCert4Lean.Allocator.Complete Common.AST Backend Backend.Registers Backend.Locations
open CompCert4Lean.Allocator (IndexSet IndexMap AllocationContext AllocationStats regEqual locEqual locDisjoint typeEqual registerClass machineClass integerPreferred integerRemaining floatRegisters available preferredRegisters remainingRegisters registerPool reservedWellFormed operationConstraints stringEqual builtinConstraints twoAddress machineIndex setOfList setUnion setRemove IndexSetCache)
open Foundation.Numbers.Rocq.Coq Lib.Maps X86.Machregs BudgetAnnotation ShapeKeys KeyTraceProof KeyTypesProof KeyTypesStart

deriving instance Repr for CompCert4Lean.Common.AST.typ

instance : Inhabited XInstruction := ⟨.ret []⟩
instance : Inhabited XBlock := ⟨{source := PArith.BinPos.Pos.of_nat 1, instructions := []}⟩

def sub (a b : List Nat) : Bool := a.all b.contains

def leaves : builtin_arg α → List α
  | .BA x => [x]
  | .BA_splitlong a b | .BA_addptr a b => leaves a ++ leaves b
  | _ => []

def checkFn (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : RTL.function) :
    List String := Id.run do
  match allocateTrace cfg ctx f, RTLtyping.type_function cfg f with
  | .ok t, .OK env =>
    match rangeOrigins t with
    | .error e => return [s!"origin {e}"]
    | .ok origin =>
      let (st, _) := holdsAtBlocks t origin
      let X := t.function
      let ety := fun (k : Nat) => env (PArith.BinPos.Pos.of_nat k)
      let mut out := []
      for z in [:X.variables.size] do
        if let some (.S sl o ty) := t.coloring.locations[z]? then
          let shared := (List.range X.variables.size).any fun j =>
            (variableInfo X j).fixed == some (.S sl o ty)
          if shared then
            let own := (variableInfo X z).type
            let tag := if (variableInfo X z).fixed == some (.S sl o ty) then "self" else "coalesced"
            out := out ++ [s!"SFTCOUNT {tag}"]
            unless subtype own ty do
              out := out ++ [s!"SLOTFIXED z={z} {tag} own={repr own} ty={repr ty}"]
      for z in [:X.variables.size] do
        for k in origin[z]?.getD [] do
          unless subtype (ety k) (variableInfo X z).type do
            out := out ++ [s!"ORIGIN z={z} k={k}"]
      let fr := fun z => match (variableInfo X z).fixed with | some (.R _) => true | _ => false
      let mt := fun s d => (variableInfo X s).type == (variableInfo X d).type ||
        (fr d && (variableInfo X d).type == .Tany64) || (fr s && isRoot origin d)
      for i in [:t.initial.blocks.size] do
        for x in t.initial.blocks[i]!.instructions do
          let pairs := match x with
            | .move s d => [(s, d)] | .parmove ss ds _ _ => ss.zip ds | _ => []
          for (s, d) in pairs do
            unless mt s d do
              out := out ++ [s!"MOVES block {i} {s}->{d} {repr (variableInfo X s).type} {repr (variableInfo X d).type}"]
      for i in [:X.blocks.size] do
        let bxs := X.blocks[i]!.instructions
        let vh := holdsTypes origin X bxs bxs.length
        for z in [:X.variables.size] do
          if !isRoot origin z then
            unless subtype (vh z) (variableInfo X z).type do
              out := out ++ [s!"ENDH block {i} entry={i == X.entry} z={z} vh={repr (vh z)} own={repr (variableInfo X z).type} last={(bxs.reverse.find? fun x => (xtlDefs x).contains z).map fun x => match x with | .move .. => "move" | .reload .. => "reload" | .spill .. => "spill" | .parmove .. => "parmove" | _ => "other"}"]
        let fi := (holdsAtBlocks t origin).2
        for z in [:X.variables.size] do
          for k in holdsOf origin (fi[i]?.getD {}) z do
            unless subtype (ety k) (variableInfo X z).type do
              out := out ++ [s!"HEND block {i} z={z} k={k}"]
      for i in [:X.blocks.size] do
        if i == X.entry then continue
        let b := X.blocks[i]!
        let some ins := PTree.get b.source f.fn_code | continue
        let xs := b.instructions
        let slotVar := fun z => match t.coloring.locations[z]? with | some (.S ..) => true | _ => false
        let vt := valueTypes env X slotVar ins xs
        for z in (t.liveness.after[i]?.getD {}).toList do
          unless subtype (vt xs.length z) (variableInfo X z).type do
            out := out ++ [s!"ENDTYPED block {i} z={z} vt={repr (vt xs.length z)} own={repr (variableInfo X z).type} slot={slotVar z} fixed={(variableInfo X z).fixed.isSome}"]
        for p in [:xs.length + 1] do
          for z in (liveAt t i xs p).toList do
            if let some l := t.coloring.locations[z]? then
              unless subtype (vt p z) (Loc.type l) do
                out := out ++ [s!"LOC block {i} pos {p} z={z} vt={repr (vt p z)} l={repr (Loc.type l)} fixed={(variableInfo X z).fixed.isSome}"]
        for z in [:X.variables.size] do
          for k in holdsOf origin (st[i]?.getD {}) z do
            unless subtype (ety k) (vt 0 z) do
              out := out ++ [s!"START block {i} z={z} k={k} {repr (ety k)} {repr (vt 0 z)}"]
        for p in [:xs.length] do
          let x := xs[p]!
          for z in [:X.variables.size] do
            if slotVar z && flowSrc x z != z then
              let kind := match x with | .move .. => "move" | .reload .. => "reload" | .spill .. => "spill" | .parmove .. => "parmove" | _ => "other"
              let src := flowSrc x z
              let fx := match (variableInfo X z).fixed with | some (.S .Incoming ..) => "I" | some (.S .Outgoing ..) => "O" | some _ => "R" | none => "-"
              out := out ++ [s!"SFTCOUNT FLOWSTAT {kind} fixed={fx} srcSlot={slotVar src} srcfixed={(variableInfo X src).fixed.isSome} v={repr (vt p src)} own={repr (variableInfo X z).type} srcown={repr (variableInfo X src).type}"]
            if keyDest x != some z then
              unless subtype (vt p (flowSrc x z)) (vt (p+1) z) do
                let kind := match x with | .move .. => "move" | .reload .. => "reload" | .spill .. => "spill" | .parmove .. => "parmove" | _ => "other"
                let rtl := match ins with | .Iop op args _ _ => s!"op {(X86.Op.is_move_operation op args).isSome}" | .Inop _ => "nop" | _ => "x"
                let lt := (t.coloring.locations[z]?).map fun l => repr (Loc.type l)
                let ks := keys cfg t origin ins i xs (p+1) z
                out := out ++ [s!"FLOW block {i} pos {p} {kind} rtl={rtl} z={z} live={(liveAt t i xs (p+1)).contains z} loc={lt} keys={ks.map fun k => repr (ety k)} src={flowSrc x z} {repr (vt p (flowSrc x z))}->{repr (vt (p+1) z)}"]
          if let some d := keyDest x then
            if let some r := resKey ins then
              unless subtype (env r) (vt (p+1) d) do
                out := out ++ [s!"RES block {i} pos {p} d={d}"]
      return out
  | .error e, _ => [s!"alloc {e}"]
  | _, .Error _ => ["ill-typed"]

open Lean in
def corpusFile (path : String) : IO (Nat × Nat × List String) := do
  let text ← IO.FS.readFile path
  let r : Except String (Nat × Nat × List String) := do
    let input ← Json.parse text
    let (source, fresh) ← CompCert4Lean.Prototype.decodeSource input
    let cfg ← CompCert4Lean.Prototype.decodeConfiguration input
    let inl ← CompCert4Lean.Prototype.decodeInlining input
    let ctx ← CompCert4Lean.Prototype.decodeAllocationContext input
    let rtl ← CompCert4Lean.Prototype.Complete.reportRTL cfg inl source fresh
    let mut fns := 0
    let mut bad := 0
    let mut msgs := []
    for (_, d) in rtl.prog_defs do
      if let .Gfun (.Internal fn) := d then
        fns := fns + 1
        let all := checkFn cfg ctx fn
        let fails := all.filter fun m => !m.startsWith "SFTCOUNT"
        for m in all.filter (·.startsWith "SFTCOUNT FLOWSTAT") do msgs := msgs ++ [m]
        let co := (all.filter (· == "SFTCOUNT coalesced")).length
        let se := (all.filter (· == "SFTCOUNT self")).length
        if co + se > 0 then msgs := msgs ++ [s!"SFT self={se} coalesced={co}"]
        if !fails.isEmpty then
          bad := bad + 1
          msgs := msgs ++ [s!"{path}: {fails.take 3}"]
    return (fns, bad, msgs)
  match r with
  | .ok v => return v
  | .error e => return (0, 0, [s!"{path}: skipped ({e.take 80})"])

def runCorpus (files : List String) : IO Unit := do
  let mut fns := 0
  let mut bad := 0
  for f in files do
    let (a, b, ms) ← corpusFile f
    fns := fns + a; bad := bad + b
    for m in ms do IO.println m
  IO.println s!"corpus: {files.length} files, {fns} functions, {bad} failing"

def main (args : List String) : IO Unit := runCorpus args
