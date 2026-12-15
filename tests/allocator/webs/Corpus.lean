import CompCert4Lean.Prototype.Services
import CompCert4Lean.Prototype.Main
import CompCert4Lean.Allocator.Complete.ShapeWebs
import CompCert4Lean.Allocator.Complete.SlotSeparation


/-! Corpus driver for `Probe.lean`'s `checkKeys`: append
`#eval runCorpus ["path/to/csyntax.json", ...]` and run with `lake env lean`. -/

open CompCert4Lean CompCert4Lean.Allocator.Complete Common.AST Backend Backend.Registers Backend.Locations
open CompCert4Lean.Allocator (IndexSet IndexMap AllocationContext AllocationStats regEqual locEqual locDisjoint typeEqual registerClass machineClass integerPreferred integerRemaining floatRegisters available preferredRegisters remainingRegisters registerPool reservedWellFormed operationConstraints stringEqual builtinConstraints twoAddress machineIndex setOfList setUnion setRemove IndexSetCache)
open Foundation.Numbers.Rocq.Coq Lib.Maps X86.Machregs BudgetAnnotation
instance : Inhabited XInstruction := ⟨.ret []⟩
instance : Inhabited XBlock := ⟨{source := PArith.BinPos.Pos.of_nat 1, instructions := []}⟩

def positiveOf (value : Nat) : positive := PArith.BinPos.Pos.of_nat value
def number (value : Nat) := ZArith.BinInt.Z.of_nat value
def sign (arguments : List xtype := []) (result : xtype := .Xint) : signature :=
  { sig_args := arguments, sig_res := result, sig_cc := cc_default }
def linear (signature : signature) (parameters : List Nat)
    (instructions : List (RTL.node → RTL.instruction)) : RTL.function :=
  { fn_sig := signature, fn_params := parameters.map positiveOf, fn_stacksize := number 512
    fn_entrypoint := positiveOf 1
    fn_code := instructions.zipIdx.foldl (fun code (instruction, index) =>
      PTree.set (positiveOf (index + 1)) (instruction (positiveOf (index + 2))) code)
      (PTree.empty RTL.instruction) }
def operation (op : X86.Op.operation) (arguments : List Nat) (destination : Nat) : RTL.node → RTL.instruction :=
  .Iop op (arguments.map positiveOf) (positiveOf destination)
def integer (value destination : Nat) := operation (.Ointconst (Lib.Integers.Int.repr (number value))) [] destination
def copy (source destination : Nat) := operation .Omove [source] destination
def ret (source : Nat) : RTL.node → RTL.instruction := fun _ => .Ireturn (some (positiveOf source))
def store (src : Nat) : RTL.node → RTL.instruction :=
  .Istore .Mint32 (.Ainstack (Lib.Integers.Ptrofs.repr (number 0))) [] (positiveOf src)

def showI : XInstruction → String
  | .move s d => s!"move {s} {d}" | .reload s d => s!"reload {s} {d}" | .spill s d => s!"spill {s} {d}"
  | .parmove ss ds _ _ => s!"parmove {ss} {ds}" | .op _ a d => s!"op {a} {d}" | .load _ _ a d => s!"load {a} {d}"
  | .store _ _ a s => s!"store {a} {s}" | .branch _ => "branch" | .cond _ a _ _ => s!"cond {a}"
  | .ret a => s!"ret {a}" | _ => "other"

/-! ## Fix (a): filter the RTL instruction's definitions at the end of each block -/

/-- The RTL definition keys no instruction of the block realises as a root definition. -/
def lostDefs (origin : Array (List Nat)) (xs : List XInstruction) (keys : List Nat) : List Nat :=
  let rootKeys := (xs.flatMap SlotSeparation.instrDefs).flatMap fun z => origin[z]?.getD []
  keys.filter fun k => !rootKeys.contains k

/-- Fix (a): at the end of a block, remove from every non-root variable the keys its RTL
instruction defines whose definition did not survive as a root definition in the block (dead,
DCE'd definitions, where no `setHolds` on a root filters them). -/
def endFilter (f : RTL.function) (origin : Array (List Nat)) (block : XBlock) (h : Holds) : Holds :=
  match PTree.get block.source f.fn_code with
  | none => h
  | some ins =>
      let keys := lostDefs origin block.instructions ((RTL.instr_defs ins).toList.map regKey)
      if keys.isEmpty then h else
      h.filterMap fun z ks =>
        if !(origin[z]?.getD []).isEmpty then some ks
        else some (ks.filter fun k => !keys.contains k)

def blockHoldsF (f : RTL.function) (origin : Array (List Nat)) (block : XBlock) (start : Holds) : Holds :=
  endFilter f origin block (blockHolds origin block start)

def holdsTraversalF (f : RTL.function) (blocks : Array XBlock) (origin : Array (List Nat))
    (fuel : Nat) (pending : List Nat) (visited : IndexSet) (start finish : Array Holds) :
    Array Holds × Array Holds :=
  match fuel, pending with
  | 0, _ | _, [] => (start, finish)
  | fuel + 1, index :: rest =>
      if visited.contains index then holdsTraversalF f blocks origin fuel rest visited start finish
      else match blocks[index]? with
        | none => holdsTraversalF f blocks origin fuel rest visited start finish
        | some block =>
            let out := blockHoldsF f origin block (start[index]?.getD {})
            holdsTraversalF f blocks origin fuel (singleSuccessors blocks block ++ rest) (visited.insert index)
              (pushSingles blocks out block.successors start) (finish.set! index out)

/-- `holdsAtBlocks` with fix (a). -/
def holdsF (f : RTL.function) (t : Trace) (origin : Array (List Nat)) : Array Holds × Array Holds :=
  let blocks := t.function.blocks
  let roots := t.function.entry :: (List.range blocks.size).filter fun index =>
    (blocks[index]?.map (fun block => block.predecessors.length != 1)).getD false
  let pending := roots ++ List.range blocks.size
  holdsTraversalF f blocks origin (blocks.size * (pending.length + 2) + pending.length + 1) pending {}
    (Array.replicate blocks.size {}) (Array.replicate blocks.size {})

/-- `annotation` and `annotationOk` with fix (a): the problems found (`[]` = passes). -/
def annotationF (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : RTL.function) : List String :=
  match allocateTrace cfg ctx f, RTLtyping.type_function cfg f with
  | .ok t, .OK env =>
    match rangeOrigins t with
    | .error e => [e]
    | .ok origin => Id.run do
      let (start, finish) := holdsF f t origin
      let mut before := PTree.empty Allocation.eqs
      let mut after := PTree.empty Allocation.eqs
      for index in [:t.function.blocks.size] do
        if index == t.function.entry then continue
        let some block := t.function.blocks[index]? | return ["invalid block"]
        match equationsOf t origin (start[index]?.getD {}) (t.liveness.before[index]?.getD {}) "",
          equationsOf t origin (finish[index]?.getD {}) (t.liveness.after[index]?.getD {}) "" with
        | .ok b, .ok a =>
            before := PTree.set block.source b before
            after := PTree.set block.source a after
        | _, _ => return ["equations error"]
      let get := fun (m : PTree.t Allocation.eqs) n => (PTree.get n m).getD Allocation.empty_eqs
      return annotationProblems cfg f t.target env (get before) (get after)
  | .error e, _ => [e]
  | _, .Error _ => ["ill-typed"]

def check (f : RTL.function) : String := Id.run do
  match allocateTrace Prototype.cfg {} f with
  | .error e => return s!"alloc error {e}"
  | .ok t =>
    match rangeOrigins t with
    | .error e => return s!"origin error {e}"
    | .ok origin =>
      let st := (holdsF f t origin).1
      let mut out := ""
      for i in [:t.function.blocks.size] do
        let b := t.function.blocks[i]!
        let xs := b.instructions
        for p in [:xs.length] do
          let pre := xs.take p
          let x := xs[p]!
          let post := xs.drop (p+1)
          let live := post.foldr (liveBefore t.function) (t.liveness.after[i]?.getD {})
          let h := pre.foldl (holdsStep origin) (st[i]?.getD {})
          for d in SlotSeparation.instrDefs x do
            let od := origin[d]?.getD []
            if od.isEmpty then continue
            for z in live.toList do
              if (SlotSeparation.instrDefs x).contains z then continue
              for k in holdsOf origin h z do
                if od.contains k then
                  out := out ++ s!"VIOLATION block {i} (rtl {regKey b.source}) pos {p} x={showI x} d={d} z={z} key={k}\n  block: {xs.map showI}\n"
      return if out.isEmpty then "ok" else out

/-- pressure values 10..10+n-1, then s=1 (reg 1); d = s (reg 2); s = const; store d; uses. -/
def prog (n reps : Nat) (gap : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let core := [integer 7 1, copy 1 2, integer 8 1] ++ (if gap then [integer 9 3] else []) ++ [store 2]
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [1, p] 1
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 1])


def dump (f : RTL.function) (nodes : List Nat) : String := Id.run do
  match allocateTrace Prototype.cfg {} f with
  | .error e => return e
  | .ok t =>
    let origin := (rangeOrigins t).toOption.getD #[]
    let st := (holdsF f t origin).1
    let mut out := ""
    for i in [:t.function.blocks.size] do
      let b := t.function.blocks[i]!
      if nodes.contains (regKey b.source) then
        let fin := b.instructions.foldl (holdsStep origin) (st[i]?.getD {})
        out := out ++ s!"block {i} rtl {regKey b.source} preds {b.predecessors} succs {b.successors}: {b.instructions.map showI}\n  live-in {(t.liveness.before[i]?.getD {}).toList} live-out {(t.liveness.after[i]?.getD {}).toList}\n  holds-in {(st[i]?.getD {}).toList} holds-out {fin.toList}\n"
    out := out ++ s!"origin 50: {origin[50]?}, origin of 145: {origin[145]?}\n"
    return out


/-! ## Candidate key traces -/

def rtlDefs (ins : RTL.instruction) : List Nat := (RTL.instr_defs ins).toList.map regKey
def rtlUses (ins : RTL.instruction) : List Nat := (RTL.instr_uses ins).map regKey

/-- RTL live-in sets by node key (simple fixpoint). -/
def rtlLiveIn (f : RTL.function) : Std.TreeMap Nat (List Nat) := Id.run do
  let elems := PTree.elements f.fn_code
  let mut live : Std.TreeMap Nat (List Nat) := {}
  for _ in [:elems.length + 5] do
    for (n, ins) in elems.reverse do
      let out := (RTL.successors_instr ins).flatMap fun s => live.getD (regKey s) []
      let inn := (rtlUses ins ++ out.filter (fun k => !(rtlDefs ins).contains k)).eraseDups
      live := live.insert (regKey n) inn
  return live

def isDef : XInstruction → Bool | .op .. | .load .. => true | _ => false

/-- Candidate A': key maps by value flow on every variable (roots included), from the
annotation's start holds; the def of `res` puts exactly `res` on its destination and removes it
from every other variable. `restrict`: drop start keys that are RTL-dead at the node. -/
def candidate (origin : Array (List Nat)) (start : Holds) (ins : RTL.instruction)
    (xs : List XInstruction) (restrict : Option (List Nat)) (modify : Bool := true)
    (live0 : List Nat := []) : List (Std.TreeMap Nat (List Nat)) := Id.run do
  let res := match ins with
    | .Iop _ _ r _ | .Iload _ _ _ r _ => some (regKey r) | _ => none
  -- explicit map on the variables of interest: everything mentioned in the block plus live-in
  let vars := (live0 ++ xs.flatMap (fun x => SlotSeparation.instrDefs x ++ instructionUses x)).eraseDups
  let mut k : Std.TreeMap Nat (List Nat) := {}
  for v in vars ++ start.keys do
    let ks := holdsOf origin start v
    let ks := match restrict with | none => ks | some live => ks.filter live.contains
    k := k.insert v ks
  let get := fun (k : Std.TreeMap Nat (List Nat)) v => k.getD v (holdsOf origin start v)
  let mut out := [k]
  for x in xs do
    let k0 := k
    match x with
    | .move s d | .reload s d => k := k.insert d (get k0 s)
    | .spill t v => k := k.insert v (get k0 t)
    | .parmove ss ds _ _ => for (s, d) in ss.zip ds do k := k.insert d (get k0 s)
    | .op _ _ d | .load _ _ _ d =>
        match res, modify with
        | some r, true =>
            k := k.map fun _ ks => ks.filter (· != r)
            k := k.insert d [r]
        | _, _ => k := k.insert d []
    | _ => pure ()
    out := out ++ [k]
  -- fix (a) on K: at the last instruction, drop the RTL definitions from variables the block
  -- does not define (roots included: K does not distinguish them).
  let keys := lostDefs origin xs ((RTL.instr_defs ins).toList.map regKey)
  if keys.isEmpty || xs.isEmpty then return out
  let last := k.filterMap fun z ks =>
    if !(origin[z]?.getD []).isEmpty then some ks
    else some (ks.filter fun k => !keys.contains k)
  return out.dropLast ++ [last]

def flowSrc : XInstruction → Nat → Nat
  | .move s d, z | .reload s d, z | .spill s d, z => if z = d then s else z
  | .parmove ss ds _ _, z => match ds.findIdx? (· == z) with
      | some j => ss[j]?.getD z | none => z
  | _, z => z

def subsetL (a b : List Nat) : Bool := a.all b.contains

def checkKeys (f : RTL.function) (restrict : Bool) (modify : Bool := true)
    (cfg : Config.CompilerConfig := Prototype.cfg) (ctx : AllocationContext := {}) : String := Id.run do
  match allocateTrace cfg ctx f with
  | .error e => return s!"alloc error {e}"
  | .ok t =>
    match rangeOrigins t with
    | .error e => return s!"origin error {e}"
    | .ok origin =>
      let (st, fi) := holdsF f t origin
      let rlive := rtlLiveIn f
      let mut out := ""
      for i in [:t.function.blocks.size] do
        if i == t.function.entry then continue
        let b := t.function.blocks[i]!
        let some ins := PTree.get b.source f.fn_code | continue
        let covered := match ins with
          | .Inop _ | .Iload .. | .Istore .. | .Icond .. | .Ijumptable .. | .Ireturn _ => true
          | .Iop op args _ _ => (X86.Op.is_move_operation op args).isNone
          | _ => false
        if !covered then continue
        let xs := b.instructions
        let Ks := candidate origin (st[i]?.getD {}) ins xs
          (if restrict then some (rlive.getD (regKey b.source) []) else none) modify
          (ShapeKeys.liveAt t i xs 0).toList
        let K := fun p z => (Ks[p]?.getD {}).getD z (holdsOf origin (st[i]?.getD {}) z)
        let L := fun p => ShapeKeys.liveAt t i xs p
        let tag := s!"block {i} rtl {regKey b.source} {xs.map showI}"
        let n := xs.length
        for z in (t.liveness.after[i]?.getD {}).toList do
          unless subsetL (holdsOf origin (fi[i]?.getD {}) z) (K n z) do
            out := out ++ s!"FINISH {tag} z={z} fin={holdsOf origin (fi[i]?.getD {}) z} K={K n z}\n"
        for z in (L 0).toList do
          unless subsetL (K 0 z) (holdsOf origin (st[i]?.getD {}) z) do
            out := out ++ s!"START {tag} z={z}\n"
        if let some r := ShapeKeys.deadResult ins xs then
          out := out ++ s!"(deadResult at {tag})\n"
          for z in (t.liveness.after[i]?.getD {}).toList do
            if (K n z).contains (regKey r) then
              out := out ++ s!"DEAD {tag} z={z} K={K n z}\n"
        for p in [:n] do
          let x := xs[p]!
          let L' := (L (p+1)).toList
          let Lp := L p
          let pass := L'.all fun z => subsetL (K (p+1) z) (K p z)
          let argk := fun (args : List Nat) (xargs : List Nat) =>
            args.length == xargs.length && (args.zip xargs).all fun (a, xa) => Lp.contains xa && (K p xa).contains a
          let killed := fun (ms : List mreg) (d : Option Nat) =>
            ms.all fun m => !(L'.contains (machineIndex m)) || some (machineIndex m) == d || (K (p+1) (machineIndex m)).isEmpty
          let defk := fun (args : List Nat) (res : Nat) (xargs : List Nat) (d : Nat) (ms : List mreg) =>
            ((K (p+1) d).all (· == res), L'.all fun z => z == d || (K (p+1) z).all fun k => k != res && (K p z).contains k,
              argk args xargs, killed ms (some d))
          let ok : String := match x, ins with
            | .move .., _ | .reload .., _ | .spill .., _ | .parmove .., _ =>
                if L'.all fun z => subsetL (K (p+1) z) (K p (flowSrc x z)) then "" else "keyflow"
            | .op op xargs d, .Iop _ args res _ =>
                let (a, b', c, e) := defk (args.map regKey) (regKey res) xargs d (destroyed_by_op op)
                s!"{if a then "" else "dest "}{if b' then "" else "others "}{if c then "" else "args "}{if e then "" else "killed"}"
            | .load chunk addr xargs d, .Iload _ _ args res _ =>
                let (a, b', c, e) := defk (args.map regKey) (regKey res) xargs d (destroyed_by_load chunk addr)
                s!"{if a then "" else "dest "}{if b' then "" else "others "}{if c then "" else "args "}{if e then "" else "killed"}"
            | .store chunk addr xargs xsrc, .Istore _ _ args src _ =>
                if pass && argk ((src :: args).map regKey) (xsrc :: xargs) && killed (destroyed_by_store chunk addr) none then "" else "store"
            | .cond c xargs _ _, .Icond _ args _ _ =>
                if pass && argk (args.map regKey) xargs && killed (destroyed_by_cond c) none then "" else "cond"
            | .jumptable xa _, .Ijumptable a _ =>
                if pass && argk [regKey a] [xa] && killed destroyed_by_jumptable none then "" else "jumptable"
            | .branch _, _ => if pass then "" else "branch-pass"
            | .ret _, .Ireturn none => ""
            | .ret [r], .Ireturn (some a) => if (K p r).contains (regKey a) then "" else "ret"
            | _, _ => "shape"
          unless (ok.replace " " "").isEmpty do
            out := out ++ s!"STEP {tag} pos {p} {showI x}: {ok}\n"
      return if out.isEmpty then "ok" else out


def argPairs : RTL.instruction → XInstruction → List (reg × Nat)
  | .Iop _ args _ _, .op _ xargs _ | .Iload _ _ args _ _, .load _ _ xargs _
  | .Icond _ args _ _, .cond _ xargs _ _ => args.zip xargs
  | .Istore _ _ args src _, .store _ _ xargs xs => (src :: args).zip (xs :: xargs)
  | .Ijumptable arg _, .jumptable xa _ => [(arg, xa)]
  | .Ireturn (some arg), .ret xs => [arg].zip xs
  | _, _ => []

/-- `ShapeWebs.StartArgs` (alloc-final 2cc7eaf), checked executably. -/
def checkStartArgs (f : RTL.function) (cfg : Config.CompilerConfig := Prototype.cfg)
    (ctx : AllocationContext := {}) : String := Id.run do
  match allocateTrace cfg ctx f with
  | .error e => return s!"alloc error {e}"
  | .ok t =>
    match rangeOrigins t with
    | .error e => return s!"origin error {e}"
    | .ok origin =>
      let st := (holdsF f t origin).1
      let mut out := ""
      for i in [:t.function.blocks.size] do
        if i == t.function.entry then continue
        let b := t.function.blocks[i]!
        let some ins := PTree.get b.source f.fn_code | continue
        let covered := match ins with
          | .Inop _ | .Iload .. | .Istore .. | .Icond .. | .Ijumptable .. | .Ireturn _ => true
          | .Iop op args _ _ => (X86.Op.is_move_operation op args).isNone
          | _ => false
        if !covered then continue
        let xs := b.instructions
        for p in [:xs.length] do
          let pre := xs.take p
          for (r, u) in argPairs ins xs[p]! do
            if pre.any (fun y => (SlotSeparation.instrDefs y).contains u) then continue
            unless (holdsOf origin (st[i]?.getD {}) u).contains (regKey r) do
              out := out ++ s!"STARTARGS block {i} rtl {regKey b.source} pos {p} r={regKey r} u={u} holds={holdsOf origin (st[i]?.getD {}) u} {xs.map showI}\n"
      return if out.isEmpty then "ok" else out

/-- The restated `ShapeWebs.DefWebs` (alloc-final 6653180), checked executably. -/
def checkNewWebs (f : RTL.function) (cfg : Config.CompilerConfig := Prototype.cfg)
    (ctx : AllocationContext := {}) : String := Id.run do
  match allocateTrace cfg ctx f with
  | .error e => return s!"alloc error {e}"
  | .ok t =>
    match rangeOrigins t with
    | .error e => return s!"origin error {e}"
    | .ok origin =>
      let fi := (holdsF f t origin).2
      let mut out := ""
      for i in [:t.function.blocks.size] do
        if i == t.function.entry then continue
        let b := t.function.blocks[i]!
        let some ins := PTree.get b.source f.fn_code | continue
        let covered := match ins with
          | .Iload .. => true
          | .Iop op args _ _ => (X86.Op.is_move_operation op args).isNone
          | _ => false
        let some res := (match ins with | .Iop _ _ r _ | .Iload _ _ _ r _ => some r | _ => none) | continue
        if !covered then continue
        let xs := b.instructions
        -- variables defined at or after the first op/load (any op/load works as witness `x`)
        let tailDefs := (List.range xs.length).flatMap fun p =>
          if isDef xs[p]! then (xs.drop p).flatMap SlotSeparation.instrDefs else []
        for z in (t.liveness.after[i]?.getD {}).toList do
          if (holdsOf origin (fi[i]?.getD {}) z).contains (regKey res) && !tailDefs.contains z then
            out := out ++ s!"NEWWEBS block {i} rtl {regKey b.source} z={z} holds={holdsOf origin (fi[i]?.getD {}) z} {xs.map showI}\n"
      return if out.isEmpty then "ok" else out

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
        let out := checkKeys fn false true cfg ctx ++ "\n" ++ checkNewWebs fn cfg ctx ++ "\n" ++ checkStartArgs fn cfg ctx ++ "\n" ++ String.join ((annotationF cfg ctx fn).map (fun e => "ANNOT " ++ e ++ "\n"))
        let fails := (out.splitOn "\n").filter fun l => l.startsWith "FINISH" || l.startsWith "START" || l.startsWith "STEP" || l.startsWith "DEAD" || l.startsWith "NEWWEBS" || l.startsWith "STARTARGS" || l.startsWith "ANNOT"
        if !fails.isEmpty || out.startsWith "origin" then
          bad := bad + 1
          msgs := msgs ++ [s!"{path}: {fails.take 2} {if out.startsWith "origin" then out else ""}"]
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
