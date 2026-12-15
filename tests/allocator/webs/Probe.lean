import CompCert4Lean.Prototype.Services
import CompCert4Lean.Allocator.Complete.ShapeWebs
import CompCert4Lean.Allocator.Complete.SlotSeparation


/-!
# Web-disjointness probes (diagnostic, not part of the build)

Executable checks for the `ShapeWebs.DefWebs` discussion:
* `check`: the original pre-definition web condition (`DefWebs`/`RootDefWebs` as first stated).
  `prog 15 2 false` is the counterexample (a both-spilled move's temporary holds two keys and
  stays live across a redefinition of the first).
* `checkKeys`: a candidate `ShapeKeys.KeyTrace` (`candidate`, value flow on every variable with
  the op/load of `res` moving `res` onto its destination), checking `start`, `finish`, every
  `LocalKeys` step and `dead` on covered non-entry blocks (TypeFit and return locations omitted).
* program families `prog`..`prog7` and `randProg` (straight-line random programs).

Run from the repository root: `lake env lean tests/allocator/webs/Probe.lean`.
`Corpus.lean` runs `checkKeys` over `csyntax.json` artifacts (list paths in its final `#eval`).
-/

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

def checkKeys (f : RTL.function) (restrict : Bool) (modify : Bool := true) : String := Id.run do
  match allocateTrace Prototype.cfg {} f with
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

/-- Variant: optionally make the redefinition of r1 at node 18 dead (r1 redefined again). -/
def prog2 (n reps : Nat) (deadDef : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let core := [integer 7 1, copy 1 2, integer 8 1, store 2] ++ (if deadDef then [integer 9 1] else [])
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [1, p] 1
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 1])

/-- Search family: pressure n with weights, core sequence, optional dead redefinition. -/
def prog3 (n reps extra : Nat) (deadDef : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let core := [integer 7 1] ++ ((List.range extra).map fun k => operation .Osub [ps[k % n]!, ps[(k+1) % n]!] ps[k % n]!) ++
    [copy 1 2, integer 8 1, store 2] ++ (if deadDef then [integer 9 1] else [])
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [1, p] 1
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 1])

def summarize (f : RTL.function) : String :=
  let r := checkKeys f false ++ "\n" ++ checkNewWebs f ++ "\n" ++ checkStartArgs f
  let fails := (r.splitOn "\n").filter fun l => l.startsWith "FINISH" || l.startsWith "START" || l.startsWith "STEP" || l.startsWith "DEAD" || l.startsWith "NEWWEBS"
  let probs := annotationF Prototype.cfg {} f
  if fails.isEmpty && probs.isEmpty then "" else s!"{fails.length} fails, annotation (fixed) problems {probs.take 2}: {fails.take 3}"

def prog4 (n reps extra : Nat) (late : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let core := [integer 7 1] ++ ((List.range extra).map fun k => operation .Osub [ps[k % n]!, ps[(k+1) % n]!] ps[k % n]!) ++
    [copy 1 2, integer 8 1] ++ (if late then [integer 6 4, store 4] else []) ++ [store 2, integer 0 3]
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [3, p] 3
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 3])

def prog5 (n reps : Nat) (live1 between : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let mid := if between then [operation .Osub [ps[0]!, ps[1]!] ps[0]!] else []
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [3, p] 3
  let tail := if live1 then [operation .Osub [3, 1] 3] else []
  linear (sign [] .Xint) [] ([integer 7 1] ++ defs ++ [copy 1 2] ++ mid ++ [integer 8 1, integer 0 3] ++ uses ++ tail ++ [store 2, ret 3])

def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- Random straight-line program over registers 1..k plus n pressure values. -/
def randProg (seed n k len : Nat) : RTL.function := Id.run do
  let ps := (List.range n).map (· + 10)
  let mut code : List (RTL.node → RTL.instruction) := ps.map fun p => integer p p
  code := code ++ (List.range k).map fun r => integer r (r + 1)
  let mut x := seed
  for _ in [:len] do
    x := lcg x
    let a := (x / 7) % k + 1
    let b := (x / 77) % k + 1
    let c := (x / 777) % 5
    code := code ++ [match c with
      | 0 => integer (x % 50) a
      | 1 => copy b a
      | 2 => operation .Osub [a, b] a
      | 3 => store a
      | _ => copy a b]
  let sum := 30
  code := code ++ [integer 0 sum] ++ (ps ++ (List.range k).map (· + 1)).map fun p => operation .Osub [sum, p] sum
  return linear (sign [] .Xint) [] (code ++ [ret sum])

/-- prog's shape with the redefinition of r1 at node 18 made dead (redefined again after the store). -/
def prog6 (n reps gapA gapB : Nat) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let pad := fun (g : Nat) => (List.range g).map fun _ => (fun s => RTL.instruction.Inop s)
  let core := [integer 7 1, copy 1 2] ++ pad gapA ++ [integer 8 1] ++ pad gapB ++ [store 2, integer 9 1]
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [1, p] 1
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 1])

/-- prog with a dead redefinition of r1 between the copy and the store; r5 takes over r1's role. -/
def prog7 (n reps : Nat) (deadFirst : Bool) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let core := [integer 7 1, copy 1 2] ++ (if deadFirst then [integer 8 1, integer 8 5] else [integer 8 5, integer 8 1]) ++ [store 2]
  let uses := (List.range reps).flatMap fun _ => ps.map fun p => operation .Osub [5, p] 5
  linear (sign [] .Xint) [] (defs ++ core ++ uses ++ [ret 5])

/-- Number of block ends where a live variable holds two or more keys. -/
def multiKeys (f : RTL.function) : Nat := Id.run do
  match allocateTrace Prototype.cfg {} f with
  | .error _ => return 0
  | .ok t =>
    let origin := (rangeOrigins t).toOption.getD #[]
    let (_, fi) := holdsF f t origin
    let mut c := 0
    for i in [:t.function.blocks.size] do
      for z in (t.liveness.after[i]?.getD {}).toList do
        if (holdsOf origin (fi[i]?.getD {}) z).length ≥ 2 then c := c + 1
    return c

/-- s (r1) and d (r2) live across pressure, few uses: `mode` 0 = no redefinition, 1 = dead
redefinition of r1 after the copy, 2 = live redefinition (r1 used at the end). -/
def progE (n reps mode : Nat) (sumReg : Nat) : RTL.function :=
  let ps := (List.range n).map (· + 10)
  let defs := ps.map fun p => integer p p
  let round := ps.map fun p => operation .Osub [sumReg, p] sumReg
  let redef := match mode with | 0 => [] | _ => [integer 8 1]
  let finalUse := if mode == 2 then [operation .Osub [sumReg, 1] sumReg] else []
  let body := [integer 7 1, integer 0 sumReg] ++ defs ++ ((List.range reps).flatMap fun _ => round) ++
    [copy 1 2] ++ redef ++ [store 2] ++ ((List.range reps).flatMap fun _ => round) ++ finalUse ++ [store 2]
  linear (sign [] .Xint) [] (body ++ [ret sumReg])

/-- Counterexample to the restated `DefWebs` (alloc-final 6653180) and to `annotationOk`:
a both-spilled copy `r2 = r1` leaves a reload temporary holding keys 1 and 2; the redefinition
`r1 = 8` at node 36 is dead and removed, so nothing filters key 1, and the temporary stays live
for r2's reuse by the store at node 37. The validator accepts the allocation. -/
def deadCounterexample : RTL.function := progE 16 1 1 3

#eval IO.println s!"restated DefWebs on the dead-redefinition counterexample: {checkNewWebs deadCounterexample}"
#eval IO.println s!"annotation problems there: {match checkAllocation Prototype.cfg {} deadCounterexample with | .ok ps => s!"{ps}" | .error e => e}"
#eval IO.println s!"with fix (a): annotation problems {annotationF Prototype.cfg {} deadCounterexample}, key trace {checkKeys deadCounterexample false}, StartArgs {checkStartArgs deadCounterexample}"
#eval IO.println s!"allocate (with validator): {match allocate Prototype.cfg {} deadCounterexample with | .ok _ => "ok" | .error e => e}"
#eval IO.println s!"counterexample (original statement): {check (prog 15 2 false)}"
#eval IO.println s!"candidate key trace on it: {checkKeys (prog 15 2 false) false}"
#eval do
  let mut bad := 0
  let mut total := 0
  for n in [12, 14, 15, 16] do
    for reps in [1, 2, 3] do
      for f in [prog n reps false, prog2 n reps true, prog7 n reps true] do
        total := total + 1
        unless (summarize f).isEmpty do bad := bad + 1
  IO.println s!"candidate key trace: {bad}/{total} probe programs failing"
