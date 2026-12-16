import CompCert4Lean.Allocator.Complete.KeyTraceProof
import CompCert4Lean.Allocator.Complete.MoveBlockProof
import CompCert4Lean.Allocator.Complete.CallKeysProof
import CompCert4Lean.Backend.Allocation
import CompCert4Lean.Prototype.Services
import CompCert4Lean.Prototype.Main

/-! Executable check of `KeyTraceProof.keys` (the key trace A'') against `ShapeKeys.KeyTrace`
(covered blocks) and `CallPremises.CallKeys` (call, tail-call and builtin blocks).
Run with `lake exe keysProbe path/to/csyntax.json ...` (or append `#eval runCorpus [...]` and use
`lake env lean`, which is much slower). -/

open CompCert4Lean CompCert4Lean.Allocator.Complete Common.AST Backend Backend.Registers Backend.Locations
open CompCert4Lean.Allocator (IndexSet IndexMap AllocationContext AllocationStats regEqual locEqual locDisjoint typeEqual registerClass machineClass integerPreferred integerRemaining floatRegisters available preferredRegisters remainingRegisters registerPool reservedWellFormed operationConstraints stringEqual builtinConstraints twoAddress machineIndex setOfList setUnion setRemove IndexSetCache)
open Foundation.Numbers.Rocq.Coq Lib.Maps X86.Machregs BudgetAnnotation ShapeKeys KeyTraceProof

instance : Inhabited XInstruction := ⟨.ret []⟩
instance : Inhabited XBlock := ⟨{source := PArith.BinPos.Pos.of_nat 1, instructions := []}⟩

def sub (a b : List Nat) : Bool := a.all b.contains

def leaves : builtin_arg α → List α
  | .BA x => [x]
  | .BA_splitlong a b | .BA_addptr a b => leaves a ++ leaves b
  | _ => []

def argMatchB (K : Nat → List Nat) (L : IndexSet) : builtin_arg reg → builtin_arg Nat → Bool
  | .BA r, .BA v => L.contains v && (K v).contains (regKey r)
  | .BA_splitlong a b, .BA_splitlong c d | .BA_addptr a b, .BA_addptr c d =>
      argMatchB K L a c && argMatchB K L b d
  | a, x => KeyFinish.eraseArg a == KeyFinish.eraseArg x && (leaves a).isEmpty

/-- The greedy `DebugMatch`: keep when the operand matches, skip when it does not fit. -/
def debugMatchB (env : RTLtyping.regenv) (K : Nat → List Nat) (L : IndexSet) :
    List (builtin_arg reg) → List (builtin_arg Nat) → Bool
  | _, [] => true
  | a :: args, x :: xs =>
      (argMatchB K L a x && debugMatchB env K L args xs) ||
        (!CallPremises.shapeFits env a x && debugMatchB env K L args (x :: xs))
  | [], _ :: _ => false

def checkFn (cfg : Config.CompilerConfig) (ctx : AllocationContext) (f : RTL.function) :
    List String := Id.run do
  match allocateTrace cfg ctx f, RTLtyping.type_function cfg f with
  | .ok t, .OK env =>
    match rangeOrigins t with
    | .error e => return [s!"origin {e}"]
    | .ok origin =>
      let (st, fi) := holdsAtBlocks t origin
      let mut out := []
      for i in [:t.function.blocks.size] do
        if i == t.function.entry then continue
        let b := t.function.blocks[i]!
        let some ins := PTree.get b.source f.fn_code | continue
        let callLike := match ins with | .Icall .. | .Itailcall .. | .Ibuiltin .. => true | _ => false
        let covered := match ins with
          | .Inop _ | .Iload .. | .Istore .. | .Icond .. | .Ijumptable .. | .Ireturn _ => true
          | .Iop op args _ _ => (X86.Op.is_move_operation op args).isNone
          | _ => false
        let xs := b.instructions
        if let .Iop .Omove [src] dst _ := ins then
          let K := fun p z => keys cfg t origin ins i xs p z
          let n := xs.length
          for z in (t.liveness.after[i]?.getD {}).toList do
            let fin := (holdsOf origin (fi[i]?.getD {}) z).map (MoveBlock.ren src dst)
            unless sub fin (K n z) do
              out := out ++ [s!"MFINISH block {i} z={z} fin={fin} K={K n z}"]
          for z in (liveAt t i xs 0).toList do
            unless sub (K 0 z) (holdsOf origin (st[i]?.getD {}) z) do
              out := out ++ [s!"MSTART block {i} z={z}"]
          for p in [:n] do
            let x := xs[p]!
            let L' := (liveAt t i xs (p+1)).toList
            let okf := match x with
              | .move .. | .reload .. | .spill .. | .parmove .. => L'.all fun z => sub (K (p+1) z) (K p (flowSrc x z))
              | .branch _ => L'.all fun z => sub (K (p+1) z) (K p z)
              | _ => true
            unless okf do out := out ++ [s!"MSTEP block {i} pos {p}"]
          for p in [:n+1] do
            for z in (liveAt t i xs p).toList do
              if let some l := t.coloring.locations[z]? then
                unless (K p z).all fun k => subtype (env (PArith.BinPos.Pos.of_nat k)) (Loc.type l) do
                  out := out ++ [s!"MTYPES block {i} pos {p} z={z}"]
        if !(covered || callLike) then continue
        let n := xs.length
        let K := fun p z => keys cfg t origin ins i xs p z
        let L := fun p => liveAt t i xs p
        let loc := fun z => t.coloring.locations[z]?
        let tag := s!"block {i} rtl {regKey b.source}"
        -- Candidate premises for the `finish` proof.
        let h0 := st[i]?.getD {}
        let hs := fun p => (xs.take p).foldl (holdsStep origin) h0
        let rk : List Nat := ((resKey ins).map regKey).toList
        let isRoot := fun z => !(origin[z]?.getD []).isEmpty
        for p in [:n] do
          let x := xs[p]!
          for z in xtlDefs x do
            if isRoot z && !(sub (origin[z]?.getD []) rk) then
              let src := flowSrc x z
              let srcOk := match x with
                | .move .. | .reload .. | .spill .. | .parmove .. =>
                    sub ((origin[z]?.getD []).filter (!rk.contains ·)) (holdsOf origin (hs p) src)
                | _ => false
              out := out ++ [s!"PREM-ROOTDEF {tag} pos {p} z={z} origin={origin[z]?.getD []} rk={rk} srcOk={srcOk}"]
          if let .parmove _ ds _ _ := x then
            unless ds.eraseDups.length == ds.length do out := out ++ [s!"PREM-NODUP {tag} pos {p}"]
        for p in [:n] do
          match xs[p]! with
          | .ret _ | .tailcall .. =>
              unless (L (p+1)).toList.isEmpty do out := out ++ [s!"PREM-TERMINAL {tag} pos {p}"]
          | _ => pure ()
        for p in [:n] do
          let ms : List mreg × Option Nat := match xs[p]! with
            | .op op _ d => (destroyed_by_op op, some d)
            | .load chunk addr _ d => (destroyed_by_load chunk addr, some d)
            | .store chunk addr _ _ => (destroyed_by_store chunk addr, none)
            | .cond c _ _ _ => (destroyed_by_cond c, none)
            | .jumptable _ _ => (destroyed_by_jumptable, none)
            | _ => ([], none)
          for m in ms.1 do
            if (L (p+1)).contains (machineIndex m) && some (machineIndex m) != ms.2 then
              out := out ++ [s!"PREM-KILLDEAD {tag} pos {p} m={machineIndex m} K={K (p+1) (machineIndex m)}"]
        for p in [:n] do
          let lenOk : Bool := match xs[p]!, ins with
            | .op _ xa _, .Iop _ a _ _ | .load _ _ xa _, .Iload _ _ a _ _ | .cond _ xa _ _, .Icond _ a _ _ =>
                xa.length == a.length
            | .store _ _ xa _, .Istore _ _ a _ _ => xa.length == a.length
            | .call _ _ xa _, .Icall _ _ a _ _ | .tailcall _ _ xa, .Itailcall _ _ a => xa.length == a.length
            | _, _ => true
          unless lenOk do out := out ++ [s!"PREM-LEN {tag} pos {p}"]
          match xs[p]! with
          | .op _ _ d | .load _ _ _ d =>
              unless (L (p+1)).contains d do out := out ++ [s!"PREM-DESTLIVE {tag} pos {p}"]
          | .ret rs =>
              match ins with
              | .Ireturn (some _) =>
                  let ok : Bool := match rs, X86.Conventions1.loc_result f.fn_sig with
                    | [r], .One m => t.coloring.locations[r]? == some (.R m)
                    | _, _ => false
                  unless ok do out := out ++ [s!"PREM-RET {tag} pos {p}"]
              | _ => pure ()
          | _ => pure ()
        -- the invariant: live non-result keys of the annotation are in K
        for p in [:n+1] do
          for z in (L p).toList do
            for k in holdsOf origin (hs p) z do
              unless rk.contains k || (K p z).contains k do
                out := out ++ [s!"PREM-INV {tag} pos {p} z={z} k={k}"]
        -- the core: first instruction carrying the result
        let coreIdx := xs.findIdx? fun x => match x with
          | .op .. | .load .. | .call .. | .builtin _ _ (.BR _) => true | _ => false
        if let some c := coreIdx then
          let post := xs.drop (c+1)
          let dvar : Option Nat := match xs[c]! with
            | .op _ _ d | .load _ _ _ d | .call _ _ _ [d] | .builtin _ _ (.BR d) => some d | _ => none
          if !rk.isEmpty then
            for z in (t.liveness.after[i]?.getD {}).toList do
              if (holdsOf origin (fi[i]?.getD {}) z).any rk.contains then
                unless some (post.foldr flowSrc z) == dvar && post.all (fun y => (match ShapeMatching.xtok y with | .mv => true | _ => false) || (match y with | .branch _ => true | _ => false)) do
                  out := out ++ [s!"PREM-DEFCHAIN {tag} z={z}"]
          match xs[c]! with
          | .call _ _ _ rs =>
              for z in (L (c+1)).toList do
                if !(rs.contains z) && callClobbered cfg t z then out := out ++ [s!"PREM-CLOB {tag} z={z}"]
          | .builtin ef _ res =>
              for z in (L (c+1)).toList do
                if !((params_of_builtin_res res).contains z) && builtinClobbered ef z then out := out ++ [s!"PREM-CLOB {tag} z={z}"]
          | _ => pure ()
        for z in (t.liveness.after[i]?.getD {}).toList do
          unless sub (holdsOf origin (fi[i]?.getD {}) z) (K n z) do
            out := out ++ [s!"FINISH {tag} z={z} fin={holdsOf origin (fi[i]?.getD {}) z} K={K n z}"]
        for z in (L 0).toList do
          unless sub (K 0 z) (holdsOf origin (st[i]?.getD {}) z) do
            out := out ++ [s!"START {tag} z={z}"]
        for p in [:n+1] do
          for z in (L p).toList do
            if let some l := loc z then
              unless (K p z).all fun k => subtype (env (PArith.BinPos.Pos.of_nat k)) (Loc.type l) do
                out := out ++ [s!"TYPES {tag} pos {p} z={z}"]
        if covered then
          if let some r := deadResult ins xs then
            for z in (t.liveness.after[i]?.getD {}).toList do
              if (K n z).contains (regKey r) then out := out ++ [s!"DEAD {tag} z={z}"]
        for p in [:n] do
          let x := xs[p]!
          let L' := (L (p+1)).toList
          let Lp := L p
          let pass := L'.all fun z => sub (K (p+1) z) (K p z)
          let argk := fun (args : List Nat) (xargs : List Nat) =>
            args.length == xargs.length &&
              (args.zip xargs).all fun (a, xa) => Lp.contains xa && (K p xa).contains a
          let killed := fun (ms : List mreg) (d : Option Nat) =>
            ms.all fun m => !(L'.contains (machineIndex m)) || some (machineIndex m) == d ||
              (K (p+1) (machineIndex m)).isEmpty
          let others := fun (d : Nat) (res : Nat) => L'.all fun z => z == d ||
            (K (p+1) z).all fun k => k != res && (K p z).contains k
          let tgtShapeB := fun (ros : Sum reg Common.AST.ident) (tgt : Sum Nat Common.AST.ident) =>
            match ros, tgt with
            | .inl _, .inl _ => true
            | .inr a, .inr b => a == b
            | _, _ => false
          let tgtk := fun (ros : Sum reg Common.AST.ident) (tgt : Sum Nat Common.AST.ident) =>
            match ros, tgt with
            | .inl r, .inl v => Lp.contains v && (K p v).contains (regKey r)
            | .inr a, .inr b => a == b
            | _, _ => false
          let ok : String := match x, ins with
            | .move .., _ | .reload .., _ | .spill .., _ | .parmove .., _ =>
                if L'.all fun z => sub (K (p+1) z) (K p (flowSrc x z)) then "" else "keyflow"
            | .op op xargs d, .Iop _ args res _ =>
                s!"{if (K (p+1) d).all (· == regKey res) then "" else "dest "}{if others d (regKey res) then "" else "others "}{if argk (args.map regKey) xargs then "" else "args "}{if killed (destroyed_by_op op) (some d) then "" else "killed"}"
            | .load chunk addr xargs d, .Iload _ _ args res _ =>
                s!"{if (K (p+1) d).all (· == regKey res) then "" else "dest "}{if others d (regKey res) then "" else "others "}{if argk (args.map regKey) xargs then "" else "args "}{if killed (destroyed_by_load chunk addr) (some d) then "" else "killed"}"
            | .store chunk addr xargs xsrc, .Istore _ _ args src _ =>
                s!"{if pass then "" else "pass "}{if argk ((src :: args).map regKey) (xsrc :: xargs) then "" else "args "}{if killed (destroyed_by_store chunk addr) none then "" else "killed"}"
            | .cond c xargs _ _, .Icond _ args _ _ =>
                s!"{if pass then "" else "pass "}{if argk (args.map regKey) xargs then "" else "args "}{if killed (destroyed_by_cond c) none then "" else "killed"}"
            | .jumptable xa _, .Ijumptable a _ =>
                s!"{if pass then "" else "pass "}{if argk [regKey a] [xa] then "" else "args "}{if killed destroyed_by_jumptable none then "" else "killed"}"
            | .branch _, _ => if pass then "" else "branch-pass"
            | .ret _, .Ireturn none => ""
            | .ret [r], .Ireturn (some a) => if (K p r).contains (regKey a) then "" else "ret"
            | .call _ tgt locs [r], .Icall _ ros args res _ =>
                let outg := L'.all fun z => z == r || !(outgoingVar t z) || (K (p+1) z).isEmpty
                s!"{if (K (p+1) r).all (· == regKey res) then "" else "dest "}{if others r (regKey res) then "" else "others "}{if argk (args.map regKey) locs then "" else "args "}{if killed (X86.Conventions1.destroyed_at_call cfg) (some r) then "" else "killed "}{if outg then "" else "outgoing "}{if tgtk ros tgt then "" else "target"}"
            | .tailcall _ tgt locs, .Itailcall _ ros args =>
                s!"{if argk (args.map regKey) locs then "" else "args "}{if tgtk ros tgt then "" else "target"}"
            | .builtin ef xargs xres, .Ibuiltin _ args res _ =>
                let resk := match res, xres with
                  | .BR r, .BR v => (K (p+1) v).all (· == regKey r) && others v (regKey r)
                  | .BR_none, .BR_none => pass
                  | _, _ => false
                let rv := match xres with | .BR v => some v | _ => none
                let argsk := match ef with
                  | .EF_debug .. => true
                  | _ => argk ((args.flatMap leaves).map regKey) (xargs.flatMap leaves)
                s!"{if resk then "" else "res "}{if killed (destroyed_by_builtin ef) rv then "" else "killed "}{if argsk then "" else "args"}"
            | _, _ => "shape"
          let shapeOk : Bool := match ins, x with
            | .Icall _ ros args _ _, .call _ tgt locs results =>
                results.length == 1 && locs.length == args.length && tgtShapeB ros tgt
            | .Itailcall _ ros args, .tailcall _ tgt locs => locs.length == args.length && tgtShapeB ros tgt
            | .Ibuiltin ef' args res _, .builtin ef xargs xres =>
                ef == ef' && (match res, xres with
                  | .BR _, .BR _ | .BR_none, .BR_none => true
                  | _, _ => false) &&
                (KeyFinish.isDebug ef' || args.map KeyFinish.eraseArg == xargs.map KeyFinish.eraseArg) &&
                (!KeyFinish.isDebug ef' || debugMatchB env (K p) Lp args xargs)
            | _, _ => true
          unless shapeOk do out := out ++ [s!"CALLSHAPE/DEBUG {tag} pos {p}"]
          unless (ok.replace " " "").isEmpty do
            out := out ++ [s!"STEP {tag} pos {p}: {ok}"]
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
        let fails := checkFn cfg ctx fn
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

/-! ## Debug annotations

The corpus has no `EF_debug` builtins, so `DebugKeys` is checked on hand-written RTL functions:
debug annotations over live and dead registers, constants, repeated shapes, spilled values and
values across a call. -/

def pos (n : Nat) : positive := PArith.BinPos.Pos.of_nat n

def dbg (args : List (builtin_arg reg)) (s : Nat) : RTL.instruction :=
  .Ibuiltin (.EF_debug (pos 1) (pos 7) (args.map fun _ => .Tint)) args .BR_none (pos s)

def chainFn (params : List Nat) (code : List (RTL.instruction)) : RTL.function :=
  { fn_sig := { sig_args := params.map fun _ => .Xint, sig_res := .Xint, sig_cc := cc_default }
    fn_params := params.map pos, fn_stacksize := ZArith.BinInt.Z.of_nat 0, fn_entrypoint := pos 1
    fn_code := (code.zipIdx 1).foldl (fun c (ins, n) => PTree.set (pos n) ins c)
      (PTree.empty RTL.instruction) }

def callSg : signature := { sig_args := [.Xint], sig_res := .Xint, sig_cc := cc_default }

def debugTests : List (String × RTL.function) :=
  let ba := fun n => builtin_arg.BA (pos n)
  let add := fun a b d s => RTL.instruction.Iop .Osub [pos a, pos b] (pos d) (pos s)
  let many := (List.range 20).map (· + 1)
  [ ("live and dead", chainFn [1, 2] [dbg [ba 1, ba 2] 2, .Ireturn (some (pos 1))]),
    ("dead then live, same shape", chainFn [1, 2] [dbg [ba 2, ba 1] 2, .Ireturn (some (pos 1))]),
    ("live then dead", chainFn [1, 2] [dbg [ba 1, ba 2] 2, .Ireturn (some (pos 1))]),
    ("constants", chainFn [1, 2]
      [dbg [.BA_int (Lib.Integers.Int.repr (ZArith.BinInt.Z.of_nat 3)), ba 2, .BA_int (Lib.Integers.Int.repr (ZArith.BinInt.Z.of_nat 4)), ba 1] 2,
       .Ireturn (some (pos 2))]),
    ("defined then debug", chainFn [1, 2]
      [add 1 2 3 2, dbg [ba 3, ba 1, ba 2] 3, add 3 1 4 4, .Ireturn (some (pos 4))]),
    ("moved value", chainFn [1]
      [.Iop .Omove [pos 1] (pos 2) (pos 2), dbg [ba 2, ba 1] 3, .Ireturn (some (pos 2))]),
    ("across a call", chainFn [1, 2]
      [.Icall callSg (.inr (pos 100)) [pos 1] (pos 3) (pos 2), dbg [ba 1, ba 2, ba 3] 3,
       add 1 2 4 4, add 4 3 5 5, .Ireturn (some (pos 5))]),
    ("twenty live values", chainFn many
      ([dbg (many.map ba) 2] ++ (List.range 19).map (fun j => add (j + 1) (if j = 0 then 2 else 20 + j) (21 + j) (j + 3)) ++
       [.Ireturn (some (pos 39))])),
    ("twenty, half dead", chainFn many
      ([dbg (many.map ba) 2] ++ (List.range 9).map (fun j => add (j + 1) (if j = 0 then 2 else 20 + j) (21 + j) (j + 3)) ++
       [.Ireturn (some (pos 29))])),
    ("two debugs", chainFn [1, 2]
      [dbg [ba 1, ba 2] 2, add 1 2 3 3, dbg [ba 3, ba 2, ba 1] 4, .Ireturn (some (pos 3))]) ]

def runDebug : IO Unit := do
  let cfg := CompCert4Lean.Prototype.cfg
  let mut bad := 0
  for (name, fn) in debugTests do
    let fails := checkFn cfg {} fn
    let valid := match allocate cfg {} fn, RTLtyping.type_function cfg fn with
      | .ok (target, _), .OK env =>
          match Allocation.check_function true cfg fn target env with
          | .OK () => "validated"
          | .Error _ => "REJECTED"
      | .error e, _ => s!"alloc error {e}"
      | _, .Error _ => "ill-typed"
    unless fails.isEmpty && valid == "validated" do bad := bad + 1
    let kept := match allocateTrace cfg {} fn with
      | .ok t => t.function.blocks.toList.flatMap fun (b : XBlock) => b.instructions.filterMap fun
          | XInstruction.builtin (.EF_debug ..) xargs _ => some xargs.length
          | _ => none
      | .error _ => []
    IO.println s!"{name}: {valid}; kept debug operands {kept}; {if fails.isEmpty then "keys ok" else toString fails}"
  IO.println s!"debug: {debugTests.length} functions, {bad} failing"

/-! ## A final dead-code pass

How many instructions a dead-code pass over the final round, with the final liveness, would
change. -/

def changes (f : XFunction) (x : XInstruction) (after : IndexSet) : Bool :=
  match x with
  | .move s d => !(after.contains d || fixedStack f s)
  | .op _ _ d | .load _ _ _ d => !after.contains d
  | .parmove ss ds _ _ => !((ss.zip ds).all fun (s, d) => after.contains d || fixedStack f s)
  | .builtin (.EF_debug ..) args res =>
      let across := setRemove (params_of_builtin_res res) after
      (keepDebugArguments (fun a => (params_of_builtin_arg a).all across.contains) args).length != args.length
  | _ => false

def dceCount (f : XFunction) (L : Liveness) : Nat × Nat :=
  f.blocks.toList.zipIdx.foldl (fun (n, total) (b, i) =>
      let (_, c) := b.instructions.foldr (fun x (after, c) =>
        (liveBefore f x after, c + if changes f x after then 1 else 0))
        (L.after[i]?.getD {}, 0)
      (n + c, total + b.instructions.length)) (0, 0)

/-- The count for the final round, or (with `initial`) for the first liveness, as a check that
`changes` sees what the first dead-code pass removes. -/
def finalDce (cfg : Config.CompilerConfig) (ctx : AllocationContext) (fn : RTL.function)
    (initial : Bool := false) : Option (Nat × Nat) :=
  match allocateTrace cfg ctx fn with
  | .ok t => some (if initial then dceCount t.initial t.initialLiveness else dceCount t.function t.liveness)
  | .error _ => none

open Lean in
def finalDceFile (path : String) (initial : Bool) : IO (Nat × Nat × Nat) := do
  let text ← IO.FS.readFile path
  let r : Except String (Nat × Nat × Nat) := do
    let input ← Json.parse text
    let (source, fresh) ← CompCert4Lean.Prototype.decodeSource input
    let cfg ← CompCert4Lean.Prototype.decodeConfiguration input
    let inl ← CompCert4Lean.Prototype.decodeInlining input
    let ctx ← CompCert4Lean.Prototype.decodeAllocationContext input
    let rtl ← CompCert4Lean.Prototype.Complete.reportRTL cfg inl source fresh
    let mut fns := 0
    let mut changed := 0
    let mut total := 0
    for (_, d) in rtl.prog_defs do
      if let .Gfun (.Internal fn) := d then
        fns := fns + 1
        if let some (c, n) := finalDce cfg ctx fn initial then
          changed := changed + c; total := total + n
    return (fns, changed, total)
  match r with
  | .ok v => return v
  | .error e => IO.println s!"{path}: skipped ({e.take 80})"; return (0, 0, 0)

def runFinalDce (files : List String) (initial : Bool := false) : IO Unit := do
  let mut fns := 0
  let mut changed := 0
  let mut total := 0
  for f in files do
    let (a, c, n) ← finalDceFile f initial
    if c > 0 then IO.println s!"{f}: {c} instructions changed"
    fns := fns + a; changed := changed + c; total := total + n
  IO.println s!"finaldce: {files.length} files, {fns} functions, {total} instructions, {changed} changed"

def main (args : List String) : IO Unit :=
  match args with
  | ["--debug"] => runDebug
  | "--finaldce" :: files => runFinalDce files
  | "--initialdce" :: files => runFinalDce files true
  | _ => runCorpus args
