import CompCert4Lean.Import.Expr

/-!
# Statements and function definitions

A function body goes through the steps the OCaml frontend applies to it:

1. `Unblock`: blocks disappear, block-scope objects become locals of the
   function, and initialisers become assignments, every element and member
   assigned (missing ones get CompCert's default values: `0`, `0.0`,
   `(void *) 0`);
2. `SwitchNorm`: a `switch` body becomes a list of cases, each with the
   statements up to the next label;
3. `StructPassing`: on x86-64, a function returning a structure or union
   returns it through a pointer `_res` passed first, and every call of
   such a function passes the address of a temporary;
4. `Rename`: parameters, locals and temporaries get unique names, `x__N`
   when `x` is taken;
5. `C2C`: the statements become CompCert C statements.

Steps 1 and 2 build an intermediate statement (`IStmt`); step 3's order of
temporaries is computed on it, so that step 4 can name them before step 5
translates the expressions.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes Cfrontend.Cop Cfrontend.Csyntax
open CFrontend.Ast (QualType CType SubobjectStep InitStep LocalVar)

abbrev AStmt := CFrontend.Ast.Stmt

/-- The value an initialisation assignment stores. -/
inductive InitVal where
  | expr (e : AExpr)
  /-- `0` (of type `int`), for integers, enumerations and bit-fields. -/
  | intZero
  /-- `0.0` (of type `double`). -/
  | floatZero
  /-- `(void *) 0`. -/
  | nullPtr
  /-- A character of a string initialiser, as an `int` constant. -/
  | char (v : Nat)
  deriving Inhabited

inductive IExpr where
  | src (e : AExpr)
  /-- The assignment of `v` to the subobject at `path` of the local `var`. -/
  | init (var : String) (path : Array SubobjectStep) (v : InitVal)
  deriving Inhabited

inductive ILabel where
  | case (v : Int)
  | default
  deriving Inhabited, BEq

inductive IStmt where
  | skip
  | do_ (e : IExpr)
  | seq (a b : IStmt)
  | ite (c : AExpr) (a b : IStmt)
  | while_ (c : AExpr) (body : IStmt)
  | doWhile (body : IStmt) (c : AExpr)
  | for_ (init : IStmt) (c : Option AExpr) (step body : IStmt)
  | brk
  | cont
  /-- A normalised switch: its cases in order. -/
  | switch (e : AExpr) (cases : List (ILabel × IStmt))
  /-- A `case` or `default` label, before switch normalisation. -/
  | labeled (l : ILabel) (s : IStmt)
  | label (n : String) (s : IStmt)
  | goto (n : String)
  | ret (e : Option AExpr)
  deriving Inhabited

/-- `Cutil.sseq`: a sequence without `skip`s. -/
def sseq : IStmt → IStmt → IStmt
  | .skip, b => b
  | a, .skip => a
  | a, b => .seq a b

/-! ## Unblock -/

def pathKey (p : Array SubobjectStep) : String :=
  String.intercalate "/" (p.toList.map fun
    | .member c i => s!"m{c}.{i}"
    | .element i => s!"e{i}")

def stepPath : InitStep → Array SubobjectStep
  | .store p _ | .zero p | .string p _ _ => p

def composite (id : Nat) : M CFrontend.Ast.Composite := do
  let some c := (← get).program.composites[id]? | fail s!"internal error: composite {id}"
  return c

/-- The members an initialiser covers: all but unnamed bit-fields. -/
def initMembers (c : CFrontend.Ast.Composite) : List Nat :=
  (List.range c.members.size).filter fun i =>
    let m := c.members[i]!
    !(m.name.isNone && m.bitField.isSome)

def defaultValue (t : QualType) : M InitVal := do
  match t.ty with
  | .int _ | .enum _ => return .intZero
  | .float _ => return .floatZero
  | .pointer _ => return .nullPtr
  | _ => fail "internal error: no default initialiser for this type"

/-- The assignments of the default initialiser at `path`
(`Cutil.default_init`, expanded as `Unblock.local_initializer` does). -/
partial def defaultAssigns (var : String) (path : Array SubobjectStep) (t : QualType) :
    M (List IExpr) := do
  match t.ty with
  | .array elem len =>
      let n := match len with | .fixed n => n | _ => 0
      (List.range n).flatMapM fun i => defaultAssigns var (path.push (.element i)) elem
  | .composite id =>
      let c ← composite id
      if c.isUnion then
        match initMembers c with
        | i :: _ => defaultAssigns var (path.push (.member id i)) c.members[i]!.type
        | [] => fail "internal error: union without members"
      else
        (initMembers c).flatMapM fun i => defaultAssigns var (path.push (.member id i)) c.members[i]!.type
  | _ => return [.init var path (← defaultValue t)]

structure InitIndex where
  byKey : Std.HashMap String InitStep
  prefixes : Std.HashSet String

partial def initGo (ix : InitIndex) (var : String) (path : Array SubobjectStep) (t : QualType) :
    M (List IExpr) := do
  let k := pathKey path
  if ix.prefixes.contains k then
    match t.ty with
    | .array elem len =>
        let n := match len with | .fixed n => n | _ => 0
        (List.range n).flatMapM fun i => initGo ix var (path.push (.element i)) elem
    | .composite id =>
        let c ← composite id
        if c.isUnion then
          let chosen := (initMembers c).find? fun i =>
            let k' := pathKey (path.push (.member id i))
            ix.prefixes.contains k' || ix.byKey.contains k'
          match chosen with
          | some i => initGo ix var (path.push (.member id i)) c.members[i]!.type
          | none => defaultAssigns var path t
        else
          (initMembers c).flatMapM fun i => initGo ix var (path.push (.member id i)) c.members[i]!.type
    | _ => fail "internal error: initialiser path through a scalar"
  else
    match ix.byKey.get? k with
    | some (.store _ v) => return [.init var path (.expr v)]
    | some (.string _ units count) =>
        match t.ty with
        | .array _ len =>
            let n := match len with | .fixed n => n | _ => 0
            return (List.range n).map fun i =>
              .init var (path.push (.element i)) (.char (if i < count then units[i]! else 0))
        | _ => fail "internal error: string initialiser of a non-array"
    | _ => defaultAssigns var path t

/-- The assignments of an automatic object's initialiser
(`Unblock.local_initializer`). -/
def initAssigns (var : String) (t : QualType) (steps : Array InitStep) : M (List IExpr) := do
  let byKey : Std.HashMap String InitStep := steps.foldl (fun m s => m.insert (pathKey (stepPath s)) s) {}
  let prefixes : Std.HashSet String := steps.foldl (fun acc s =>
    let p := stepPath s
    (List.range p.size).foldl (fun acc n => acc.insert (pathKey (p.extract 0 n))) acc) {}
  initGo { byKey, prefixes } var #[] t

/-! ## SwitchNorm -/

inductive SwItem where
  | lbl (l : ILabel)
  | stmt (s : IStmt)

partial def flattenSwitch : List IStmt → List SwItem
  | .seq a b :: rem => flattenSwitch (a :: b :: rem)
  | .labeled l s :: rem => .lbl l :: flattenSwitch (s :: rem)
  | .label n s :: rem => .stmt (.label n .skip) :: flattenSwitch (s :: rem)
  | s :: rem => .stmt s :: flattenSwitch rem
  | [] => []

def groupSwitch : List SwItem → IStmt × List (ILabel × IStmt)
  | [] => (.skip, [])
  | .lbl l :: rem =>
      let (fst, cases) := groupSwitch rem
      (.skip, (l, fst) :: cases)
  | .stmt s :: rem =>
      let (fst, cases) := groupSwitch rem
      (sseq s fst, cases)

/-- `SwitchNorm.all_cases`: the labels of a switch body outside nested
switches, in source order. -/
partial def allCases : IStmt → List ILabel
  | .seq a b | .ite _ a b => allCases a ++ allCases b
  | .while_ _ s | .doWhile s _ | .label _ s => allCases s
  | .for_ i _ st b => allCases i ++ allCases st ++ allCases b
  | .labeled l s => l :: allCases s
  | _ => []

/-- `SwitchNorm.substitute_cases`. -/
partial def substituteCases (table : List (ILabel × String)) (endLabel : String)
    (inloop : Bool) : IStmt → IStmt
  | .seq a b => .seq (substituteCases table endLabel inloop a) (substituteCases table endLabel inloop b)
  | .ite c a b => .ite c (substituteCases table endLabel inloop a) (substituteCases table endLabel inloop b)
  | .while_ c s => .while_ c (substituteCases table endLabel true s)
  | .doWhile s c => .doWhile (substituteCases table endLabel true s) c
  | .for_ i c st b => .for_ (substituteCases table endLabel inloop i) c
      (substituteCases table endLabel inloop st) (substituteCases table endLabel true b)
  | .brk => if inloop then .brk else .goto endLabel
  | .labeled l s => .label ((table.lookup l).getD "") (substituteCases table endLabel inloop s)
  | .label n s => .label n (substituteCases table endLabel inloop s)
  | s => s

/-- `SwitchNorm.normalize_switch`, with the emulation of unstructured
switches under `-funstructured-switch`. -/
def normalizeSwitch (e : AExpr) (body : IStmt) : M IStmt := do
  let (init, cases) := groupSwitch (flattenSwitch [body])
  let all := allCases body
  if (init matches .skip) && cases.length == all.length then
    return .switch e cases
  -- The Lean C frontend accepts an unstructured switch only under
  -- `-funstructured-switch` (its profile rejects them otherwise).
  let mut table : List (ILabel × String) := []
  for l in all do
    let n := (← get).switchLabels + 1
    modify fun s => { s with switchLabels := n }
    table := table ++ [(l, s!"@{n}")]
  let n := (← get).switchLabels + 1
  modify fun s => { s with switchLabels := n }
  let endLabel := s!"@{n}"
  let newBody := substituteCases table endLabel false body
  let table' := if table.any (·.1 == .default) then table else (.default, endLabel) :: table
  return .seq (.switch e (table'.map fun (l, g) => (l, .goto g)))
    (sseq newBody (.label endLabel .skip))

/-- The declared type of a local. -/
def localType (name : String) : M QualType := do
  let some body := (← get).currentBody | fail "internal error: no function"
  match body.locals.find? (·.name == name) with
  | some v => return v.type
  | none => match body.params.find? (·.var.name == name) with
    | some p => return p.var.type
    | none => fail s!"internal error: local {name}"

def stepStmt : Option AExpr → IStmt
  | some e => .do_ (.src e)
  | none => .skip

mutual
/-- `Unblock.unblock_stmt`. -/
partial def unblockStmt (s : AStmt) : M IStmt := do
  match s with
  | .expr e => return .do_ (.src e)
  | .init name steps =>
      let t ← localType name
      let es ← initAssigns name t steps
      return es.foldr (fun e k => sseq (.do_ e) k) .skip
  | .block _ body => unblockBlock body.toList
  | .ite c t e => return .ite c (← unblockStmt t) (← unblockStmt e)
  | .while c b => return .while_ c (← unblockStmt b)
  | .doWhile b c => return .doWhile (← unblockStmt b) c
  | .for c st b =>
      let body ← unblockStmt b
      return .for_ .skip c (stepStmt st) body
  | .switch e b => normalizeSwitch e (← unblockStmt b)
  | .case lo hi s =>
      if lo != hi then unsupported "case ranges"
      else return .labeled (.case lo) (← unblockStmt s)
  | .default s => return .labeled .default (← unblockStmt s)
  | .label n s => return .label n (← unblockStmt s)
  | .goto n => return .goto n
  | .break => return .brk
  | .continue => return .cont
  | .ret e => return .ret e
  | .null => return .skip
  | .vmDecl _ => return .skip
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. => unsupported "variable length arrays"
  | .asm .. => unsupported "inline 'asm' statement with the Lean C frontend"

/-- `Unblock.unblock_block`, which also puts a `for` loop's initialising
expression back in the loop. -/
partial def unblockBlock : List AStmt → M IStmt
  | [] => return .skip
  | .expr e :: .for c st b :: rest => do
      if (← get).forInits.contains (offsetOf e) then
        let body ← unblockStmt b
        let loop : IStmt := .for_ (.do_ (.src e)) c (stepStmt st) body
        return sseq loop (← unblockBlock rest)
      else
        return sseq (.do_ (.src e)) (← unblockBlock (.for c st b :: rest))
  | .init name steps :: rest => do
      -- `Unblock.process_decl`: the initialisation precedes the rest of
      -- the block in one sequence.
      let t ← localType name
      let es ← initAssigns name t steps
      let k ← unblockBlock rest
      return es.foldr (fun e k => sseq (.do_ e) k) k
  | s :: rest => do return sseq (← unblockStmt s) (← unblockBlock rest)
end

/-! ## StructPassing's temporaries -/

/-- The expression C's AST has after conversions that the source does not
write: under the implicit conversions. -/
partial def underImplicit (casts : CastTable) (e : AExpr) : AExpr :=
  match e.node with
  | .conv k x => if isLvalueKind k || casts.contains (offsetOf e) then e else underImplicit casts x
  | _ => e

def isStructCall (e : AExpr) : Bool :=
  match e.node, e.ty.ty with
  | .call .., .composite _ => true
  | _, _ => false

/-- The calls that get a struct-return temporary, in the order
`StructPassing` makes the temporaries. OCaml evaluates constructor and
function arguments right to left, so operands are visited last first. -/
partial def spExpr (casts : CastTable) (e : AExpr) : StateM (Array (Nat × QualType)) Unit := do
  let go := spExpr casts
  match e.node with
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x .. | .bitField x ..
  | .incDec _ _ x _ _ | .ptrIncDec _ _ x _ | .vaArg x => go x
  | .arith _ _ a b | .cmp _ _ a b | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .compoundAssign _ _ a b _ _ _ | .ptrCompoundAssign a b _ _ => go b; go a
  | .ptrAdd p i _ sub =>
      let (a, b) := if !sub && offsetOf i < offsetOf p then (i, p) else (p, i)
      go b; go a
  | .comma a b => go b; go a
  | .cond c a b => go b; go a; go c
  | .assign l r =>
      let r' := underImplicit casts r
      match r'.node with
      | .call fn args _ => go l; spCall casts r' fn args
      | _ => go r; go l
  | .call fn args _ => spCall casts e fn args
  | .builtin _ args => for a in args.toList.reverse do go a
  | .compoundLit _ steps => for st in steps do
      match st with
      | .store _ v => go v
      | _ => pure ()
  | _ => pure ()
where
  spCall (casts : CastTable) (call fn : AExpr) (args : Array AExpr) : StateM (Array (Nat × QualType)) Unit := do
    match calleeName? fn with
    | some "__builtin_annot" | some "__builtin_annot_intval" | some "__builtin_ais_annot" =>
        for a in args do spExpr casts a
    | _ =>
        spExpr casts fn
        for a in args.toList.reverse do spExpr casts a
        if isStructCall call then modify (·.push (offsetOf call, call.ty))

def spInit (casts : CastTable) : InitVal → StateM (Array (Nat × QualType)) Unit
  | .expr v =>
      let v' := underImplicit casts v
      match v'.node with
      | .call fn args _ => spExpr.spCall casts v' fn args
      | _ => spExpr casts v
  | _ => pure ()

partial def spStmt (casts : CastTable) : IStmt → StateM (Array (Nat × QualType)) Unit
  | .do_ (.src e) => spExpr casts e
  | .do_ (.init _ _ v) => spInit casts v
  | .seq a b => do spStmt casts b; spStmt casts a
  | .ite c a b => do spStmt casts b; spStmt casts a; spExpr casts c
  | .while_ c b => do spStmt casts b; spExpr casts c
  | .doWhile b c => do spExpr casts c; spStmt casts b
  | .for_ i c st b => do
      spStmt casts b; spStmt casts st
      if let some c := c then spExpr casts c
      spStmt casts i
  | .switch e cases => do
      for (_, s) in cases.reverse do spStmt casts s
      spExpr casts e
  | .labeled _ s | .label _ s => spStmt casts s
  | .ret (some e) => spExpr casts e
  | _ => pure ()

/-! ## Rename -/

/-- `Rename.rename`: the name itself, or `name__N` for the first `N` that
is free. -/
def renameIn (used : Std.HashSet String) (base : String) : String × Std.HashSet String :=
  if !used.contains base then (base, used.insert base) else
    let rec find (n : Nat) (fuel : Nat) : String :=
      match fuel with
      | 0 => s!"{base}__{n}"
      | fuel + 1 =>
          let c := s!"{base}__{n}"
          if used.contains c then find (n + 1) fuel else c
    let c := find 1 (used.size + 1)
    (c, used.insert c)

/-! ## C2C -/

def ptrTo (t : type) : type := .Tpointer t noattr

/-- The lvalue an initialisation assigns. -/
def initLvalue (var : String) (path : Array SubobjectStep) : M expr := do
  let some info := (← get).locals.get? var | fail s!"internal error: local {var}"
  let mut cur : expr := .Evar (← intern info.name) info.type
  for st in path do
    match st with
    | .element i =>
        let p ← ebinop .Oadd (← evalof cur) (econstInt i .Signed)
        cur ← ederef p
    | .member c i => cur ← efield (← evalof cur) (← memberName c i)
  return cur

def convInit (var : String) (path : Array SubobjectStep) (v : InitVal) : M expr := do
  let lhs ← initLvalue var path
  match v with
  | .expr e =>
      let casts := (← get).castOperands
      let e' := underImplicit casts e
      match e'.node with
      | .call fn args _ =>
          if isStructCall e' then return ← convCall .effects (some lhs) fn args e'
          eassign lhs (← convRV .val e)
      | _ => eassign lhs (← convRV .val e)
  | .intZero => eassign lhs (econstInt 0 .Signed)
  | .char c => eassign lhs (econstInt c .Signed)
  | .floatZero => eassign lhs (.Eval (.Vfloat Lib.Floats.Float.zero) (.Tfloat .F64 noattr))
  | .nullPtr => eassign lhs (← ecast (ptrTo .Tvoid) (econstInt 0 .Signed))

/-- A case label's value, as `C2C.convertSwitchCase` reads it: unsigned,
modulo 2^32 or 2^64. -/
def caseValue (is64 : Bool) (v : Int) : Z :=
  zInt (if is64 then v % 2 ^ 64 else v % 2 ^ 32)

/-- `C2C.convertStmt`, in its order of translation. -/
partial def convStmt : IStmt → M statement
  | .skip => return .Sskip
  | .do_ (.src e) => return .Sdo (← convRV .effects e)
  | .do_ (.init var path v) => return .Sdo (← convInit var path v)
  | .seq a b => do
      let s1 ← convStmt a
      let s2 ← convStmt b
      return .Ssequence s1 s2
  | .ite c a b => do
      let te ← convRV .val c
      let s2 ← convStmt b
      let s1 ← convStmt a
      return .Sifthenelse te s1 s2
  | .while_ c b => do
      let te ← convRV .val c
      return .Swhile te (← convStmt b)
  | .doWhile b c => do
      let te ← convRV .val c
      return .Sdowhile te (← convStmt b)
  | .for_ i c st b => do
      let te ← match c with
        | some c => convRV .val c
        | none => pure (econstInt 1 .Signed)
      let s3 ← convStmt b
      let s2 ← convStmt st
      let s1 ← convStmt i
      return .Sfor s1 te s2 s3
  | .brk => return .Sbreak
  | .cont => return .Scontinue
  | .switch e cases => do
      let te ← convRV .val e
      let is64 := match typeof te with | .Tlong .. => true | _ => false
      let mut ls : labeled_statements := .LSnil
      for (l, s) in cases.reverse do
        let lbl := match l with
          | .case v => some (caseValue is64 v)
          | .default => none
        ls := .LScons lbl (← convStmt s) ls
      return .Sswitch te ls
  | .labeled .. => unsupported "'case' statement not in 'switch' statement"
  | .label n s => do return .Slabel (← intern n) (← convStmt s)
  | .goto n => do return .Sgoto (← intern n)
  | .ret none => return .Sreturn none
  | .ret (some e) => do
      match (← get).structReturn with
      | some ptrTy =>
          let some resName := (← get).locals.get? "_res" | fail "internal error: _res"
          let dst ← ederef (← evalof (.Evar (← intern resName.name) ptrTy))
          let r ← convRV .val e
          return .Ssequence (.Sdo (← eassign dst r)) (.Sreturn none)
      | none => return .Sreturn (some (← convRV .val e))

/-- The Lean C frontend puts `main`'s implicit `return 0` (C11 5.1.2.2.3)
at the end of the body's block, at the position of the definition;
CompCert's Elab sequences it after the block. -/
def unblockBody (f : CFrontend.Ast.FunctionDecl) (body : CFrontend.Ast.FunctionBody) : M IStmt := do
  if let .block ls stmts := body.body then
    if let some (.ret (some e)) := stmts.back? then
      if f.name == "main" && e.loc.offset ≤ f.loc.offset then
        return sseq (← unblockStmt (.block ls stmts.pop)) (.ret (some e))
  unblockStmt body.body

/-- A function definition (`C2C.convertFundef`). `used` are the names
Rename has given before it. -/
def convFunction (f : CFrontend.Ast.FunctionDecl) (body : CFrontend.Ast.FunctionBody)
    (used : Std.HashSet String) : M function := do
  let flags := (← get).flags
  if f.type.variadic && !flags.varargCalls then
    unsupported "variable-argument function (consider adding option [-fvararg-calls])"
  if body.knr && body.params.any (fun p => !p.incoming.same p.var.type) then
    unsupported "K&R parameter promotion"
  modify fun s => { s with currentBody := some body, locals := {}, tempNames := {}, structReturn := none }
  let ist ← unblockBody f body
  let casts := (← get).castOperands
  let ((), calls) := (spStmt casts ist).run #[]
  -- Rename: parameters, locals, then temporaries.
  let ret ← convType f.type.ret
  let sret := isCompositeType ret
  let mut used := used
  let mut params : Array (Ident × type) := #[]
  let mut locals : Std.HashMap String LocalInfo := {}
  if sret then
    let (n, u) := renameIn used "_res"
    used := u
    locals := locals.insert "_res" { name := n, type := ptrTo ret }
    params := params.push (← intern n, ptrTo ret)
  for p in body.params do
    let (n, u) := renameIn used p.var.source
    used := u
    let t ← convType p.var.type
    locals := locals.insert p.var.name { name := n, type := t }
    params := params.push (← intern n, t)
  let mut vars : Array (Ident × type) := #[]
  for v in body.locals do
    let base := if v.source.isEmpty then "__compound" else v.source
    let (n, u) := renameIn used base
    used := u
    let t ← convType v.type
    locals := locals.insert v.name { name := n, type := t }
    vars := vars.push (← intern n, t)
  let mut tempNames : Std.HashMap Nat String := {}
  let mut temps : Array (Ident × type) := #[]
  for (c, t) in calls do
    let (n, u) := renameIn used "_res"
    used := u
    tempNames := tempNames.insert c n
    temps := temps.push (← intern n, stripAttrs (← convType t))
  modify fun s => { s with locals, tempNames, structReturn := if sret then some (ptrTo ret) else none }
  let fnBody ← convStmt ist
  let cc : Common.AST.calling_convention :=
    { cc_vararg := if f.type.variadic then some (zOfNat params.size) else none,
      cc_unproto := false, cc_structret := sret }
  return { fn_return := if sret then .Tvoid else ret, fn_callconv := cc,
           fn_params := params.toList, fn_vars := (vars ++ temps).toList, fn_body := fnBody }

end CompCert4Lean.Import
