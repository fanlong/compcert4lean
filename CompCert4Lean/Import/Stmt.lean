import CompCert4Lean.Import.Asm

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
open LeanCFrontend.Ast (QualType CType SubobjectStep InitStep LocalVar)

abbrev AStmt := LeanCFrontend.Ast.Stmt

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
  /-- An `asm` statement, with its output lvalues and input expressions. -/
  | asm (info : LeanCFrontend.Ast.AsmInfo) (outputs inputs : Array AExpr)
  deriving Inhabited

/-- `Cutil.sseq`: a sequence without `skip`s. -/
def sseq : IStmt → IStmt → IStmt
  | .skip, b => b
  | a, .skip => a
  | a, b => .seq a b

/-! ## Unblock -/

/-- The body without the declaration points of uninitialised objects
(lean-c-frontend #60): an `init` with no steps, which only marks where a
declaration without an initialiser is (C11 6.7.9p10). Elab keeps such a
declaration as `Sdecl` with no initialiser, and `Unblock.process_decl`
makes it nothing, neither an assignment nor a statement; so does the
translator. An `init` with steps is an initialiser (the frontend gives
every initialiser at least one step), and stays. A declaration point
where a statement is expected (after a label, which C99 does not allow
and CompCert's parser rejects) becomes the null statement. -/
partial def dropDeclarationPoints : AStmt → AStmt
  | .block ls body =>
      .block ls (body.filterMap fun
        | .init _ #[] => none
        | s => some (dropDeclarationPoints s))
  | .init _ #[] => .null
  | .ite c t e => .ite c (dropDeclarationPoints t) (dropDeclarationPoints e)
  | .while c b => .while c (dropDeclarationPoints b)
  | .doWhile b c => .doWhile (dropDeclarationPoints b) c
  | .for c st b i => .for c st (dropDeclarationPoints b) i
  | .switch e b => .switch e (dropDeclarationPoints b)
  | .case lo hi s => .case lo hi (dropDeclarationPoints s)
  | .default s => .default (dropDeclarationPoints s)
  | .label n s => .label n (dropDeclarationPoints s)
  | .vlaExit ns j => .vlaExit ns (dropDeclarationPoints j)
  | s => s

/-! ## Initialiser temporaries -/

/-- Whether a local is one of the frontend's initialiser temporaries
(`__initv.N`, lean-c-frontend #166). -/
def isInitTemp (name : String) : Bool := name.startsWith "__initv."

/-- The steps of an initialiser with each read of a pending temporary
replaced by the value the temporary was initialised with, and the
temporaries so replaced. -/
def substInitTemps (pending : Array (String × AExpr)) (steps : Array InitStep) :
    Array InitStep × Array String := Id.run do
  let mut used : Array String := #[]
  let mut out : Array InitStep := #[]
  for st in steps do
    match st with
    | .store p v =>
        let read? : Option String := match v.node with
          | .conv .lvalue x false _ => match x.node with
              | .var (.local n) => some n
              | _ => none
          | _ => none
        match read? >>= fun n => (pending.find? (·.1 == n)).map (n, ·.2) with
        | some (n, e) =>
            used := used.push n
            out := out.push (.store p e)
        | none => out := out.push st
    | _ => out := out.push st
  return (out, used)

mutual
/-- The body with the frontend's initialiser temporaries put back
(lean-c-frontend #166). The frontend evaluates a value of an automatic
object's initialiser that names the object, after the first step, into a
temporary `__initv.N` initialised just before the object's `init`, whose
step then reads it. Elab has no such temporary: the initialiser keeps the
value, and `Unblock.local_initializer` evaluates each value at its own
assignment, in layout order (`initAssigns`). So each temporary's value goes
back into the step that reads it, and its `init` and the local disappear;
the names returned are those removed. A temporary whose `init` is not
followed by an initialiser that reads it stays as it is. -/
partial def undoInitTemps : AStmt → StateM (Array String) AStmt
  | .block ls body => do
      let body ← undoInitTempsIn body
      let gone ← get
      return .block (ls.filter (!gone.contains ·)) body
  | .ite c t e => do return .ite c (← undoInitTemps t) (← undoInitTemps e)
  | .while c b => do return .while c (← undoInitTemps b)
  | .doWhile b c => do return .doWhile (← undoInitTemps b) c
  | .for c st b i => do return .for c st (← undoInitTemps b) i
  | .switch e b => do return .switch e (← undoInitTemps b)
  | .case lo hi s => do return .case lo hi (← undoInitTemps s)
  | .default s => do return .default (← undoInitTemps s)
  | .label n s => do return .label n (← undoInitTemps s)
  | .vlaExit ns j => do return .vlaExit ns (← undoInitTemps j)
  | s => return s

/-- `undoInitTemps` on the statements of a block. -/
partial def undoInitTempsIn (body : Array AStmt) : StateM (Array String) (Array AStmt) := do
  let mut out : Array AStmt := #[]
  -- The temporaries' `init`s since the last other statement.
  let mut pending : Array (String × AExpr × AStmt) := #[]
  for s in body do
    match s with
    | .init x steps =>
        if isInitTemp x then
          if let #[.store #[] v] := steps then
            pending := pending.push (x, v, s)
            continue
        let (steps', used) := substInitTemps (pending.map fun (n, v, _) => (n, v)) steps
        for (n, _, st) in pending do
          if !used.contains n then out := out.push st
        modify (· ++ used)
        pending := #[]
        out := out.push (.init x steps')
    | _ =>
        for (_, _, st) in pending do out := out.push st
        pending := #[]
        out := out.push (← undoInitTemps s)
  for (_, _, st) in pending do out := out.push st
  return out
end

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
  | .for c st b _ =>
      let body ← unblockStmt b
      return .for_ .skip c (stepStmt st) body
  | .switch e b => normalizeSwitch e (← unblockStmt b)
  | .case lo hi s =>
      if lo != hi then unsupported "case ranges"
      else return .labeled (.case lo) (← unblockStmt s)
  | .default s => return .labeled .default (← unblockStmt s)
  | .label n s => return .label n (← unblockStmt s)
  | .goto n => return .goto n
  | .computedGoto _ => labelsAsValues
  | .break => return .brk
  | .continue => return .cont
  | .ret e => return .ret e
  | .null => return .skip
  | .vmDecl _ => return .skip
  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmStatic .. => excluded "variable length arrays"
  | .asm info outs ins => return .asm info outs ins
  | .pragma _ => return .skip

/-- `Unblock.unblock_block`, which also puts a `for` loop's initialising
expression back in the loop. Elab keeps an expression clause in the loop,
`Sfor (Sdo e)`, and a declaration clause before it, in a block of the
declarations and the loop, `Sfor Sskip`, whose initialisations Unblock
makes the assignments before it; the frontend has the clause's statements
before the loop in both cases, and `ForInit` says which. -/
partial def unblockBlock : List AStmt → M IStmt
  | [] => return .skip
  | .expr e :: .for c st b .expr :: rest => do
      let body ← unblockStmt b
      let loop : IStmt := .for_ (.do_ (.src e)) c (stepStmt st) body
      return sseq loop (← unblockBlock rest)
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

/-- The calls that get a struct-return temporary, in the order
`StructPassing` makes the temporaries. OCaml evaluates constructor and
function arguments right to left, so operands are visited last first. -/
partial def spExpr (e : AExpr) : StateM (Array (Nat × QualType)) Unit := do
  let go := spExpr
  match e.node with
  | .conv _ x _ _ | .unary _ _ x | .logNot x | .deref x _ | .addrOf x | .member x .. | .bitField x ..
  | .incDec _ _ x _ _ _ | .ptrIncDec _ _ x _ | .vaArg x => go x
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ | .intPtrAddAssign a b _ _ => go b; go a
  | .ptrAdd p i _ sub =>
      let (a, b) := if !sub && offsetOf i < offsetOf p then (i, p) else (p, i)
      go b; go a
  | .comma a b => go b; go a
  | .cond c a b => go b; go a; go c
  | .assign l r =>
      let r' := stripImplicit r
      match r'.node with
      | .call fn args _ _ => go l; spCall r' fn args
      | _ => go r; go l
  | .call fn args _ _ => spCall e fn args
  | .builtin .embedder args "__builtin_annot" _ | .builtin .embedder args "__builtin_ais_annot" _ =>
      for a in args do go a
  | .builtin _ args _ _ => for a in args.toList.reverse do go a
  | .compoundLit _ steps => for st in steps do
      match st with
      | .store _ v => go v
      | _ => pure ()
  | _ => pure ()
where
  spCall (call fn : AExpr) (args : Array AExpr) : StateM (Array (Nat × QualType)) Unit := do
    match calleeName? fn with
    | some "__builtin_annot_intval" =>
        for a in args do spExpr a
    | _ =>
        spExpr fn
        for a in args.toList.reverse do spExpr a
        if isStructCall call then modify (·.push (offsetOf call, call.ty))

def spInit : InitVal → StateM (Array (Nat × QualType)) Unit
  | .expr v =>
      let v' := stripImplicit v
      match v'.node with
      | .call fn args _ _ => spExpr.spCall v' fn args
      | _ => spExpr v
  | _ => pure ()

partial def spStmt : IStmt → StateM (Array (Nat × QualType)) Unit
  | .do_ (.src e) => spExpr e
  | .do_ (.init _ _ v) => spInit v
  | .seq a b => do spStmt b; spStmt a
  | .ite c a b => do spStmt b; spStmt a; spExpr c
  | .while_ c b => do spStmt b; spExpr c
  | .doWhile b c => do spExpr c; spStmt b
  | .for_ i c st b => do
      spStmt b; spStmt st
      if let some c := c then spExpr c
      spStmt i
  | .switch e cases => do
      for (_, s) in cases.reverse do spStmt s
      spExpr e
  | .labeled _ s | .label _ s => spStmt s
  | .ret (some e) => spExpr e
  -- `StructPassing.transf_stmt` maps the inputs, then the outputs.
  | .asm _ outs ins => do
      for e in ins do spExpr e
      for e in outs do spExpr e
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


/-- A case label's value, as `C2C.convertSwitchCase` reads it: unsigned,
modulo 2^32 or 2^64. -/
def caseValue (is64 : Bool) (v : Int) : Z :=
  zInt (if is64 then v % 2 ^ 64 else v % 2 ^ 32)

/-- `C2C.convertAsm`: the `EF_inline_asm` builtin of an `asm` statement, assigned to its
register output if it has one. -/
def convAsm (info : LeanCFrontend.Ast.AsmInfo) (outs ins : Array AExpr) : M expr := do
  unless (← get).flags.inlineAsm do
    unsupported "inline 'asm' statement (consider adding option [-finline-asm])"
  let (txt, output, inputs) ← asmTransf info outs ins
  -- `Cutil.eaddrof`: the address of `*p` is `p`; that of `p[i]`, which
  -- CompCert's C has as `Oindex`, not `Oderef`, stays an address.
  let inputs := inputs.map fun
    | .address lv => match lv.node with
        | .deref p false => AsmArg.value p
        | _ => .address lv
    | a => a
  let clobbers := info.clobbers.toList.map String.toUpper
  -- `convertTypAnnotArgs`: the types after the usual unary conversions; an address is a
  -- pointer without attributes.
  let tinputs ← inputs.mapM fun
    | .value e => annotArgType e
    | .address lv => do return .Tpointer (← convType lv.ty) noattr
  let toutput ← match output with
    | some lhs => convType lhs.ty
    | none => pure .Tvoid
  -- `convertExprList`, right to left; each operand is an `Unblock.expand_expr` boundary.
  let mut args : List expr := []
  for a in inputs.reverse do
    let r ← match a with
      | .value e => convTop .val e
      | .address lv => expandExpr (do eaddrof (← convLV lv))
    args := r :: args
  let e : expr := .Ebuiltin
    (.EF_inline_asm (rocqString txt) (signature_of_type tinputs toutput Common.AST.cc_default)
      (clobbers.map rocqString))
    tinputs (exprList args) toutput
  match output with
  | none => return e
  | some lhs => return .Eassign (← convLV lhs) e toutput

/-- `C2C.convertStmt`, in its order of translation. -/
partial def convStmt : IStmt → M statement
  | .skip => return .Sskip
  | .do_ (.src e) => return .Sdo (← convTop .effects e)
  | .do_ (.init var path v) => return .Sdo (← convInit var path v)
  | .seq a b => do
      let s1 ← convStmt a
      let s2 ← convStmt b
      return .Ssequence s1 s2
  | .ite c a b => do
      let te ← convTop .val c
      let s2 ← convStmt b
      let s1 ← convStmt a
      return .Sifthenelse te s1 s2
  | .while_ c b => do
      let te ← convTop .val c
      return .Swhile te (← convStmt b)
  | .doWhile b c => do
      let te ← convTop .val c
      return .Sdowhile te (← convStmt b)
  | .for_ i c st b => do
      let te ← match c with
        | some c => convTop .val c
        | none => pure (econstInt 1 .Signed)
      let s3 ← convStmt b
      let s2 ← convStmt st
      let s1 ← convStmt i
      return .Sfor s1 te s2 s3
  | .brk => return .Sbreak
  | .cont => return .Scontinue
  | .switch e cases => do
      let te ← convTop .val e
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
          let r ← convTop .val e
          return .Ssequence (.Sdo (← eassign dst r)) (.Sreturn none)
      | none => return .Sreturn (some (← convTop .val e))
  | .asm info outs ins => do return .Sdo (← convAsm info outs ins)

/-- The Lean C frontend puts `main`'s implicit `return 0` (C11 5.1.2.2.3)
at the end of the body's block, at the position of the definition;
CompCert's Elab sequences it after the block. -/
def unblockBody (f : LeanCFrontend.Ast.FunctionDecl) (body : LeanCFrontend.Ast.FunctionBody) : M IStmt := do
  if let .block ls stmts := body.body then
    if let some (.ret (some e)) := stmts.back? then
      if f.name == "main" && e.loc.offset ≤ f.loc.offset then
        return sseq (← unblockStmt (.block ls stmts.pop)) (.ret (some e))
  unblockStmt body.body

/-! ## The order of the locals -/

/-- The compound literals of an expression, in the order Unblock's list of
locals has them. Unblock adds each local at the front of the list as it
meets it, and meets an expression's operands left to right, a call's
arguments before its function, and a conditional's operands last first
(OCaml evaluates constructor arguments right to left); the list is then in
the reverse order. A literal comes before those of its initialiser. -/
partial def compoundsOf (e : AExpr) : List String :=
  match e.node with
  | .compoundLit n _ => n :: (exprChildren e).reverse.flatMap compoundsOf
  | .call f args _ _ => compoundsOf f ++ args.toList.reverse.flatMap compoundsOf
  | .cond a b c => compoundsOf a ++ compoundsOf b ++ compoundsOf c
  | _ => (exprChildren e).reverse.flatMap compoundsOf

/-- The compound literals of a body, by statement: those of a declaration's
initialiser with the declared local (Unblock adds the local, then the
literals of its initialiser). Statements come in source order, as Unblock
processes a block's rest before its head. -/
partial def compoundGroups : AStmt → List (Option String × List String)
  | .expr e => [(none, compoundsOf e)]
  | .init n steps => [(some n, steps.toList.reverse.flatMap fun
      | .store _ v => compoundsOf v
      | _ => [])]
  | .block _ b => b.toList.flatMap compoundGroups
  | .ite c t e => (none, compoundsOf c) :: compoundGroups t ++ compoundGroups e
  | .while c b => (none, compoundsOf c) :: compoundGroups b
  | .doWhile b c => compoundGroups b ++ [(none, compoundsOf c)]
  | .for c st b _ => (none, (c.map compoundsOf).getD []) :: (none, (st.map compoundsOf).getD []) ::
      compoundGroups b
  | .switch e b => (none, compoundsOf e) :: compoundGroups b
  | .case _ _ s | .default s | .label _ s => compoundGroups s
  | .ret (some e) => [(none, compoundsOf e)]
  | _ => []

/-- The locals of a body in the order of `Unblock.unblock_fundef`'s list:
the frontend's order, declaration order, with each statement's compound
literals in Unblock's order and before a local they initialise. -/
def unblockLocals (body : LeanCFrontend.Ast.FunctionBody) : Array LocalVar := Id.run do
  let groups := (compoundGroups body.body).toArray
  let mut groupOf : Std.HashMap String Nat := {}
  let mut anchorOf : Std.HashMap String Nat := {}
  for h : g in [0:groups.size] do
    let (anchor, names) := groups[g]
    for n in names do groupOf := groupOf.insert n g
    if let some a := anchor then
      if !names.isEmpty then anchorOf := anchorOf.insert a g
  let byName : Std.HashMap String LocalVar := body.locals.foldl (fun m v => m.insert v.name v) {}
  let mut done : Std.HashSet Nat := {}
  let mut emitted : Std.HashSet String := {}
  let mut out : Array LocalVar := #[]
  for v in body.locals do
    let g? := (groupOf.get? v.name).orElse fun _ => anchorOf.get? v.name
    if let some g := g? then
      if !done.contains g then
        done := done.insert g
        for n in groups[g]!.2 do
          if let some w := byName.get? n then
            if !emitted.contains n then
              out := out.push w
              emitted := emitted.insert n
    if !emitted.contains v.name then
      out := out.push v
      emitted := emitted.insert v.name
  return out

/-- The translator's name for the incoming value of a promoted K&R
parameter (not a C identifier, so no local has it). -/
def incomingName (param : String) : String := s!"<incoming {param}>"

/-- A function definition (`C2C.convertFundef`). `used` are the names
Rename has given before it. -/
def convFunction (f : LeanCFrontend.Ast.FunctionDecl) (body : LeanCFrontend.Ast.FunctionBody)
    (used : Std.HashSet String) : M function := do
  let flags := (← get).flags
  if f.type.variadic && !flags.varargCalls then
    unsupported "variable-argument function (consider adding option [-fvararg-calls])"
  modify fun s => { s with currentBody := some body, locals := {}, tempNames := {}, structReturn := none }
  -- A K&R parameter whose type the default argument promotions change
  -- (`char`, `short`, `float`) is passed at the promoted type, and a local
  -- of the declared type is initialised from it at entry
  -- (`Elab.elab_KR_function_parameters`, whose extra declarations open the
  -- body).
  -- Qualifiers are ignored (`compatible_types AttrIgnoreTop`).
  let promoted := if body.knr then body.params.filter (fun p => !p.incoming.ty.same p.var.type.ty) else #[]
  let ist := promoted.foldr (fun p k =>
    let v : AExpr := .mk (.var (.local (incomingName p.var.name))) p.incoming .lvalue p.var.loc
    let e : AExpr := .mk (.conv .lvalue v false false) p.incoming.unqual .rvalue p.var.loc
    sseq (.do_ (.init p.var.name #[] (.expr e))) k) (← unblockBody f body)
  let ((), calls) := (spStmt ist).run #[]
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
    let isPromoted := promoted.any (·.var.name == p.var.name)
    let (t, alignas) ← if isPromoted then pure (← convType p.incoming, none)
      else objectType p.var.type p.var.explicitAlign
    locals := locals.insert (if isPromoted then incomingName p.var.name else p.var.name)
      { name := n, type := t, alignas }
    params := params.push (← intern n, t)
  let mut vars : Array (Ident × type) := #[]
  for p in promoted do
    let (n, u) := renameIn used p.var.source
    used := u
    let (t, alignas) ← objectType p.var.type p.var.explicitAlign
    locals := locals.insert p.var.name { name := n, type := t, alignas }
    vars := vars.push (← intern n, t)
  for v in unblockLocals body do
    let base := if v.source.isEmpty then "__compound" else v.source
    let (n, u) := renameIn used base
    used := u
    let (t, alignas) ← objectType v.type v.explicitAlign
    locals := locals.insert v.name { name := n, type := t, alignas }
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
