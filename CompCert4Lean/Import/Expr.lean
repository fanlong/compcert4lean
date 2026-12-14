import CompCert4Lean.Import.Typing
import CompCert4Lean.Import.Builtins
import CompCert4Lean.Import.Float

/-!
# Expressions

The frontend's expressions become CompCert C expressions as the OCaml
frontend makes them (`cfrontend/C2C.ml`, `convertExpr` and `convertLvalue`,
after `cparser/StructPassing.ml`):

* implicit conversions disappear, since CompCert C applies them itself; the
  casts the source writes are kept (see `Casts.lean` for how they are told
  apart);
* every node is built with the type-annotating constructors of `Typing.lean`;
* `a[i]` is `*(a + i)`, `p->f` is `(*p).f`, prefix `++x` is `x += 1`;
* string literals are the read-only globals `__stringlit_N`, numbered in the
  order C2C meets them (it converts operands right to left);
* a call of a function returning a structure or union passes the address of
  a temporary as the first argument, as `StructPassing` does on x86-64.

The subexpressions are translated in C2C's order, so that string literals
and temporaries are numbered as there.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes Cfrontend.Cop Cfrontend.Csyntax
open CFrontend.Ast (ConvKind ExprNode VarRef QualType CType Builtin ArithOp CmpOp UnaryArith
  SubobjectStep InitStep)

abbrev AExpr := CFrontend.Ast.Expr

/-- Whether a value is used (`Val`) or only evaluated for its effects. -/
inductive Ctx where
  | val
  | effects
  deriving BEq

def offsetOf (e : AExpr) : Nat := e.loc.offset

def globalName (sym : String) : M String := do
  return (← get).globalNames.getD sym sym

def unsupported {α : Type} (what : String) : M α := fail s!"unsupported feature: {what}"

/-! ## Members -/

def memberName (comp idx : Nat) : M Ident := do
  let some names := (← get).memberNames.get? comp | fail s!"internal error: members of composite {comp}"
  let some n := names[idx]? | fail "internal error: member index"
  intern n

def fieldType (f : Ident) : List member → Option type
  | [] => none
  | m :: ms => if name_member m == f then some (type_member m) else fieldType f ms

/-- `Ctyping.efield`. -/
def efield (r : expr) (f : Ident) : M expr := do
  match typeof r with
  | .Tstruct id a | .Tunion id a =>
      let some co := Lib.Maps.PTree.get id (← get).compEnv | typeErr "unbound composite"
      let some ty := fieldType f co.co_members | typeErr "unknown field"
      let ty := if a.attr_volatile then addVolatile ty else ty
      return .Efield r f ty
  | _ => typeErr "argument of . is not a struct or union"

/-! ## String literals -/

def stringElemType (k : CFrontend.IntKind) : M type := do
  match k with
  | .char | .schar => return .Tint .I8 .Signed noattr
  | .uchar => return .Tint .I8 .Unsigned noattr
  | k => intType k noattr

/-- The global of a string literal, by content, as C2C's
`name_for_string_literal` numbers it. -/
def stringLiteral (sym : String) : M expr := do
  let p := (← get).program
  let some sd := p.strings.find? (·.symbol == sym) | fail s!"internal error: string {sym}"
  let key := s!"{repr sd.elem}:{sd.units}"
  let elemTy ← stringElemType sd.elem
  let ty := Cfrontend.Ctypes.type.Tarray elemTy (zOfNat sd.units.size) noattr
  match (← get).strings.get? key with
  | some lit => return .Evar (← intern lit.name) ty
  | none =>
      let name := s!"__stringlit_{(← get).stringOrder.size + 1}"
      modify fun s => { s with strings := s.strings.insert key { name, elem := sd.elem, units := sd.units },
                               stringOrder := s.stringOrder.push key }
      return .Evar (← intern name) ty

/-! ## Constants -/

def constInt (v : Int) (t : type) : M expr := do
  match t with
  | .Tint _ sg _ => return econstInt v sg
  | .Tlong sg _ => return econstLong v sg
  | _ => fail "internal error: integer constant of non-integer type"

def constFloat (v : CFrontend.Ast.FloatBits) (t : type) : M expr := do
  match t with
  | .Tfloat sz _ =>
      unless floatSizeOf v == sz do fail "internal error: floating constant of another format than its type"
      return .Eval (floatVal v) (.Tfloat sz noattr)
  | _ => fail "internal error: floating constant of non-floating type"

/-! ## Recovering casts -/

def isCastKind : ConvKind → Bool
  | .cast | .toVoid | .pointerToPointer | .toBool | .nullToPointer | .intToPointer
  | .pointerToInt => true
  | _ => false

def isLvalueKind : ConvKind → Bool
  | .lvalue | .arrayDecay | .functionDecay => true
  | _ => false

/-- Whether a type has the shape a cast's type name gives. -/
partial def shapeMatches (depth : Nat) (base : ShapeBase) (t : QualType) : M Bool := do
  if depth > 0 then
    match t.ty with
    | .pointer p => shapeMatches (depth - 1) base p
    | _ => return false
  else
    let p := (← get).program
    match base with
    | .unknown => return true
    | .void => return (match t.ty with | .void => true | _ => false)
    | .other => return (match t.ty with | .void | .composite _ | .pointer _ => false | _ => true)
    | .tag isUnion name =>
        match t.ty with
        | .composite id => return (p.composites[id]?.map fun c => c.tag == some name && c.isUnion == isUnion).getD false
        | _ => return false
    | .typedefName n =>
        match p.typedefs.find? (·.1 == n) with
        | some (_, q) => return CType.same q.ty t.ty
        | none => return true

def stripAttrs (t : type) : type := change_attributes (fun _ => noattr) t

/-! ## Struct-return calls -/

/-- Whether a function returning this type returns it through a pointer
(`StructPassing.classify_return` with x86-64's `SR_ref`). -/
def isCompositeType : type → Bool
  | .Tstruct .. | .Tunion .. => true
  | _ => false

/-- The struct-return temporary of a call. Its name was chosen before the
body is translated (`Stmt.lean`), in the order `StructPassing` makes the
temporaries. -/
def newTemp (call : Nat) (ty : type) : M expr := do
  let some name := (← get).tempNames.get? call | fail "internal error: struct-return temporary"
  return .Evar (← intern name) (stripAttrs ty)

/-- The arithmetic operators. -/
def arithOp : ArithOp → binary_operation
  | .add => .Oadd | .sub => .Osub | .mul => .Omul | .div => .Odiv | .rem => .Omod
  | .shl => .Oshl | .shr => .Oshr | .bitAnd => .Oand | .bitXor => .Oxor | .bitOr => .Oor

def cmpOp : CmpOp → binary_operation
  | .lt => .Olt | .gt => .Ogt | .le => .Ole | .ge => .Oge | .eq => .Oeq | .ne => .One

/-- An expression without its implicit conversions, other than lvalue
conversion and decay. -/
partial def stripImplicit (e : AExpr) : AExpr :=
  match e.node with
  | .conv k x => if isLvalueKind k || isCastKind k then e else stripImplicit x
  | _ => e

/-- The name of a function called directly. -/
def calleeName? (fn : AExpr) : Option String :=
  match fn.node with
  | .conv .functionDecay f => match f.node with
      | .var (.global sym) => some sym
      | _ => none
  | _ => none

/-- A call whose result is a structure or union, as the right-hand side of
an assignment. -/
def structCall? (r : AExpr) : Option (AExpr × Array AExpr) :=
  match r.node with
  | .call fn args _ => match r.ty.ty with
      | .composite _ => some (fn, args)
      | _ => none
  | _ => none

/-- The value of a constant `size_t` expression (`C2C.constant_size_t`, for
the forms the translator produces). -/
partial def constSize : expr → Option Int
  | .Eval (.Vint n) _ => some (intOfZ (Lib.Integers.Int.unsigned n))
  | .Eval (.Vlong n) _ => some (intOfZ (Lib.Integers.Int64.unsigned n))
  | .Ecast e _ => constSize e
  | _ => none

/-- `C2C.make_builtin_va_arg`. -/
def vaArg (ty : type) (ap : expr) : M expr := do
  let byVal (helper : String) (tyRet : type) : M expr := do
    let tyFun : type := .Tfunction [.Tpointer .Tvoid noattr] tyRet Common.AST.cc_default
    return .Ecast (.Ecall (.Evalof (.Evar (← intern helper) tyFun) tyFun) (exprList [ap]) tyRet) ty
  match ty with
  | .Tint .. => byVal "__compcert_va_int32" (.Tint .I32 .Unsigned noattr)
  | .Tpointer .. | .Tlong .. => byVal "__compcert_va_int64" (.Tlong .Unsigned noattr)
  | .Tfloat .. => byVal "__compcert_va_float64" (.Tfloat .F64 noattr)
  | .Tstruct .. | .Tunion .. =>
      let tyFun : type := .Tfunction [.Tpointer .Tvoid noattr, sizeT] (.Tpointer .Tvoid noattr)
        Common.AST.cc_default
      let call : expr := .Ecall (.Evalof (.Evar (← intern "__compcert_va_composite") tyFun) tyFun)
        (exprList [ap, .Esizeof ty sizeT]) (.Tpointer .Tvoid noattr)
      return .Evalof (.Ederef (.Ecast call (.Tpointer ty noattr)) ty) ty
  | _ => unsupported "va_arg at this type"

/-! ## Initialisers (`Unblock.local_initializer`) -/

def ptrTo (t : type) : type := .Tpointer t noattr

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

/-- The declared type of a local. -/
def localType (name : String) : M QualType := do
  let some body := (← get).currentBody | fail "internal error: no function"
  match body.locals.find? (·.name == name) with
  | some v => return v.type
  | none => match body.params.find? (·.var.name == name) with
    | some p => return p.var.type
    | none => fail s!"internal error: local {name}"

/-- The expression C's AST has after conversions that the source does not
write: under the implicit conversions.
WORKAROUND for kim-em/lean-c-frontend#44 (see `Casts.lean`). -/
partial def underImplicit (casts : CastTable) (e : AExpr) : AExpr :=
  match e.node with
  | .conv k x => if isLvalueKind k || casts.contains (offsetOf e) then e else underImplicit casts x
  | _ => e

def isStructCall (e : AExpr) : Bool :=
  match e.node, e.ty.ty with
  | .call .., .composite _ => true
  | _, _ => false

/-- The operands of an expression, in source order. -/
partial def exprChildren (e : AExpr) : List AExpr :=
  match e.node with
  | .conv _ x | .unary _ _ x | .logNot x | .deref x | .addrOf x | .member x .. | .bitField x ..
  | .complexPart _ x | .incDec _ _ x _ _ | .ptrIncDec _ _ x _ | .vaArg x | .atomicLoad x _ => [x]
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ | .ptrCompoundAssign a b _ _
  | .atomicStore a b _ | .atomicExchange a b _ | .atomicRMW _ a b _ _ => [a, b]
  | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .cond a b c | .atomicCompareExchange a b c .. => [a, b, c]
  | .call f args _ => f :: args.toList
  | .builtin _ args _ => args.toList
  | .vlaSizeof _ size => [size]
  | .compoundLit _ steps => steps.toList.filterMap fun
      | .store _ v => some v
      | _ => none
  | _ => []

/-- Elab's `nullconst`, `(void *) 0`, which replaces a literal `0`
compared with a pointer or opposite one in a conditional
(`Elab.elab_comparison`, `elab_conditional`); the frontend has a
null-pointer conversion of it to the other operand's type. -/
def nullConst? (e : AExpr) : M (Option expr) := do
  if (← get).castOperands.contains (offsetOf e) then return none
  match e.node with
  | .conv .nullToPointer x =>
      if x.node matches .intConst 0 then
        if !(← get).castOperands.contains (offsetOf x) then
          return some (.Ecast (.Eval (.Vint (mkInt 0)) (.Tint .I32 .Signed noattr)) (.Tpointer .Tvoid noattr))
      return none
  | _ => return none

mutual

/-- An rvalue (`C2C.convertExpr`). -/
partial def convRV (ctx : Ctx) (e : AExpr) : M expr := do
  -- WORKAROUND for kim-em/lean-c-frontend#44 (see `Casts.lean`): the
  -- operand of explicit casts, which may have no conversion node of its
  -- own (a pointer cast to the operand's type).
  if let some shapes := (← get).castOperands.get? (offsetOf e) then
    modify fun s => { s with castOperands := s.castOperands.erase (offsetOf e) }
    return ← convCastChain e shapes
  match e.node with
  | .conv k x =>
      if isLvalueKind k then
        evalof (← convLV x)
      else
        convRV ctx x
  | .var _ | .deref _ | .member .. | .bitField .. | .stringLit _ =>
      evalof (← convLV e)
  | .intConst v => constInt v (← convType e.ty)
  | .floatConst v => constFloat v (← convType e.ty)
  | .complexConst .. => excluded "complex types"
  | .unary op _ x =>
      let r ← convRV .val x
      eunop (match op with | .neg => .Oneg | .bitNot => .Onotint) r
  | .logNot x => eunop .Onotbool (← convRV .val x)
  | .arith op _ a b =>
      let r2 ← convRV .val b
      let r1 ← convRV .val a
      ebinop (arithOp op) r1 r2
  | .cmp op _ a b =>
      let r2 ← match ← nullConst? b with | some n => pure n | none => convRV .val b
      let r1 ← match ← nullConst? a with | some n => pure n | none => convRV .val a
      ebinop (cmpOp op) r1 r2
  | .ptrAdd p i _ sub =>
      -- `i + p` and `i[p]` keep their operand order.
      let (a, b) := if !sub && offsetOf i < offsetOf p then (i, p) else (p, i)
      let r2 ← convRV .val b
      let r1 ← convRV .val a
      ebinop (if sub then .Osub else .Oadd) r1 r2
  | .ptrDiff a b _ =>
      let r2 ← convRV .val b
      let r1 ← convRV .val a
      ebinop .Osub r1 r2
  | .vmPtrAdd .. | .vmPtrDiff .. => excluded "variable length arrays"
  | .logAnd a b =>
      let r2 ← convTop .val b
      let r1 ← convRV .val a
      eseqand r1 r2
  | .logOr a b =>
      let r2 ← convTop .val b
      let r1 ← convRV .val a
      eseqor r1 r2
  | .cond c a b =>
      let r3 ← match ← nullConst? b with | some n => pure n | none => convTop ctx b
      let r2 ← match ← nullConst? a with | some n => pure n | none => convTop ctx a
      let r1 ← convRV .val c
      econdition r1 r2 r3
  | .comma a b =>
      let r2 ← convTop ctx b
      let r1 ← convRV .effects a
      ecomma r1 r2
  | .addrOf x => eaddrof (← convLV x)
  | .complexPart .. => excluded "complex types"
  | .assign l r =>
      match structCall? r with
      | some (fn, args) =>
          let l' ← convLV l
          convCall ctx (some l') fn args r
      | none =>
          let l' ← convLV l
          let r' ← convRV .val r
          eassign l' r'
  | .compoundAssign op _ l r _ _ _ =>
      let l' ← convLV l
      let r' ← convRV .val r
      eassignop (arithOp op) l' r'
  | .ptrCompoundAssign l i _ sub =>
      let l' ← convLV l
      let r' ← convRV .val i
      eassignop (if sub then .Osub else .Oadd) l' r'
  | .incDec pre inc l _ _ | .ptrIncDec pre inc l _ =>
      let l' ← convLV l
      let id : incr_or_decr := if inc then .Incr else .Decr
      if pre then epreincr id l' else epostincr id l'
  | .call fn args _ => convCall ctx none fn args e
  | .builtin b args _ => convBuiltin b args e
  | .sizeofType _ v | .alignofType _ v => constInt v (← convType e.ty)
  | .vlaSizeof .. => excluded "variable length arrays"
  | .vaArg ap => do
      let ty ← convType e.ty
      vaArg ty (← convRV .val ap)
  | .compoundLit .. => evalof (← convLV e)
  | .stmtExpr .. => excluded "statement expressions"
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW ..
  | .atomicCompareExchange .. | .atomicFence _ | .atomicSignalFence _ =>
      excluded "atomic operations"

/-- A chain of conversions at the offset of a cast's operand: the casts
become `Ecast`s, the other conversions disappear.
WORKAROUND for kim-em/lean-c-frontend#44 (see `Casts.lean`). -/
partial def convCastChain (top : AExpr) (shapes : Array CastShape) : M expr := do
  let o := offsetOf top
  -- The conversions at `o`, top down, and the expression under them.
  let mut chain : Array (ConvKind × QualType) := #[]
  let mut cur := top
  repeat
    match cur.node with
    | .conv k x =>
        if offsetOf cur == o then
          chain := chain.push (k, cur.ty)
          cur := x
        else break
    | _ => break
  let base := cur
  let bottomUp := chain.reverse
  -- Lvalue conversion and decay belong to the operand.
  let nLv := (bottomUp.toList.takeWhile fun (k, _) => isLvalueKind k).length
  let mut r ← if nLv > 0 then evalof (← convLV base) else convRV .val base
  let mut rest := (bottomUp.toList.drop nLv)
  for sh in shapes do
    match rest with
    | (k, t) :: more =>
        if isCastKind k && (k == .cast || k == .toVoid || (← shapeMatches sh.depth sh.base t)) then
          r ← ecast (← convType t) r
          rest := more
        else
          r ← ecast (stripAttrs (typeof r)) r
    | [] => r ← ecast (stripAttrs (typeof r)) r
  return r

/-- An lvalue (`C2C.convertLvalue`). -/
partial def convLV (e : AExpr) : M expr := do
  match e.node with
  | .var (.local n) =>
      let some info := (← get).locals.get? n | fail s!"internal error: local {n}"
      return .Evar (← intern info.name) (← convType e.ty)
  | .var (.global sym) =>
      -- After an unprototyped definition (`int f() {...}`, or K&R), Elab
      -- gives the function the prototype of its parameters
      -- (`Elab.elab_fundef`).
      let ty ← match e.ty.ty, (← get).definedTypes.get? sym with
        | .function (.mk _ _ _ false), some (ofs, t) =>
            if ofs < offsetOf e then convType t else convType e.ty
        | _, _ => convType e.ty
      return .Evar (← intern (← globalName sym)) ty
  | .deref x =>
      -- `*f` for a function designator `f` is `f` (`Elab`, unary `*` on a
      -- function).
      match e.ty.ty, x.node with
      | .function _, .conv .functionDecay z =>
          if (← get).castOperands.contains (offsetOf x) then ederef (← convRV .val x) else convLV z
      | _, _ => ederef (← convRV .val x)
  | .member x comp idx | .bitField x comp idx =>
      let r ← if x.cat == .lvalue then evalof (← convLV x) else convRV .val x
      efield r (← memberName comp idx)
  | .stringLit sym =>
      if (← get).funcUses.contains (offsetOf e) then
        let some (n, t) := (← get).funcGlobal | fail "internal error: __func__"
        return .Evar (← intern n) t
      stringLiteral sym
  | .compoundLit name steps =>
      let some info := (← get).locals.get? name | fail s!"internal error: compound literal {name}"
      -- Its initialisation is done at the enclosing `expandExpr` boundary.
      modify fun s => { s with compoundPending := s.compoundPending.push (offsetOf e, name, steps) }
      return .Evar (← intern info.name) info.type
  | .conv k x =>
      -- An lvalue under a conversion node: only through stacked lvalues.
      if isLvalueKind k then convLV x else fail "illegal lvalue"
  | _ => fail "illegal lvalue"

/-- The lvalue an initialisation assigns. -/
partial def initLvalue (var : String) (path : Array SubobjectStep) : M expr := do
  let some info := (← get).locals.get? var | fail s!"internal error: local {var}"
  let mut cur : expr := .Evar (← intern info.name) info.type
  for st in path do
    match st with
    | .element i =>
        let p ← ebinop .Oadd (← evalof cur) (econstInt i .Signed)
        cur ← ederef p
    | .member c i => cur ← efield (← evalof cur) (← memberName c i)
  return cur

partial def convInit (var : String) (path : Array SubobjectStep) (v : InitVal) : M expr := do
  let lhs ← initLvalue var path
  match v with
  | .expr e =>
      let casts := (← get).castOperands
      let e' := underImplicit casts e
      match e'.node with
      | .call fn args _ =>
          if isStructCall e' then return ← convCall .effects (some lhs) fn args e'
          eassign lhs (← convTop .val e)
      | _ => eassign lhs (← convTop .val e)
  | .intZero => eassign lhs (econstInt 0 .Signed)
  | .char c => eassign lhs (econstInt c .Signed)
  | .floatZero => eassign lhs (.Eval (.Vfloat Lib.Floats.Float.zero) (.Tfloat .F64 noattr))
  | .nullPtr => eassign lhs (← ecast (ptrTo .Tvoid) (econstInt 0 .Signed))

/-- `Unblock.expand_expr`: the compound literals of the expression `k`
converts are initialised before it, `(assignments, e)`. Unblock puts the
assignments of later literals first; C2C converts `ecomma a e` as `e` then
`a`, so they are converted last first. -/
partial def expandExpr (k : M expr) : M expr := do
  let saved := (← get).compoundPending
  modify fun s => { s with compoundPending := #[] }
  let r ← k
  let lits := (← get).compoundPending
  modify fun s => { s with compoundPending := saved }
  if lits.isEmpty then return r
  let ordered := lits.qsort (fun a b => a.1 > b.1)
  let mut assigns : Array IExpr := #[]
  for (_, name, steps) in ordered do
    assigns := assigns ++ (← initAssigns name (← localType name) steps).toArray
  let mut conv : List expr := []
  for a in assigns.toList.reverse do
    conv := (← convIExpr .effects a) :: conv
  match conv with
  | [] => return r
  | c :: cs => ecomma (← cs.foldlM ecomma c) r

/-- An expression at an `expand_expr` boundary. -/
partial def convTop (ctx : Ctx) (e : AExpr) : M expr := expandExpr (convRV ctx e)

partial def convIExpr (ctx : Ctx) : IExpr → M expr
  | .src e => convTop ctx e
  | .init var path v => convInit var path v

/-- A call. Calls of a function returning a structure or union get a
temporary for the result (`StructPassing.transf_call`). -/
partial def convCall (ctx : Ctx) (lhs : Option expr) (fn : AExpr) (args : Array AExpr)
    (call : AExpr) : M expr := do
  match calleeName? fn with
  | some name =>
      if let some r ← convSpecialCall name args call then
        return r
  | none => pure ()
  let flags := (← get).flags
  let fnTy := match fn.ty.ty with
    | .pointer p => p.ty
    | t => t
  if let .function ft := fnTy then
    if !ft.prototyped && !flags.unprototyped then
      unsupported "call to unprototyped function (consider adding option [-funprototyped])"
    if ft.variadic && !flags.varargCalls then
      unsupported "call to variable-argument function (consider adding option [-fvararg-calls])"
  let fn' ← convRV .val fn
  let args' ← convArgs args
  let resTy ← convType call.ty
  if isCompositeType resTy then
    let tmp ← newTemp (offsetOf call) resTy
    let addr ← eaddrof tmp
    let c ← ecall fn' (addr :: args')
    match ctx, lhs with
    | .effects, none => return c
    | .val, none => ecomma c (← evalof tmp)
    | _, some l => ecomma c (← eassign l (← evalof tmp))
  else
    let c ← ecall fn' args'
    match lhs with
    | some l => eassign l c
    | none => return c

/-- Arguments, translated right to left as C2C does. -/
partial def convArgs (args : Array AExpr) : M (List expr) := do
  let mut out : List expr := []
  for a in args.toList.reverse do
    out := (← convRV .val a) :: out
  return out

/-- Calls that C2C translates specially, by the callee's name. -/
partial def convSpecialCall (name : String) (args : Array AExpr) (call : AExpr) :
    M (Option expr) := do
  match name with
  | "__builtin_annot" =>
      let some first := args[0]? | fail "argument 1 of '__builtin_annot' must be a string literal"
      let text ← literalText first
      let rest := args.toList.drop 1
      let tys ← rest.mapM annotArgType
      let rs ← convArgs rest.toArray
      return some (.Ebuiltin (.EF_annot (PArith.BinPos.Pos.of_nat 1) (rocqString text)
        (tys.map typ_of_type)) tys (exprList rs) (← convType call.ty))
  | "__builtin_annot_intval" =>
      let some first := args[0]? | fail "argument 1 of '__builtin_annot_intval' must be a string literal"
      let text ← literalText first
      let some arg := args[1]? | fail "internal error: __builtin_annot_intval"
      let ty := default_argument_conversion (← convType (stripImplicit arg).ty)
      let rs ← convArgs #[arg]
      return some (.Ebuiltin (.EF_annot_val (PArith.BinPos.Pos.of_nat 1) (rocqString text)
        (typ_of_type ty)) [ty] (exprList rs) (← convType call.ty))
  | "__builtin_memcpy_aligned" =>
      let rs ← convArgs args
      match rs with
      | [dst, src, sz, al] =>
          let some n := constSize sz | fail "size argument of '__builtin_memcpy_aligned' must be a constant"
          let some a := constSize al | fail "alignment argument of '__builtin_memcpy_aligned' must be a constant"
          return some (.Ebuiltin (.EF_memcpy (zInt n) (zInt a)) [typeconv (typeof dst), typeconv (typeof src)]
            (exprList [dst, src]) .Tvoid)
      | _ => fail "internal error: __builtin_memcpy_aligned"
  | "__builtin_ais_annot" | "__builtin_sel" | "__builtin_debug" =>
      unsupported s!"'{name}' with the Lean C frontend"
  | _ => return none

/-- The CompCert type of an annotation argument (`convertTypAnnotArgs`):
its type after the usual unary conversions, not the default argument
promotions. -/
partial def annotArgType (a : AExpr) : M type := do
  let t ← convType (stripImplicit a).ty
  return match t with
    | .Tint .I8 _ _ | .Tint .I16 _ _ | .Tint .IBool _ _ => .Tint .I32 .Signed noattr
    | .Tint sz sg _ => .Tint sz sg noattr
    | .Tlong sg _ => .Tlong sg noattr
    | .Tfloat sz _ => .Tfloat sz noattr
    | .Tarray e _ _ => .Tpointer e noattr
    | .Tfunction .. => .Tpointer t noattr
    | t => stripAttrs t

/-- The text of a string literal argument. -/
partial def literalText (a : AExpr) : M String := do
  match a.node with
  | .conv _ x => literalText x
  | .stringLit sym =>
      let some sd := (← get).program.strings.find? (·.symbol == sym) | fail "internal error: string"
      let bytes := (sd.units.toList.dropLast).map fun u => UInt8.ofNat u
      return String.fromUTF8! (ByteArray.mk bytes.toArray)
  | _ => fail "the first argument of an annotation must be a string literal"

/-- The frontend's builtins. -/
partial def convBuiltin (b : Builtin) (args : Array AExpr) (call : AExpr) : M expr := do
  match b with
  | .vaStart =>
      let some ap := args[0]? | fail "internal error: va_start"
      let some b := findBuiltin "__builtin_va_start" | fail "internal error: va_start"
      let fnTy := builtinType b
      let r ← convRV .val ap
      return .Ecall (.Evalof (.Evar (← intern "__builtin_va_start") fnTy) fnTy) (exprList [r]) .Tvoid
  | .vaEnd =>
      let some ap := args[0]? | fail "internal error: va_end"
      return .Ecast (← convRV .val ap) .Tvoid
  | .vaCopy =>
      let rs ← convArgs args
      return .Ebuiltin (.EF_memcpy (zOfNat 24) (zOfNat 4)) [.Tpointer .Tvoid noattr, .Tpointer .Tvoid noattr]
        (exprList rs) .Tvoid
  | .fabs =>
      let some x := args[0]? | fail "internal error: fabs"
      eunop .Oabsfloat (← convRV .val x)
  | .bswap w => builtinCall (match w with | 16 => "__builtin_bswap16" | 32 => "__builtin_bswap32" | _ => "__builtin_bswap64") args call
  | .clz w =>
      let n ← if w == 32 then pure "__builtin_clz" else suffixed "__builtin_clzl" "__builtin_clzll" call
      builtinCall n args call
  | .ctz w =>
      let n ← if w == 32 then pure "__builtin_ctz" else suffixed "__builtin_ctzl" "__builtin_ctzll" call
      builtinCall n args call
  | .sqrt => builtinCall "__builtin_sqrt" args call
  | .unreachable => builtinCall "__builtin_unreachable" args call
  | .trap => unsupported "'__builtin_trap' (not a CompCert builtin)"
  | .popcount _ => unsupported "'__builtin_popcount' (not a CompCert builtin)"
  | .memcpy => unsupported "'__builtin_memcpy' (not a CompCert builtin)"
  | .overflow _ => unsupported "overflow-checking builtins (not CompCert builtins)"
  | .complex => excluded "complex types"
  | .embedder => fail "internal error: an embedder builtin, none of which is declared"

/-- `clzl` or `clzll`, by the name the source wrote.
WORKAROUND for kim-em/lean-c-frontend#46 (keep the builtin's callee
name): `calleeNames` comes from the parse tree (`Facts.callees`). -/
partial def suffixed (l ll : String) (call : AExpr) : M String := do
  match (← get).calleeNames.get? (offsetOf call) with
  | some n => return if n == ll then ll else l
  | none => return l

/-- A call of one of CompCert's builtin functions, as an ordinary call. -/
partial def builtinCall (name : String) (args : Array AExpr) (call : AExpr) : M expr := do
  let some b := findBuiltin name | fail s!"internal error: builtin {name}"
  let fnTy := builtinType b
  let rs ← convArgs args
  let _ := call
  ecall (.Evalof (.Evar (← intern name) fnTy) fnTy) rs

end

end CompCert4Lean.Import
