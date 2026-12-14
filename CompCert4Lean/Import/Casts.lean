import CFrontend

/-!
# The casts the source writes

The elaborated AST makes every conversion explicit, but does not say which
conversions come from a cast operator (C11 6.5.4): `(char *)p` and the
implicit conversion in `char *q = p` (with `void *p`) are the same
`pointerToPointer` node, and a cast to the operand's own pointer type leaves
no node at all. CompCert C keeps exactly the casts of the source, so the
translator needs them.

This module reads them from the parse tree: for every cast in a function
body, the byte offset of the token its innermost operand starts at (the
elaborated operand has the same `loc`), and how many casts are stacked on
it. `Expr.lean` matches the conversion nodes at that offset against the
count.

WORKAROUND for kim-em/lean-c-frontend#44 (keep identity explicit casts).
The cast table (`castsExpr`, `castBase`, `operandOffsets`, the `casts` field
of `Facts`) and its consumers in `Expr.lean` (`castOperands`,
`convCastChain`, `underImplicit`; search for `#44`) recover the casts of the
source. Once the AST marks cast conversions, delete them and read the casts
from the AST.
-/

namespace CompCert4Lean.Import

open CFrontend.Syntax

/-- What a cast's type name says about the type, enough to tell a pointer
cast from an implicit pointer conversion next to it: the number of pointer
declarators and the base type. -/
inductive ShapeBase where
  | void
  | tag (isUnion : Bool) (name : String)
  | typedefName (name : String)
  | other
  /-- A declarator with arrays or functions: no shape is recorded. -/
  | unknown
  deriving Inhabited, BEq

structure CastShape where
  depth : Nat
  base : ShapeBase
  deriving Inhabited, BEq

/-- Operand offset ↦ the casts applied to it, innermost first. -/
abbrev CastTable := Std.HashMap Nat (Array CastShape)

/-- How a file-scope declarator declares its identifier. -/
inductive TopKind where
  /-- A function definition, or an object definition with an initialiser. -/
  | definition
  /-- A declaration without initialiser and without `extern`. -/
  | tentative
  | extern
  deriving Inhabited, BEq

/-- A file-scope declaration of an identifier, at the offset of its name.
WORKAROUND for kim-em/lean-c-frontend#47 (positions of all declarations
of an entity): `topDecls` and its users in `Program.lean` (`topPosition`,
`topStorage`) read them from the parse tree. -/
structure TopDecl where
  name : String
  offset : Nat
  kind : TopKind
  /-- The storage class written: `static`, `extern` or `default`. -/
  sclass : String := "default"
  deriving Inhabited

def storageOf (specs : Array DeclSpec) : String :=
  if specs.any (fun s => match s with | .storage _ .static => true | _ => false) then "static"
  else if specs.any (fun s => match s with | .storage _ .extern => true | _ => false) then "extern"
  else "default"

/-- What the translator reads from the parse tree. -/
structure Facts where
  casts : CastTable := {}
  /-- The callee identifier of each call, by the call's offset. -/
  callees : Std.HashMap Nat String := {}
  /-- The offsets of the expressions that initialise a `for` loop (C2C keeps
  them in the loop, where the frontend puts them before it). -/
  forInits : Std.HashSet Nat := {}
  /-- The offsets of the uses of `__func__`. -/
  funcUses : Std.HashSet Nat := {}
  /-- The offsets of the unary `*` operators the source writes. `ExtendedAsm` takes the address
  of a memory operand with `Cutil.eaddrof`, which makes `&*p` `p` but keeps `&p[i]`; the
  elaborated AST has a `deref` node for both. WORKAROUND, like the cast table (#44). -/
  derefs : Std.HashSet Nat := {}
  /-- The file-scope declarations, in order. -/
  topDecls : Array TopDecl := #[]
  /-- The functions whose body uses `__func__`. -/
  funcUsers : Std.HashSet String := {}
  /-- The `#pragma` lines, with their offsets. -/
  pragmas : Array (Nat × String) := #[]
  /-- The struct and union definitions (`compositeDefinitions`). -/
  compositeDefs : Array (Option String × Nat) := #[]
  deriving Inhabited

def shapeOf : TypeName → CastShape
  | .mk _ specs (.mk ptrs direct) =>
      let base := specs.foldl (fun acc s => match s with
        | .type (.base _ .void) => .void
        | .type (.struct _ (.mk isUnion _ (some tag) _ _ _)) => .tag isUnion tag
        | .type (.struct ..) => .unknown
        | .type (.typedefName _ n) => .typedefName n
        | .type (.base ..) | .type (.enum ..) => match acc with
            | .unknown => .other
            | b => b
        | .type _ => .unknown
        | _ => acc) ShapeBase.unknown
      match direct with
      | .abstract => { depth := ptrs.size, base }
      | _ => { depth := ptrs.size, base := .unknown }

mutual
partial def castsExpr (t : Facts) : Expr → Facts
  | .cast _ tn x =>
      let (inner, shapes) := castBase x #[shapeOf tn]
      let t := castsExpr t inner
      (operandOffsets inner).foldl (fun t ofs =>
        { t with casts := t.casts.insert ofs (shapes.reverse ++ t.casts.getD ofs #[]) }) t
  | .ident l "__func__" => { t with funcUses := t.funcUses.insert l.pos.offset }
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr .. => t
  | .generic _ c as => as.foldl (fun t (.mk _ _ e) => castsExpr t e) (castsExpr t c)
  | .stmtExpr _ s => castsStmt t s
  | .index _ a b => castsExpr (castsExpr t a) b
  | .call l f args =>
      let t := match f with
        | .ident _ name => { t with callees := t.callees.insert l.pos.offset name }
        | _ => t
      args.foldl castsExpr (castsExpr t f)
  | .unary l .deref e => castsExpr { t with derefs := t.derefs.insert l.pos.offset } e
  | .member _ e _ | .arrow _ e _ | .postInc _ e | .postDec _ e | .unary _ _ e
  | .extension _ e | .realImag _ _ e => castsExpr t e
  | .compoundLit _ _ items => items.foldl castsItem t
  | .sizeofExpr .. | .sizeofType .. | .alignofType .. | .alignofExpr .. | .offsetof ..
  | .typesCompatible .. => t
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => castsExpr (castsExpr t a) b
  | .cond _ c a b => castsExpr (castsExpr (castsExpr t c) a) b
  | .vaArg _ ap _ => castsExpr t ap

/-- The operand under a stack of casts, and the casts, outermost first. -/
partial def castBase (x : Expr) (shapes : Array CastShape) : Expr × Array CastShape :=
  match x with
  | .cast _ tn y => castBase y (shapes.push (shapeOf tn))
  | .extension _ y => castBase y shapes
  | _ => (x, shapes)

partial def castsItem (t : Facts) : InitItem → Facts
  | .mk ds i =>
      let t := ds.foldl (fun t d => match d with
        | .index _ e => castsExpr t e
        | .range _ a b => castsExpr (castsExpr t a) b
        | .field .. => t) t
      castsInit t i

partial def castsInit (t : Facts) : Initializer → Facts
  | .expr e => castsExpr t e
  | .list _ items => items.foldl castsItem t

partial def castsDecl (t : Facts) : Declaration → Facts
  | .mk _ _ inits => inits.foldl (fun t (.mk _ _ _ _ _ i) => match i with
      | some i => castsInit t i
      | none => t) t
  | .staticAssert .. => t

partial def castsStmt (t : Facts) : Stmt → Facts
  | .labeled _ _ _ s | .default _ s | .withPragma _ _ s => castsStmt t s
  | .case _ e s => castsStmt (castsExpr t e) s
  | .caseRange _ a b s => castsStmt (castsExpr (castsExpr t a) b) s
  | .compound _ items => items.foldl (fun t i => match i with
      | .decl d => castsDecl t d
      | .stmt s => castsStmt t s) t
  | .expr _ _ e => match e with | some e => castsExpr t e | none => t
  | .if _ c a b => let t := castsStmt (castsExpr t c) a; match b with
      | some b => castsStmt t b
      | none => t
  | .switch _ e s | .while _ e s => castsStmt (castsExpr t e) s
  | .doWhile _ s e => castsExpr (castsStmt t s) e
  | .for _ i c st b =>
      let t := match i with
        | .none => t
        | .expr e => castsExpr { t with forInits := t.forInits.insert (exprOffset e) } e
        | .decl d => castsDecl t d
      let t := match c with | some e => castsExpr t e | none => t
      let t := match st with | some e => castsExpr t e | none => t
      castsStmt t b
  | .return _ e => match e with | some e => castsExpr t e | none => t
  | .asm (.mk _ _ _ _ outs ins _ _) =>
      ins.foldl (fun t (.mk _ _ _ e) => castsExpr t e) (outs.foldl (fun t (.mk _ _ _ e) => castsExpr t e) t)
  | .goto .. | .continue .. | .break .. | .pragma .. => t

/-- The offset of the token an expression's elaborated node is located at:
its own `loc`, the location of its first token for most forms and of the
operator for binary ones. -/
partial def exprOffset : Expr → Nat
  | .ident l _ | .int l _ | .float l _ | .char l _ | .string l _ | .bool l _ | .nullptr l
  | .generic l .. | .stmtExpr l _ | .index l .. | .call l .. | .member l .. | .arrow l ..
  | .postInc l _ | .postDec l _ | .compoundLit l .. | .unary l .. | .sizeofExpr l _
  | .sizeofType l _ | .alignofType l .. | .alignofExpr l _ | .cast l .. | .binary l ..
  | .cond l .. | .assign l .. | .comma l .. | .vaArg l .. | .offsetof l .. | .typesCompatible l ..
  | .realImag l .. => l.pos.offset
  | .extension _ e => exprOffset e

/-- The offsets at which the elaborated node of a cast's operand may be:
unary plus is only a promotion, at its operand's position (as C2C drops
`Oplus`), and a generic selection is its selected association. -/
partial def operandOffsets : Expr → List Nat
  | .unary _ .plus y | .extension _ y => operandOffsets y
  | .generic _ _ as => as.toList.flatMap fun (.mk _ _ e) => operandOffsets e
  | y => [exprOffset y]
end

mutual
partial def declaratorName : Declarator → Option (String × Nat)
  | .mk _ d => directName d

partial def directName : DirectDecl → Option (String × Nat)
  | .name l n _ => some (n, l.pos.offset)
  | .abstract => none
  | .paren _ d => declaratorName d
  | .array _ d .. | .func _ d .. => directName d
end

/-- What the translator reads from the parse tree of a translation unit. -/
def castTable (tu : TranslationUnit) : Facts :=
  tu.decls.foldl (fun t d => match d with
    | .func f =>
        let before := t.funcUses.size
        let t := castsStmt t f.body
        match declaratorName f.decl with
        | some (n, ofs) =>
            let td : TopDecl := ⟨n, ofs, .definition, storageOf f.specs⟩
            let t := { t with topDecls := t.topDecls.push td }
            if t.funcUses.size != before then { t with funcUsers := t.funcUsers.insert n } else t
        | none => t
    | .decl d =>
        let t := castsDecl t d
        match d with
        | .mk _ specs inits =>
            let isTypedef := specs.any fun s => match s with | .storage _ .typedef => true | _ => false
            let isExtern := specs.any fun s => match s with | .storage _ .extern => true | _ => false
            if isTypedef then t else
            inits.foldl (fun t (.mk _ _ decl _ _ init) => match declaratorName decl with
              | some (n, ofs) =>
                  let kind : TopKind := if init.isSome then .definition else if isExtern then .extern else .tentative
                  { t with topDecls := t.topDecls.push { name := n, offset := ofs, kind, sclass := storageOf specs } }
              | none => t) t
        | _ => t
    | _ => t) {}

/-- The struct and union definitions of a token sequence, in the order of
their opening braces: each tag (`none` if anonymous) with the rank of its
closing brace among the definitions. CompCert's Elab emits a definition
when it completes, so nested definitions come before the enclosing one.
WORKAROUND for kim-em/lean-c-frontend#47 (positions of composite
definitions): delete this token scan once the AST locates them. -/
def compositeDefinitions (toks : Array Token) : Array (Option String × Nat) := Id.run do
  let mut defs : Array (Option String × Nat) := #[]
  -- Open braces: the index in `defs` of a definition's brace, or none.
  let mut braces : Array (Option Nat) := #[]
  let mut closed := 0
  let mut i := 0
  while i < toks.size do
    match toks[i]!.kind with
    | .kw .struct | .kw .union =>
        -- Skip the attributes after the keyword.
        let mut j := i + 1
        let mut more := true
        while more && j < toks.size do
          match toks[j]!.kind with
          | .kw .attribute | .punct .lbracket =>
              let opening := toks[j]!.kind
              let (o, c) : Punct × Punct := if opening == .kw .attribute then (.lparen, .rparen)
                else (.lbracket, .rbracket)
              if opening == .kw .attribute then j := j + 1
              let mut depth := 0
              let mut first := true
              while j < toks.size && (first || depth > 0) do
                if toks[j]!.kind == .punct o then depth := depth + 1
                else if toks[j]!.kind == .punct c then depth := depth - 1
                first := false
                j := j + 1
          | _ => more := false
        let tag := match toks[j]? with
          | some { kind := .ident n, .. } => some n
          | _ => none
        let k := if tag.isSome then j + 1 else j
        if (toks[k]?.map (·.kind)) == some (.punct .lbrace) then
          braces := braces.push (some defs.size)
          defs := defs.push (tag, 0)
          i := k + 1
        else i := k
    | .punct .lbrace => braces := braces.push none; i := i + 1
    | .punct .rbrace =>
        if let some (some d) := braces.back? then
          defs := defs.set! d (defs[d]!.1, closed)
          closed := closed + 1
        braces := braces.pop
        i := i + 1
    | _ => i := i + 1
  return defs

end CompCert4Lean.Import
