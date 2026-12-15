import CFrontend

/-!
# What the translator reads from the parse tree

The elaborated AST has almost everything C2C needs. What it does not say,
the translator reads from the parse tree:

* which expressions initialise a `for` loop (C2C keeps them in the loop,
  where the frontend puts them before it);
* the uses of `__func__`, and the functions that have them;
* the unary `*` operators the source writes, against those of `E1[E2]`
  (WORKAROUND for kim-em/lean-c-frontend#70);
* the `#pragma` lines (added by `Main.lean`);
* the `asm` labels on declarations (`int x __asm__("y")`), which CompCert's
  parser rejects: the AST has the symbol an entity ends up with
  (`GlobalVar.symbol`), not whether a declaration wrote a label, which may
  be the C name itself or name another entity's symbol.

The casts the source writes (`ExprNode.conv` with `fromCast`) and the
linkage facts of each declaration (`DeclLoc`) are in the AST
(lean-c-frontend #77).
-/

namespace CompCert4Lean.Import

open CFrontend.Syntax

/-- What the translator reads from the parse tree. -/
structure Facts where
  /-- The offsets of the expressions that initialise a `for` loop (C2C keeps
  them in the loop, where the frontend puts them before it). -/
  forInits : Std.HashSet Nat := {}
  /-- The offsets of the uses of `__func__`. -/
  funcUses : Std.HashSet Nat := {}
  /-- The offsets of the unary `*` operators the source writes. `ExtendedAsm` takes the address
  of a memory operand with `Cutil.eaddrof`, which makes `&*p` `p` but keeps `&p[i]`; the
  elaborated AST has a `deref` node for both. WORKAROUND for kim-em/lean-c-frontend#70. -/
  derefs : Std.HashSet Nat := {}
  /-- The functions whose body uses `__func__`. -/
  funcUsers : Std.HashSet String := {}
  /-- The `#pragma` lines, with their offsets. -/
  pragmas : Array (Nat × String) := #[]
  /-- The declarators with an `asm` label, in source order: the offset of
  the declared identifier, the identifier and the label. -/
  asmLabels : Array (Nat × String × String) := #[]
  deriving Inhabited

/-- The text of a string literal, for a diagnostic. -/
def strLitText (s : StrLit) : String :=
  String.mk (s.elems.toList.map fun
    | .unit v | .codePoint v => Char.ofNat v)

mutual
partial def declaratorName : Declarator → Option (String × Nat)
  | .mk _ d => directName d

partial def directName : DirectDecl → Option (String × Nat)
  | .name l n _ => some (n, l.pos.offset)
  | .abstract => none
  | .paren _ d => declaratorName d
  | .array _ d .. | .func _ d .. => directName d
end

mutual
partial def factsExpr (t : Facts) : Expr → Facts
  | .cast _ _ x => factsExpr t x
  | .ident l "__func__" => { t with funcUses := t.funcUses.insert l.pos.offset }
  | .ident .. | .int .. | .float .. | .char .. | .string .. | .bool .. | .nullptr .. => t
  | .generic _ c as => as.foldl (fun t (.mk _ _ e) => factsExpr t e) (factsExpr t c)
  | .stmtExpr _ s => factsStmt t s
  | .index _ a b => factsExpr (factsExpr t a) b
  | .call _ f args => args.foldl factsExpr (factsExpr t f)
  | .unary l .deref e => factsExpr { t with derefs := t.derefs.insert l.pos.offset } e
  | .member _ e _ | .arrow _ e _ | .postInc _ e | .postDec _ e | .unary _ _ e
  | .extension _ e | .realImag _ _ e => factsExpr t e
  | .compoundLit _ _ items => items.foldl factsItem t
  | .sizeofExpr .. | .sizeofType .. | .alignofType .. | .alignofExpr .. | .offsetof ..
  | .typesCompatible .. => t
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => factsExpr (factsExpr t a) b
  | .cond _ c a b => factsExpr (factsExpr (factsExpr t c) a) b
  | .vaArg _ ap _ => factsExpr t ap

partial def factsItem (t : Facts) : InitItem → Facts
  | .mk ds i =>
      let t := ds.foldl (fun t d => match d with
        | .index _ e => factsExpr t e
        | .range _ a b => factsExpr (factsExpr t a) b
        | .field .. => t) t
      factsInit t i

partial def factsInit (t : Facts) : Initializer → Facts
  | .expr e => factsExpr t e
  | .list _ items => items.foldl factsItem t

partial def factsDecl (t : Facts) : Declaration → Facts
  | .mk _ _ inits => inits.foldl (fun t (.mk l _ d lbl _ i) =>
      let t := match lbl with
        | some s =>
            let (n, ofs) := (declaratorName d).getD ("", l.pos.offset)
            { t with asmLabels := t.asmLabels.push (ofs, n, strLitText s) }
        | none => t
      match i with
      | some i => factsInit t i
      | none => t) t
  | .staticAssert .. => t

partial def factsStmt (t : Facts) : Stmt → Facts
  | .labeled _ _ _ s | .default _ s | .withPragma _ _ s => factsStmt t s
  | .case _ e s => factsStmt (factsExpr t e) s
  | .caseRange _ a b s => factsStmt (factsExpr (factsExpr t a) b) s
  | .compound _ items => items.foldl (fun t i => match i with
      | .decl d => factsDecl t d
      | .stmt s => factsStmt t s) t
  | .expr _ _ e => match e with | some e => factsExpr t e | none => t
  | .if _ c a b => let t := factsStmt (factsExpr t c) a; match b with
      | some b => factsStmt t b
      | none => t
  | .switch _ e s | .while _ e s => factsStmt (factsExpr t e) s
  | .doWhile _ s e => factsExpr (factsStmt t s) e
  | .for _ i c st b =>
      let t := match i with
        | .none => t
        | .expr e => factsExpr { t with forInits := t.forInits.insert (exprOffset e) } e
        | .decl d => factsDecl t d
      let t := match c with | some e => factsExpr t e | none => t
      let t := match st with | some e => factsExpr t e | none => t
      factsStmt t b
  | .return _ e => match e with | some e => factsExpr t e | none => t
  | .asm (.mk _ _ _ _ outs ins _ _) =>
      ins.foldl (fun t (.mk _ _ _ e) => factsExpr t e) (outs.foldl (fun t (.mk _ _ _ e) => factsExpr t e) t)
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

end


/-- What the translator reads from the parse tree of a translation unit. -/
def parseFacts (tu : TranslationUnit) : Facts :=
  tu.decls.foldl (fun t d => match d with
    | .func f =>
        let before := t.funcUses.size
        let t := factsStmt t f.body
        match declaratorName f.decl with
        | some (n, _) => if t.funcUses.size != before then { t with funcUsers := t.funcUsers.insert n } else t
        | none => t
    | .decl d => factsDecl t d
    | _ => t) {}

end CompCert4Lean.Import
