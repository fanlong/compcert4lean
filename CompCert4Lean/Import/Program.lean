import CompCert4Lean.Import.Stmt
import CompCert4Lean.Import.Data
import CompCert4Lean.Import.Pragmas

/-!
# Programs

The frontend's translation unit becomes a CompCert C program as the OCaml
frontend makes it:

* only what `Cleanup` keeps is translated: objects with external linkage
  that are defined, external function definitions, and what they refer to;
* identifiers get `Rename`'s names: public ones keep theirs, others get
  `x__N` when `x` is taken;
* the definitions are in C2C's order: the runtime helpers, the string
  literals, CompCert's builtins and `__builtin_debug`, then the program's
  globals at the position of their definition (or of their last
  declaration, `C2C.cleanupGlobals`);
* the facts the assembly printer needs about each symbol (storage,
  section, alignment, size, inline status) are C2C's `decl_atom`.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes Cfrontend.Csyntax
open LeanCFrontend.Ast (QualType CType StaticInit GlobalVar FunctionDecl Linkage DefStatus FunctionDef DeclLoc
  DeclStorage)

/-- `C2C.atom_info`. -/
structure DeclInfo where
  storage : String
  defined : Bool
  size : Option Int
  alignment : Option Nat
  sections : List Section
  access : String := "default"
  inline : String := "none"
  deriving Inhabited

structure Output where
  defs : List (Ident × Common.AST.globdef (fundef function) type)
  publics : List Ident
  main : Ident
  composites : List composite_definition
  decls : Array (Ident × DeclInfo)
  names : Array (Nat × String)
  fresh : Nat
  /-- The registers `#pragma reserve_register` reserves. -/
  reserved : Array String := #[]

/-! ## References (`Cleanup`) -/

/-- The global symbols and types an expression refers to. -/
partial def exprRefs (acc : Array String × Array QualType) (e : AExpr) : Array String × Array QualType :=
  let acc := (acc.1, acc.2.push e.ty)
  let acc := match e.node with
    | .var (.global s _) => (acc.1.push s, acc.2)
    | .stringLit s => (acc.1.push s, acc.2)
    | .sizeofType t _ _ | .alignofType t _ _ => (acc.1, acc.2.push t)
    -- A call of `alloca` that the frontend reads as `__builtin_alloca`, which
    -- the translator makes an ordinary call (`Expr.convBuiltin`).
    | .builtin (.alloca none none) _ "alloca" _ => (acc.1.push "alloca", acc.2)
    | _ => acc
  (exprChildren e).foldl exprRefs acc

partial def stmtExprs : LeanCFrontend.Ast.Stmt → List AExpr
  | .expr e | .vlaBound _ e | .vlaAlloc _ e _ => [e]
  | .init _ steps => steps.toList.filterMap fun
      | .store _ v => some v
      | _ => none
  | .block _ b => b.toList.flatMap stmtExprs
  | .ite c t e => c :: stmtExprs t ++ stmtExprs e
  | .while c b | .doWhile b c => c :: stmtExprs b
  | .for c st b _ => c.toList ++ st.toList ++ stmtExprs b
  | .switch e b => e :: stmtExprs b
  | .case _ _ s | .default s | .label _ s => stmtExprs s
  | .ret e => e.toList
  | .vlaExit _ s => stmtExprs s
  | .asm _ outs ins => outs.toList ++ ins.toList
  | .computedGoto e => [e]
  | _ => []

partial def staticInitExprs : StaticInit → List AExpr
  | .scalar e => [e]
  | .array es | .struct es => es.toList.flatMap staticInitExprs
  | .union _ i => staticInitExprs i
  | _ => []

/-- The first call, in a walk of `e`, of a GCC builtin that CompCert does
not have (`unknownBuiltin`), by the name written. -/
partial def unknownBuiltinIn (e : AExpr) : Option String :=
  match e.node with
  | .builtin b _ name _ => if unknownBuiltin b then some name else (exprChildren e).findSome? unknownBuiltinIn
  | _ => (exprChildren e).findSome? unknownBuiltinIn

/-- Elab's `use of unknown builtin`, for every call of a builtin that is
neither in C2C's `builtins_generic` nor in x86's `CBuiltins`. Elab reports
it while elaborating, before Cleanup removes what is not used, so every
function body and every static initialiser is checked, not only what the
translator keeps. -/
def checkUnknownBuiltins (p : LeanCFrontend.Ast.Program) : M Unit := do
  let bodies := p.functions.toList.filterMap (·.body) |>.flatMap (stmtExprs ·.body)
  let inits := p.globals.toList.filterMap (·.init) |>.flatMap (staticInitExprs ·.typed)
  if let some name := (bodies ++ inits).findSome? unknownBuiltinIn then
    fail s!"use of unknown builtin '{name}'"

/-- Whether a statement has a computed `goto` (GNU `goto *e`). -/
partial def hasComputedGoto : LeanCFrontend.Ast.Stmt → Bool
  | .computedGoto _ => true
  | .block _ b => b.any hasComputedGoto
  | .ite _ t e => hasComputedGoto t || hasComputedGoto e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => hasComputedGoto b
  | .case _ _ s | .default s | .label _ s | .vlaExit _ s => hasComputedGoto s
  | _ => false

/-- GNU C that the frontend accepts, that no profile class rejects, and
that CompCert does not have. Each rejects the whole unit, as CompCert's
parser or Elab does, not only what Cleanup keeps.
- Labels as values (`&&label`, `goto *e`, lean-c-frontend #229): a syntax
  error for CompCert's parser.
- The static initialisation of a flexible array member (GCC's extension,
  lean-c-frontend #214, `GlobalInit.flexCount`): Elab refuses it
  (`initializer element is not a compile-time constant`). -/
def checkGnuExtensions (p : LeanCFrontend.Ast.Program) : M Unit := do
  let anyLabel : String → String → Bool := fun _ _ => true
  let bodies := p.functions.toList.filterMap (·.body)
  if bodies.any (fun b => LeanCFrontend.Ast.Stmt.takesLabel anyLabel b.body || hasComputedGoto b.body)
      || p.globals.any (fun g => g.labelOwner.isSome ||
        (g.init.any fun i => !(LeanCFrontend.Ast.StaticInit.labelFunctions #[] i.typed).isEmpty)) then
    labelsAsValues
  if let some g := p.globals.find? (fun g => g.init.any (·.flexCount != 0)) then
    unsupported s!"static initialization of the flexible array member of '{g.name}' (a GNU extension)"

/-- The composites a type refers to (`Cleanup.add_typ`). -/
partial def typeComposites (acc : Array Nat) (q : QualType) : Array Nat :=
  match q.ty with
  | .pointer p => typeComposites acc p
  | .array e _ => typeComposites acc e
  | .function f => f.params.foldl typeComposites (typeComposites acc f.ret)
  | .composite id => if id == 0 then acc else acc.push id  -- `__va_list_tag`
  | .atomic b _ _ => typeComposites acc (.ofType b)
  | _ => acc

partial def typedefNames (acc : Array String) (q : QualType) : Array String :=
  let acc := match q.written with
    | some n => acc.push n
    | none => acc
  match q.ty with
  | .pointer p => typedefNames acc p
  | .array e _ => typedefNames acc e
  | .function f => f.params.foldl typedefNames (typedefNames acc f.ret)
  | _ => acc

/-! ## Facts about symbols (`C2C.decl_atom`) -/

/-- The value of the type's top-level (or, for an array, element)
qualifiers (`Cutil.attributes_of_type`). -/
partial def topQuals (q : QualType) : LeanCFrontend.Ast.Quals :=
  match q.ty with
  | .array e _ => (topQuals e).union q.quals
  | _ => q.quals

def isComplete (q : QualType) : M Bool := do
  match q.ty with
  | .array _ (.fixed _) => return true
  | .array _ _ => return false
  | .composite id => return (← get).program.composites[id]?.any (·.complete)
  | .void => return false
  | _ => return true

def SectionInfo.pick (si : SectionInfo) (initKind : String) : Section :=
  match initKind with
  | "uninit" => si.uninit
  | "init_reloc" => si.initReloc
  | _ => si.init

/-- `Sections.for_variable`: the section and the access mode. -/
def variableSection (pst : PragmaState) (name : String) (g : GlobalVar) (size : Int) (complete : Bool)
    (initKind : String) : Section × String :=
  let q := topQuals g.type
  let readonly := q.const && !q.volatile
  match pst.uses.get? name, g.attrs.sectionName with
  | some si, _ => (si.pick initKind, si.access)
  | none, some n => (.user n (!readonly) false, "default")
  | none, none =>
      -- `-fsmall-data` and `-fsmall-const` are 0; an incomplete type has
      -- the largest size.
      let small := complete && size ≤ 0
      let cls := if readonly then (if small then "SCONST" else "CONST") else (if small then "SDATA" else "DATA")
      let si := pst.table.getD cls default
      (si.pick initKind, si.access)

/-- `Sections.for_function`. -/
def functionSections (pst : PragmaState) (name : String) (f : FunctionDecl) : List Section :=
  let code := match pst.uses.get? name, f.attrs.sectionName with
    | some si, _ => si.init
    | none, some n => .user n false true
    | none, none => (pst.table.getD "CODE" default).init
  [code, (pst.table.getD "LITERAL" default).init, (pst.table.getD "JUMPTABLE" default).init]

/-- `Sections.for_stringlit` (`with_size`). -/
def stringSection (pst : PragmaState) (size : Nat) : Section :=
  match (pst.table.getD "STRING" default).init with
  | .string _ => .string size
  | .literal _ => .literal size
  | s => s

/-! ## Ordering and names -/

/-- How a file-scope declaration declares its identifier, for C2C's
placement (`topPosition`). -/
inductive TopKind where
  /-- A function definition, or an object definition with an initialiser. -/
  | definition
  /-- A declaration without initialiser and without `extern`: a tentative
  definition of an object, or a function declaration without `extern`. -/
  | tentative
  | extern
  deriving Inhabited, BEq

/-- A file-scope declaration of an identifier, at the offset of its name,
with the storage class it writes (`static`, `extern` or `default`). -/
structure TopDecl where
  name : String
  offset : Nat
  kind : TopKind
  sclass : String := "default"
  deriving Inhabited

def sclassOf : DeclStorage → String
  | .static => "static"
  | .extern => "extern"
  | .none => "default"

def topDeclOf (name : String) (d : DeclLoc) : TopDecl :=
  let kind : TopKind := if d.status == .definition then .definition
    else if d.storage == .extern then .extern else .tentative
  { name, offset := d.loc.offset, kind, sclass := sclassOf d.storage }

/-- Whether a declaration is one written at file scope. -/
def atFileScope (d : DeclLoc) : Bool := d.scope == .file && !d.implicit

/-- The file-scope declarations of the program's objects and functions, in
source order (`declLocs`). -/
def topDecls (p : LeanCFrontend.Ast.Program) : Array TopDecl :=
  let ds := p.globals.foldl (fun a g => a ++ (g.declLocs.filter atFileScope).map (topDeclOf g.name)) #[] ++
    p.functions.foldl (fun a f => a ++ (f.declLocs.filter atFileScope).map (topDeclOf f.name)) #[]
  ds.qsort (fun a b => a.offset < b.offset)

/-- Where C2C puts a file-scope identifier: at its definition, else at its
last tentative definition, else at its last declaration. -/
def topPosition (decls : Array TopDecl) (name : String) : Option Nat :=
  let ds := decls.filter (·.name == name)
  let last (k : TopKind) := (ds.filter (·.kind == k)).back?.map (·.offset)
  (last .definition).orElse fun _ => (last .tentative).orElse fun _ => last .extern

/-- The storage class Elab gives the declaration that `topPosition` picks:
`Elab.combine_toplevel_definitions` over the declarations up to it. Those
are the file-scope declarations and, for Elab declares them at file scope
as `extern`, the block-scope ones and an implicit declaration of a
function: the positions among `declLocs` that are not file-scope
declarations. -/
def topStorage (decls : Array TopDecl) (name : String) (declLocs : Array DeclLoc)
    (isFunction : Bool) : Option String := do
  let pos ← topPosition decls name
  let top := decls.filter (fun d => d.name == name)
  let inner : Array TopDecl := (declLocs.filter (!atFileScope ·)).map
    fun l => { name, offset := l.loc.offset, kind := .extern, sclass := "extern" }
  let ds := ((top ++ inner).filter (·.offset ≤ pos)).qsort (fun a b => a.offset < b.offset)
  let first ← ds[0]?
  return ds.foldl (init := first.sclass) fun old d =>
    let sto := d.sclass
    if old == sto then sto
    else if sto == "static" then "static"
    else if old == "static" then "static"
    else if old == "extern" then (if isFunction then "extern" else sto)
    else if sto == "extern" then "extern"
    else old

/-- A sort key: position, then rank among the objects emitted at that
position (an enclosing function's `__func__` and block-scope statics come
before it), then source offset. -/
abbrev Key := Nat × Nat × Nat

def keyLt (a b : Key) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

inductive Entity where
  | var (g : GlobalVar)
  | fn (f : FunctionDecl)
  /-- The `__func__` of the function definition `f`. -/
  | func (f : FunctionDecl)

def Entity.symbol : Entity → String
  | .var g => g.symbol
  | .fn f => f.symbol
  | .func f => s!"__func__ of {f.symbol}"

/-! ## The program -/

def defaultFlags : Flags := {}

def extFunction (name : String) (t : type) : M (fundef function) := do
  match t with
  | .Tfunction args res cc =>
      let sg := signature_of_type args res cc
      let ef : Common.AST.external_function :=
        if name == "malloc" then .EF_malloc
        else if name == "free" then .EF_free
        else .EF_external (rocqString name) sg
      return .External ef args res cc
  | _ => fail s!"internal error: function {name} without function type"

def initKindOf (data : List Common.AST.init_data) : String :=
  if data.any (fun d => match d with | .Init_addrof .. => true | _ => false) then "init_reloc" else "init"

/-- The other names of a symbol (`Program.sharedGlobals`,
`Program.sharedFunctions`, lean-c-frontend #184): C identifiers that
`__asm__` labels make share a symbol. CompCert's parser has no `asm` label
on a declaration, and the profile's `asm-label` class rejects them outside
the system headers (`Api.profileFor`), so only a header can give one. Each
name would be a separate entity of one symbol, which a Csyntax program
cannot express, so the program is rejected rather than merged. -/
def checkSharedNames (p : LeanCFrontend.Ast.Program) : M Unit := do
  let shared := (p.sharedGlobals.map fun g => (g.name, g.symbol)) ++
    p.sharedFunctions.map fun f => (f.name, f.symbol)
  if let some (name, sym) := shared[0]? then
    fail s!"'{name}' is another name of the symbol '{sym}' through an '__asm__' label, \
      which CompCert does not support"

/-- The outermost array bounds of parameters (`Param.outerBound`,
lean-c-frontend #189). Elab adjusts `T a[n]` and `T a[static n]` to
`T *a` and drops the bound, which C2C never sees, so a constant bound is
ignored. A variable one is a variable length array, which the profile
excludes, as Elab does (`size of array is not a compile-time constant`). -/
def checkParams (p : LeanCFrontend.Ast.Program) : M Unit := do
  for f in p.functions do
    if let some b := f.body then
      for q in b.params do
        if let some { len := .variable _, .. } := q.outerBound then
          excluded "variable length arrays"

/-- Whether the token at `a` precedes the token at `b` in the unit, by their
offsets in the preprocessed text where both have one. -/
def SrcPos.before (a b : LeanCFrontend.SrcPos) : Bool :=
  if a.offset != 0 && b.offset != 0 then a.offset < b.offset
  else a.line < b.line || (a.line == b.line && a.col < b.col)

/-- Functions whose declarations the frontend reads as GCC 14 does where
Elab gives them other types, which no node of the AST shows:

- A qualified function type (`const FT f;` for a typedef `FT` of a
  function type, C17 6.7.3p9: undefined; lean-c-frontend #384). Elab keeps
  the qualifiers, so that a declaration of the function with an
  unqualified type, a definition among them, is its `redefinition of 'f'
  with a different type`; the frontend merges the qualifiers over the
  declarations (`FunctionDecl.typeQuals`) and drops them from the type.
  Every declaration of such a function after the first, and a definition,
  is rejected, since the AST does not say which declarations had them; a
  function declared once, so, is equal to Elab's.
- An implicit declaration of a function (`-fpermissive`) after a
  declaration of it whose block has ended (`{ extern int h(char *); }
  h(1)`, #398). The frontend's call has the implicit declaration's type
  `int ()`; Elab's has the type of the earlier declaration, which stays in
  its environment, so that its arguments are converted to the prototype's
  parameter types. When the function has a prototype, so, the two calls
  differ.
- An old-style definition of one of GCC's built-in library functions
  (`int abs() { ... }`) followed by another declaration of it (#389).
  The frontend warns (`decl.builtin-mismatch`) and lets the later
  declaration have a prototype (`int abs(int);`), as GCC 14 does; Elab
  gives the definition the type `int (void)`, which such a prototype
  contradicts (`redefinition of 'abs' with a different type`), and the
  translated call would not match the function's type. -/
def checkFunctionDecls (p : LeanCFrontend.Ast.Program) (warnings : Array LeanCFrontend.Diagnostic) :
    M Unit := do
  let mismatched := warnings.filterMap fun d =>
    if d.id == "decl.builtin-mismatch" then d.range.map (·.start) else none
  for f in p.functions do
    let explicitDecls := f.declLocs.filter (!·.implicit)
    let q := f.typeQuals
    if (q.const || q.volatile) && (f.body.isSome || f.declLocs.size > 1) then
      fail s!"'{f.name}' is declared with a qualified function type and redeclared \
        (C17 6.7.3p9), which CompCert rejects unless every declaration has the same \
        qualifiers"
    if f.type.prototyped then
      for d in f.declLocs do
        if d.implicit && explicitDecls.any (SrcPos.before ·.loc d.loc) then
          fail s!"implicit declaration of function '{f.name}' after a declaration of it \
            whose scope has ended: CompCert gives the call that declaration's type"
    if f.body.isSome then
      for d in explicitDecls do
        if d.status == .definition && mismatched.any (fun m => m.line == d.loc.line &&
            m.col == d.loc.col && m.file == d.loc.file) &&
            explicitDecls.any (SrcPos.before d.loc ·.loc) then
          fail s!"the old-style definition of the built-in function '{f.name}' is \
            redeclared after it: CompCert gives the definition the type of a function \
            without parameters, which a later prototype contradicts"

/-- Translate a program. -/
def translate (p : LeanCFrontend.Ast.Program) (flags : Flags)
    (warnings : Array LeanCFrontend.Diagnostic := #[]) : M Output := do
  checkSharedNames p
  checkFunctionDecls p warnings
  let p := { p with functions := p.functions.map fun f =>
    { f with body := f.body.map fun b =>
      { b with body := dropDeclarationPoints b.body } } }
  checkParams p
  checkGnuExtensions p
  checkUnknownBuiltins p
  let tops := topDecls p
  modify fun s => { s with program := p, flags }
  -- Cleanup: what the externally visible definitions refer to.
  let globalsBy : Std.HashMap String GlobalVar := p.globals.foldl (fun m g => m.insert g.symbol g) {}
  let functionsBy : Std.HashMap String FunctionDecl := p.functions.foldl (fun m f => m.insert f.symbol f) {}
  let roots : Array String :=
    (p.globals.filter (fun g => g.linkage == .external && g.status != .declaration)).map (·.symbol) ++
    (p.functions.filter (fun f => f.definition == .external)).map (·.symbol)
  let mut kept : Std.HashSet String := {}
  let mut types : Array QualType := #[]
  let mut work := roots.toList
  while h : work ≠ [] do
    let s := work.head h
    work := work.tail
    if kept.contains s then continue
    kept := kept.insert s
    let mut acc : Array String × Array QualType := (#[], #[])
    if let some g := globalsBy.get? s then
      acc := (acc.1, acc.2.push g.type)
      if let some i := g.init then
        acc := (staticInitExprs i.typed).foldl exprRefs acc
    if let some f := functionsBy.get? s then
      acc := (acc.1, acc.2.push (.ofType (.function f.type)))
      if let some b := f.body then
        acc := (acc.1, acc.2 ++ b.params.map (·.var.type) ++ b.locals.map (·.type))
        acc := (stmtExprs b.body).foldl exprRefs acc
    types := types ++ acc.2
    work := acc.1.toList.filter (!kept.contains ·) ++ work
  -- The composites kept: those the kept types refer to, and their members'.
  let mut keptComposites : Std.HashSet Nat := {}
  let mut cwork := (types.foldl typeComposites #[]).toList
  while h : cwork ≠ [] do
    let c := cwork.head h
    cwork := cwork.tail
    if keptComposites.contains c then continue
    keptComposites := keptComposites.insert c
    if let some co := p.composites[c]? then
      for m in co.members do
        cwork := (typeComposites #[] m.type).toList ++ cwork
  -- Names.
  let builtinNames := compcertBuiltins.map (·.name) ++ ["__builtin_va_list", "__builtin_debug"]
  let isBuiltin (n : String) := builtinNames.contains n
  let publicNames : List String :=
    (p.globals.filter (fun g => g.linkage == .external && kept.contains g.symbol)).toList.map (·.name) ++
    (p.functions.filter (fun f => f.linkage == .external && kept.contains f.symbol)).toList.map (·.name)
  let reserved : Std.HashSet String := (builtinNames ++ publicNames).foldl (·.insert ·) {}
  nameComposites reserved keptComposites
  let compDefs ← convComposites
  checkLayouts
  -- The globals' explicit alignments, which their references carry, as
  -- the declaration in scope gives them (`Types.useAlignas`).
  for g in p.globals do
    if kept.contains g.symbol then
      if let some ds := alignDecls g.declLocs then
        -- Every declaration's alignment is among them (lean-c-frontend #111).
        unless (ds.back?.bind (·.alignas)) == g.explicitAlign.map log2 do
          fail s!"internal error: the alignments of the declarations of '{g.name}'"
        modify fun s => { s with globalAlignas := s.globalAlignas.insert g.symbol ds }
      else if g.explicitAlign.isSome && !g.declLocs.isEmpty then
        fail s!"internal error: the alignments of the declarations of '{g.name}'"
  let compositeNames := (← get).compositeNames
  let mut used := reserved
  for i in [0:compositeNames.size] do
    if keptComposites.contains i then used := used.insert compositeNames[i]!
  for t in types do
    for n in typedefNames #[] t do used := used.insert n
  for en in p.enums do
    if let some t := en.tag then used := used.insert t
    for (n, _) in en.enumerators do used := used.insert n
  -- The program's globals in C2C's order.
  let defOffsets : Array (Nat × FunctionDecl) :=
    (p.functions.filter (·.body.isSome)).filterMap fun f =>
      (topPosition tops f.name).map (·, f)
  -- The function definition containing an offset: the last one before
  -- it, with no file-scope declaration in between.
  let enclosing (ofs : Nat) : Option Nat :=
    match (defOffsets.filter (·.1 < ofs)).foldl (fun acc (o, _) => some (max o (acc.getD 0))) none with
    | some o => if tops.any (fun d => o < d.offset && d.offset < ofs) then none else some o
    | none => none
  let mut entities : Array (Key × Entity) := #[]
  for g in p.globals do
    if !kept.contains g.symbol then continue
    -- Block-scope statics and block-scope `extern` declarations without a
    -- file-scope one are emitted by Elab before the enclosing function.
    let blockKey (ofs : Nat) : Key := ((enclosing ofs).getD ofs, 1, ofs)
    let key : Key := match g.linkage with
      | .none =>
          if isCompoundLiteral g.name && (enclosing g.loc.offset).isNone then
            -- `Unblock.unblock_decl`: a file-scope compound literal is a
            -- static before the declaration whose initialiser has it.
            let user := (tops.filter (·.offset ≤ g.loc.offset)).foldl (fun a d => max a d.offset) 0
            (user, 1, g.loc.offset)
          else blockKey g.loc.offset
      | _ => match topPosition tops g.name with
        | some pos => (pos, 2, 0)
        | none => blockKey g.loc.offset
    entities := entities.push (key, .var g)
  -- `__func__` (`StringData.func`): one string per function that uses it,
  -- holding the function's name. Elab defines a function's `__func__` for
  -- every function, and Cleanup removes it when nothing kept refers to it
  -- (a `sizeof` operand, which the frontend folds, does not).
  let funcStringOf (f : FunctionDecl) : Option LeanCFrontend.Ast.StringData :=
    if f.body.isNone then none else
    p.strings.find? fun sd => sd.func && sd.units == (f.name.toUTF8.toList.map (·.toNat)).toArray.push 0
  for f in p.functions do
    if !kept.contains f.symbol || isBuiltin f.name then continue
    let key : Key := match topPosition tops f.name with
      | some pos => (pos, 2, 0)
      | none => ((enclosing f.loc.offset).getD f.loc.offset, 1, f.loc.offset)
    let pos := key.1
    entities := entities.push (key, .fn f)
    if let some sd := funcStringOf f then
      if kept.contains sd.symbol then
        entities := entities.push ((pos, 0, 0), .func f)
  let ordered := entities.qsort (fun a b => keyLt a.1 b.1)
  for f in p.functions do
    if let some body := f.body then
      if let .mk ret _ va false := f.type then
        let ofs := (topPosition tops f.name).getD f.loc.offset
        -- A promoted K&R parameter is passed at its promoted type (`Stmt.convFunction`).
        let ps := body.params.toList.map fun p =>
          if body.knr && !p.incoming.ty.same p.var.type.ty then p.incoming else p.var.type
        let t : QualType := .ofType (.function (.mk ret ps va true))
        modify fun s => { s with definedTypes := s.definedTypes.insert f.symbol (ofs, t) }
  -- Rename the globals that are not public, in order.
  let mut globalNames : Std.HashMap String String := {}
  let mut funcNames : Std.HashMap String String := {}
  let mut usedBefore : Std.HashMap String (Std.HashSet String) := {}
  for (_, ent) in ordered do
    match ent with
    | .var g =>
        if g.linkage == .external then globalNames := globalNames.insert g.symbol g.name
        else
          let (n, u) := renameIn used (if isCompoundLiteral g.name then "__compound" else g.name)
          used := u
          globalNames := globalNames.insert g.symbol n
    | .fn f =>
        if f.linkage == .external then globalNames := globalNames.insert f.symbol f.name
        else
          let (n, u) := renameIn used f.name
          used := u
          globalNames := globalNames.insert f.symbol n
        if f.body.isSome then usedBefore := usedBefore.insert f.symbol used
    | .func f =>
        let (n, u) := renameIn used "__func__"
        used := u
        funcNames := funcNames.insert f.symbol n
        if let some sd := funcStringOf f then
          let t := Cfrontend.Ctypes.type.Tarray (.Tint .I8 .Signed noattr) (zOfNat sd.units.size) noattr
          modify fun s => { s with funcGlobals := s.funcGlobals.insert sd.symbol (n, t) }
  modify fun s => { s with globalNames }
  -- Translate.
  let mut userDefs : Array (Ident × Common.AST.globdef (fundef function) type) := #[]
  let mut decls : Array (Ident × DeclInfo) := #[]
  -- CompCert's pragmas take effect for the globals after them. Those in
  -- function bodies (`Stmt.pragma`), which Elab ignores with a warning,
  -- unblock to nothing (`Stmt.unblockStmt`).
  let mut pst : PragmaState := {}
  let mut pendingPragmas := p.pragmas.toList.map fun d => (d.loc.offset, d.text)
  for (key, ent) in ordered do
    while true do
      match pendingPragmas with
      | (ofs, text) :: rest =>
          if ofs < key.1 then
            pendingPragmas := rest
            match pst.process text with
            | .ok (some st) => pst := st
            | .ok none => pure ()
            | .error msg => fail msg
          else break
      | [] => break
    match ent with
    | .func f =>
        let some n := funcNames.get? f.symbol | fail "internal error: __func__"
        let bytes := f.name.toUTF8.toList.map (·.toNat) ++ [0]
        let ty : type := .Tarray (.Tint .I8 .Signed noattr) (zOfNat bytes.length) noattr
        let x ← intern n
        let data := bytes.map fun b => Common.AST.init_data.Init_int8 (mkInt (Int.ofNat b))
        let gv : Common.AST.globvar type :=
          { gvar_info := ty, gvar_init := data, gvar_readonly := true, gvar_volatile := false }
        userDefs := userDefs.push (x, .Gvar gv)
        decls := decls.push (x, ⟨"static", true, some bytes.length, some 1, [.const "init"], "default", "none"⟩)
    | .var g =>
        let name ← globalName g.symbol
        let x ← intern name
        -- The alignment of the declaration C2C keeps (`Types.keptDecl`).
        let ty0 ← convType g.type
        let ty := match definitionAlignas g.declLocs with
          | some l => setAlignas l ty0
          | none => ty0
        let size ← sizeofT ty
        let align ← alignofT ty
        let complete ← isComplete g.type
        -- A block-scope static without initialiser has none for C2C.
        let init := match g.linkage, g.init with
          | .none, some i => if i.typed.isZero then none else some i
          | _, i => if g.status == DefStatus.definition then i else none
        let data ← match init with
          | some i => do translInit ty (← shapeInit g.type i.typed)
          | none => pure (if g.status == DefStatus.declaration then [] else [Common.AST.init_data.Init_space (zInt size)])
        let initKind := if init.isNone then "uninit" else initKindOf data
        let q := topQuals g.type
        let gv : Common.AST.globvar type :=
          { gvar_info := ty, gvar_init := data, gvar_readonly := q.const && !q.volatile, gvar_volatile := q.volatile }
        userDefs := userDefs.push (x, .Gvar gv)
        let storage := match g.linkage, g.status with
          | .external, .declaration => "extern"
          | .external, _ => (topStorage tops g.name g.declLocs false).getD "default"
          | _, _ => "static"
        let (sec, access) := variableSection pst name g size complete initKind
        let info : DeclInfo := ⟨storage, init.isSome, some size, some align.toNat, [sec], access, "none"⟩
        decls := decls.push (x, info)
    | .fn f =>
        let name ← globalName f.symbol
        let x ← intern name
        match f.body with
        | none =>
            let t ← convFunType f.type
            userDefs := userDefs.push (x, .Gfun (← extFunction name t))
        | some body =>
            let usedHere := (usedBefore.get? f.symbol).getD used
            let fd ← convFunction f body usedHere
            userDefs := userDefs.push (x, .Gfun (.Internal fd))
            let inline := if f.noinline || f.type.variadic then "noinline"
              else if f.isInline then "inline" else "none"
            let storage := if f.linkage == .external then (topStorage tops f.name f.declLocs true).getD "default"
              else "static"
            let info : DeclInfo := ⟨storage, true, none, none,
              functionSections pst name f, "default", inline⟩
            decls := decls.push (x, info)
  -- String literals, in C2C's numbering (OCaml's hash table order cannot be
  -- reproduced; the definitions are in numbering order).
  let mut stringDefs : Array (Ident × Common.AST.globdef (fundef function) type) := #[]
  let s ← get
  for key in s.stringOrder do
    let some lit := s.strings.get? key | fail "internal error: string"
    let elemTy ← stringElemType lit.elem
    let elemSize := (← sizeofT elemTy).toNat
    let x ← intern lit.name
    let data := lit.units.toList.map fun u => match elemSize with
      | 1 => Common.AST.init_data.Init_int8 (mkInt u)
      | 2 => .Init_int16 (mkInt u)
      | _ => .Init_int32 (mkInt u)
    let gv : Common.AST.globvar type :=
      { gvar_info := .Tarray elemTy (zOfNat lit.units.size) noattr, gvar_init := data, gvar_readonly := true,
        gvar_volatile := false }
    stringDefs := stringDefs.push (x, .Gvar gv)
    let mergeable := if (lit.units.toList.dropLast).contains 0 then 0 else elemSize
    let info : DeclInfo := ⟨"static", true, some (lit.units.size * elemSize), some elemSize,
      [stringSection pst mergeable], "default", "none"⟩
    decls := decls.push (x, info)
  -- CompCert's builtins, `__builtin_debug`, and the runtime helpers.
  let mut builtinDefs : Array (Ident × Common.AST.globdef (fundef function) type) := #[]
  for b in compcertBuiltins do
    let sg := signature_of_type b.args b.res (builtinCallconv b)
    builtinDefs := builtinDefs.push (← intern b.name,
      .Gfun (.External (.EF_builtin (rocqString b.name) sg) b.args b.res (builtinCallconv b)))
  let debugCc : Common.AST.calling_convention := { cc_vararg := some (zOfNat 1), cc_unproto := false, cc_structret := false }
  let debugArgs : List type := [.Tint .I32 .Signed noattr]
  builtinDefs := builtinDefs.push (← intern "__builtin_debug",
    .Gfun (.External (.EF_external (rocqString "__builtin_debug") (signature_of_type debugArgs .Tvoid debugCc))
      debugArgs .Tvoid debugCc))
  let mut helperDefs : Array (Ident × Common.AST.globdef (fundef function) type) := #[]
  for (n, res, args) in runtimeHelpers do
    let sg := signature_of_type args res Common.AST.cc_default
    helperDefs := helperDefs.push (← intern n,
      .Gfun (.External (.EF_runtime (rocqString n) sg) args res Common.AST.cc_default))
  let defs := (helperDefs ++ stringDefs ++ builtinDefs ++ userDefs).toList
  let declsBy : Std.HashMap Nat DeclInfo := decls.foldl (fun m (x, d) => m.insert (PArith.BinPos.Pos.to_nat x) d) {}
  let publics := defs.foldl (fun acc (x, _) =>
    match declsBy.get? (PArith.BinPos.Pos.to_nat x) with
    | some d => if d.storage == "static" then acc else x :: acc
    | none => x :: acc) []
  let main ← intern "main"
  let s ← get
  let keptIdents : Std.HashSet Nat := (List.range compositeNames.size).foldl (fun acc i =>
    if keptComposites.contains i then
      match s.atoms.get? compositeNames[i]! with
      | some n => acc.insert n
      | none => acc
    else acc) {}
  let composites := compDefs.filter fun d => match d with
    | .Composite x _ _ _ => keptIdents.contains (PArith.BinPos.Pos.to_nat x)
  let names := s.atomNames.toList.zipIdx.toArray.map fun (n, i) => (i + 1, n)
  return { defs, publics, main, composites, decls, names, fresh := s.atomNames.size + 1,
           reserved := pst.reserved }

end CompCert4Lean.Import
