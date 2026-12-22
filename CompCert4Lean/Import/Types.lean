import CompCert4Lean.Import.Monad

/-!
# Types and composites

The frontend's types become CompCert C types as the OCaml frontend's C2C
makes them (`cfrontend/C2C.ml`, `convertTyp`): `const` and `restrict` are
dropped, `volatile` is kept, enumerated types are `int`, `long` is 64-bit,
`long double` is `double` under `-flongdouble` and C2C's error otherwise
(`convertFkind`; the frontend's profile has rejected every `long double`
outside the system headers then, so only the types of system-header
declarations reach here), and an incomplete array has length 0.

Composite layouts are never recomputed silently: after the composite
environment is built with CompCert's own rules (`Ctypes.build_composite_env`),
`checkLayouts` compares every size, alignment, member offset and bit-field
placement with the frontend's table, and a mismatch is a diagnostic.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes
open LeanCFrontend.Ast (QualType CType FunType)

def attrOf (volatile : Bool) (alignas : Option Nat := none) : attr :=
  { attr_volatile := volatile,
    attr_alignas := alignas.map fun n => if n == 0 then .N0 else .Npos (PArith.BinPos.Pos.of_nat n) }

def log2 (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + log2 (n / 2)

def withAttr (a : attr) : type → type := change_attributes (fun _ => a)

def addVolatile (t : type) : type :=
  change_attributes (fun a => { a with attr_volatile := true }) t

def setAlignas (log : Nat) (t : type) : type :=
  change_attributes (fun a => { a with attr_alignas := (attrOf false (some log)).attr_alignas }) t

def intType (k : LeanCFrontend.IntKind) (a : attr) : M type :=
  match k with
  | .bool => return .Tint .IBool .Unsigned a
  | .char | .schar => return .Tint .I8 .Signed a
  | .uchar => return .Tint .I8 .Unsigned a
  | .short => return .Tint .I16 .Signed a
  | .ushort => return .Tint .I16 .Unsigned a
  | .int => return .Tint .I32 .Signed a
  | .uint => return .Tint .I32 .Unsigned a
  | .long | .llong => return .Tlong .Signed a
  | .ulong | .ullong => return .Tlong .Unsigned a
  | .int128 | .uint128 => excluded "'__int128'"
  -- GCC's integer type of a bit-field's width (lean-c-frontend #84). The
  -- profile rejects it where `sizeof`, `_Alignof`, `typeof`, `__auto_type`
  -- and `_Generic` would see it (`bit-field-type`), so no object, member or
  -- function has it. An expression's type still may be one: the promotion
  -- of a field wider than `int` and narrower than its type (`s.x + 1` for an
  -- `unsigned long x : 40`, done modulo 2^40). CompCert has no such type,
  -- and the kind does not say the declared one. Never silently another type.
  | .bits sg w => fail s!"unsupported feature: the type of a {w}-bit {if sg then "signed" else "unsigned"} bit-field value (GCC's type of the field's width)"

def compositeIdent (id : Nat) : M Ident := do
  let some name := (← get).compositeNames[id]? | fail s!"internal error: composite {id}"
  intern name

def isUnionComposite (id : Nat) : M Bool := do
  let some c := (← get).program.composites[id]? | fail s!"internal error: composite {id}"
  return c.isUnion

/-- The frontend's `__va_list_tag`, entry 0 of its composite table. -/
def isVaListTag (id : Nat) : M Bool := do
  return id == 0 && ((← get).program.composites[0]?.bind (·.tag)) == some "__va_list_tag"

mutual
/-- The CompCert type of a frontend type. The alignment of a GNU aligned
type (`Quals.align`) is CompCert's `_Alignas` attribute, as C2C converts
`aligned` (`convertAttribute`). -/
partial def convType (q : QualType) : M type := do
  let a := attrOf q.quals.volatile (if q.quals.align > 0 then some (log2 q.quals.align) else none)
  convCType q.ty a

partial def convCType (t : CType) (a : attr) : M type := do
  match t with
  | .void => return .Tvoid
  | .int k => intType k a
  | .enum _ => return .Tint .I32 .Signed a
  | .float .float => return .Tfloat .F32 a
  | .float .double => return .Tfloat .F64 a
  | .float .longDouble =>
      if (← get).flags.longDouble then return .Tfloat .F64 a
      else fail "unsupported feature: 'long double' type"
  | .complex _ => excluded "complex types"
  | .pointer p => return .Tpointer (← convType p) a
  -- `va_list` is `unsigned long[3]` for CompCert (`Machine.x86_64`), and
  -- an array of one `__va_list_tag` for the frontend (as for GCC); both
  -- have size 24 and alignment 8. A decayed `va_list` points to the tag.
  | .array elem len =>
      if let .composite id := elem.ty then
        if len matches .fixed 1 then
          if ← isVaListTag id then return .Tarray (.Tlong .Unsigned noattr) (zInt 3) a
      let n ← match len with
        | .fixed n => pure (Int.ofNat n)
        | .incomplete => pure 0
        | _ => fail "unsupported feature: variable length arrays"
      return .Tarray (← convType elem) (zInt n) a
  | .function f => convFunType f
  | .composite id =>
      if ← isVaListTag id then return .Tlong .Unsigned a
      let x ← compositeIdent id
      return if ← isUnionComposite id then .Tunion x a else .Tstruct x a
  | .nullptr => fail "unsupported feature: 'nullptr_t'"
  | .atomic .. => excluded "'_Atomic' types"

/-- A function type, after `StructPassing`'s rewriting with
`-fstruct-passing` (x86-64: `SR_ref`, `SP_ref_callee`): a structure or
union result is returned through a pointer passed first, and the type
records it (`cc_structret`). Without the option, C2C rejects such types. -/
partial def convFunType (f : FunType) : M type := do
  -- `T f(...)`, which the frontend accepts in the GNU dialects before C23
  -- (lean-c-frontend #389), as GCC does, is a syntax error for CompCert's
  -- parser, which wants a named parameter before the `...`.
  if f.prototyped && f.variadic && f.params.isEmpty then
    fail "a variadic function type without a named parameter ('(...)'), which CompCert's parser rejects"
  let ret ← convType f.ret
  let ps ← if f.prototyped then f.params.mapM convType else pure []
  let composite (t : type) := match t with | .Tstruct .. | .Tunion .. => true | _ => false
  if !(← get).flags.structPassing then
    if composite ret then
      fail "unsupported feature: function returning a struct or union (consider adding option [-fstruct-passing])"
    if ps.any composite then
      fail "unsupported feature: function parameter of struct or union type (consider adding option [-fstruct-passing])"
  if composite ret then
    let ps := if f.prototyped then .Tpointer ret noattr :: ps else ps
    return .Tfunction ps .Tvoid (callconv f ps.length true)
  return .Tfunction ps ret (callconv f ps.length false)

partial def callconv (f : FunType) (nparams : Nat) (structret : Bool) :
    Common.AST.calling_convention :=
  { cc_vararg := if f.prototyped && f.variadic then some (zOfNat nparams) else none,
    cc_unproto := !f.prototyped, cc_structret := structret }
end

/-- The CompCert type of an object: its type, with the alignment attribute
(a log2) that CompCert's Elab gives the type of an object declared with an
explicit alignment (`_Alignas`, or `aligned` on the declaration: the
largest, as `Cutil.alignas_attribute` takes), even when it is the
alignment the object would have anyway (`LocalVar.explicitAlign`; a
global's depends on the declaration, `definitionAlignas`, `useAlignas`). -/
def objectType (q : QualType) (explicitAlign : Option Nat) : M (type × Option Nat) := do
  let t ← convType q
  match explicitAlign with
  | some n => let l := log2 n; return (setAlignas l t, some l)
  | none => return (t, none)

/-- The alignment one declaration specifies (lean-c-frontend #111): the
largest of its `_Alignas` and its `aligned` attribute, which Elab both
makes `_Alignas` attributes of the declared type. -/
def ownAlign (d : LeanCFrontend.Ast.DeclLoc) : Option Nat :=
  match d.alignas, d.gnuAligned with
  | some a, some b => some (max a b)
  | a, b => a <|> b

/-- The declarations of a global object, in source order, with the
`_Alignas` attribute each has in Elab's environment (`AlignDecl`); none
when no declaration specifies an alignment. -/
def alignDecls (ds : Array LeanCFrontend.Ast.DeclLoc) : Option (Array AlignDecl) := Id.run do
  if ds.all (ownAlign · |>.isNone) then return none
  let sorted := ds.qsort (·.loc.offset < ·.loc.offset)
  let mut out : Array AlignDecl := #[]
  let mut acc : Option Nat := none
  for d in sorted do
    acc := match acc, ownAlign d with
      | some a, some b => some (max a b)
      | a, b => a <|> b
    let scope := match d.scopeStart, d.scopeEnd with
      | some s, some e => some (s.offset, e.offset)
      | _, _ => none
    out := out.push { offset := d.loc.offset, alignas := acc.map log2, block := d.scope == .block, scope }
  return some out

/-- The declaration of a global object whose type C2C gives its definition
(`C2C.cleanupGlobals`, which keeps one of Elab's declarations of each
object): the last with an initialiser; otherwise the last without one and
without `extern`, or `extern` after a `static` one, whose storage it keeps
(`Elab.combine_toplevel_definitions`); otherwise the last. -/
def keptDecl (ds : Array LeanCFrontend.Ast.DeclLoc) : Option LeanCFrontend.Ast.DeclLoc := Id.run do
  let sorted := ds.qsort (·.loc.offset < ·.loc.offset)
  let mut strong := none
  let mut weak := none
  let mut static := false
  for d in sorted do
    if d.status == .definition then strong := some d
    else if d.storage != .extern || static then weak := some d
    if d.storage == .static then static := true
  return strong <|> weak <|> sorted.back?

/-- The `_Alignas` attribute (a log2) of the type of a global object's
definition (`keptDecl`): the largest alignment that it or an earlier
declaration specifies. -/
def definitionAlignas (ds : Array LeanCFrontend.Ast.DeclLoc) : Option Nat := do
  let k ← keptDecl ds
  let decls ← alignDecls ds
  (decls.filter (·.offset ≤ k.loc.offset)).back? >>= (·.alignas)

/-- The `_Alignas` attribute (a log2) of the type of a reference at
`offset` to the global object `sym`, `name` in CompCert: that of the
declaration in scope there, in Elab's environment (`alignDecls`). That is
the innermost block-scope declaration whose scope contains the reference
(`DeclLoc.scopeStart`, `DeclLoc.scopeEnd`, lean-c-frontend #117), and
otherwise the last file-scope declaration before it. Elab gives each
declaration the largest alignment it or an earlier one, at any scope,
specifies (`tests/alignment` 26 to 31). -/
def useAlignas (sym name : String) (offset : Nat) : M (Option Nat) := do
  let st ← get
  let some ds := st.globalAlignas.get? sym | return none
  if ds.any (fun d => d.block && d.scope.isNone) then
    fail s!"internal error: a block-scope declaration of '{name}' without its scope"
  let inScope := ds.filter fun d => match d.scope with
    | some (s, e) => s < offset && offset ≤ e
    | none => false
  if let some d := inScope.back? then return d.alignas
  let some d := (ds.filter fun d => !d.block && d.offset < offset).back?
    | fail s!"internal error: a reference to '{name}' outside the scope of its declarations"
  return d.alignas

/-- The integer kind and signedness of a bit-field's declared type, as C2C
gives them (`convertTyp ~bitwidth`): an enumerated bit-field is unsigned
when all its enumerators are representable as unsigned in its width. -/
def bitfieldKind (t : CType) (width : Nat) : M (intsize × signedness) := do
  match t with
  | .int k =>
      match ← intType k noattr with
      | .Tint sz sg _ => return (sz, sg)
      | _ => fail "unsupported feature: bit-field of 64-bit type"
  | .enum id =>
      let some info := (← get).program.enums[id]? | fail "internal error: enum"
      let fits (signed : Bool) := info.enumerators.all fun (_, v) =>
        if signed then -(2 ^ (width - 1) : Int) ≤ v ∧ v < 2 ^ (width - 1)
        else 0 ≤ v ∧ v < 2 ^ width
      if fits false then return (.I32, .Unsigned)
      else return (.I32, .Signed)
  | _ => fail "bit-field must have integer type"

/-- The names of the composites, as CompCert's Rename gives them: the tag,
`<tag>__N` when a tag is reused, and `_N` for an untagged one. -/
def nameComposites (reserved : Std.HashSet String) (kept : Std.HashSet Nat) : M Unit := do
  let p := (← get).program
  let mut used := reserved
  let mut names := #[]
  let mut anon := 0
  for h : j in [0:p.composites.size] do
    let c := p.composites[j]
    -- Rename runs after Cleanup: only the composites kept are named.
    if !kept.contains j then
      names := names.push s!"<unused {j}>"
      continue
    let base ← match c.tag with
      | some t => pure t
      | none => anon := anon + 1; pure s!"_{anon}"
    let mut name := base
    if used.contains name then
      let mut k := 1
      while used.contains s!"{base}__{k}" do k := k + 1
      name := s!"{base}__{k}"
    used := used.insert name
    names := names.push name
  modify fun s => { s with compositeNames := names }

/-- The composites a composite contains by value. -/
partial def containedComposites (t : CType) : List Nat :=
  match t with
  | .composite id => [id]
  | .array e _ => containedComposites e.ty
  | _ => []

/-- The member list of a composite, with C2C's names for anonymous members. -/
def convMembers (j : Nat) (c : LeanCFrontend.Ast.Composite) : M (List member) := do
  let mut out := #[]
  let mut names := #[]
  let mut anon := 0
  for m in c.members do
    match m.bitField with
    | some bf =>
        let (sz, sg) ← bitfieldKind m.type.ty bf.width
        let name := m.name.getD ""
        names := names.push name
        out := out.push (.Member_bitfield (← intern name) sz sg (attrOf m.type.quals.volatile)
          (zOfNat bf.width) m.name.isNone)
    | none =>
        let name ← match m.name with
          | some n => pure n
          | none => do let n := s!"<anon>_{anon}"; anon := anon + 1; pure n
        names := names.push name
        let mut t ← convType m.type
        let natural ← pure (intOfZ (alignof (← get).compEnv t))
        -- The member's own alignment specifiers (lean-c-frontend #117):
        -- Elab makes them attributes of the member's type, the largest
        -- giving its `_Alignas` attribute, also when it is the natural
        -- alignment.
        let own := match m.alignas, m.gnuAligned with
          | some a, some b => some (max a b)
          | a, b => a <|> b
        if c.packed then
          t := setAlignas (log2 (min m.align (Int.toNat natural))) t
        else if let some n := own then
          -- CompCert lets `aligned` lower a member's alignment; GCC and
          -- the frontend do not, outside a packed composite, so the
          -- layouts would differ.
          if (n : Int) < natural then
            fail s!"unsupported feature: 'aligned({n})' on member '{name}' of a structure or union, below its natural alignment {natural} (CompCert lowers the member's alignment, GCC does not)"
          t := setAlignas (log2 n) t
        else if (m.align : Int) > natural then
          t := setAlignas (log2 m.align) t
        out := out.push (.Member_plain (← intern name) t)
  modify fun s => { s with memberNames := s.memberNames.insert j names }
  return out.toList

/-- The complete composites in the order in which CompCert's Elab
completes their definitions: that of their closing braces
(`Composite.defRange`). Composites without a definition follow. -/
def compositeOrder (p : LeanCFrontend.Ast.Program) : Array Nat := Id.run do
  let mut ranked : Array (Nat × Nat) := #[]
  let mut rest : Array Nat := #[]
  for h : j in [0:p.composites.size] do
    let c := p.composites[j]
    if !c.complete then continue
    match c.defRange with
    | some r => ranked := ranked.push (r.stop.offset, j)
    | none => rest := rest.push j
  return (ranked.qsort (fun a b => a.1 < b.1)).map (·.2) ++ rest

/-- The CompCert composite definitions of the frontend's table, each after
the composites it contains, and the composite environment. Entry 0 (the
`va_list` structure) is translated only if it is used, like any other. -/
partial def convComposites : M (List composite_definition) := do
  let p := (← get).program
  let mut done : Std.HashSet Nat := {}
  let mut out : Array composite_definition := #[]
  -- C2C's order is that of the definitions' completion in the source
  -- (`compositeOrder`); an explicit stack puts contained composites first
  -- if that does not.
  for i in compositeOrder p do
    let mut stack := #[(i, false)]
    while h : stack.size > 0 do
      let (j, expanded) := stack[stack.size - 1]
      stack := stack.pop
      if done.contains j then continue
      let some c := p.composites[j]? | fail "internal error: composite"
      if !c.complete then done := done.insert j; continue
      if expanded then
        done := done.insert j
        let ms ← convMembers j c
        let x ← compositeIdent j
        let natural := natOfZ (alignof_composite (← get).compEnv ms)
        let a := if c.align > natural && !c.packed then attrOf false (some (log2 c.align))
          else if c.packed && c.align > 1 then attrOf false (some (log2 c.align))
          else noattr
        let d := Composite x (if c.isUnion then .Union else .Struct) ms a
        out := out.push d
        match add_composite_definitions (← get).compEnv [d] with
        | .OK env => modify fun s => { s with compEnv := env }
        | .Error _ => fail s!"incorrect struct or union definition: {(← get).compositeNames[j]!}"
      else
        stack := stack.push (j, true)
        for m in c.members.toList.reverse do
          for k in containedComposites m.type.ty do
            if !done.contains k then stack := stack.push (k, false)
  return out.toList

/-- Compare CompCert's layout of every complete composite with the
frontend's. -/
def checkLayouts : M Unit := do
  let s ← get
  for h : j in [0:s.program.composites.size] do
    let c := s.program.composites[j]
    if !c.complete then continue
    let x ← compositeIdent j
    let name := s.compositeNames[j]!
    let some co := Lib.Maps.PTree.get x s.compEnv | continue
    let mismatch (what : String) : M Unit :=
      fail s!"layout of '{name}': {what} differs between the C frontend and CompCert (unsupported layout)"
    unless intOfZ co.co_sizeof == c.size do mismatch "the size"
    unless intOfZ co.co_alignof == c.align do mismatch "the alignment"
    let ms : List member := co.co_members
    for m in c.members, cm in ms do
      let fid := name_member cm
      let r := if c.isUnion then union_field_offset s.compEnv fid ms else field_offset s.compEnv fid ms
      -- Unnamed bit-fields are padding: they have no placement of their own.
      if m.bitField.isSome && m.name.isNone then continue
      match m.bitField, r with
      | none, .OK (ofs, .Full) =>
          unless intOfZ ofs == m.offset do mismatch s!"the offset of member {m.name.getD "?"}"
      | some bf, .OK (ofs, .Bits _ _ pos width) =>
          -- The bits a bit-field occupies (little-endian: bit `pos` of the
          -- carrier at byte `ofs`); the carriers may differ.
          unless 8 * intOfZ ofs + intOfZ pos == 8 * bf.unitOffset + bf.bitPos &&
              intOfZ width == bf.width do
            mismatch s!"the placement of bit-field {m.name.getD "?"}"
      | _, _ => mismatch s!"member {m.name.getD "?"}"

end CompCert4Lean.Import
