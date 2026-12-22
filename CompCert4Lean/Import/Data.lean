import CompCert4Lean.Import.Expr

/-!
# Static initialisers

The initialisation data of an object with static storage, as CompCert's
`cfrontend/Initializers.v` (`transl_init`) computes it from the
initialiser C2C gives it.

The frontend's typed initialiser (`StaticInit`) is first put in the shape
of the OCaml frontend's (`cparser/Elab.ml`): an array lists its elements up
to the last one initialised (the rest are padding), a structure all its
named members, members without initialiser getting the default one, and a
character array initialised from a string all its elements. Its scalars are
the frontend's folded constants, which are the values `constval` computes.

`transl_init`'s abstract store (`store_data`, `load_int`), which writes
bit-fields into their carriers and splits overlapping data into bytes, is
then followed step by step, so that the data items are CompCert's.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes
open LeanCFrontend.Ast (QualType CType StaticInit)

/-- A scalar value of an initialiser. -/
inductive SVal where
  | int (n : Int)
  /-- A floating constant, in the format of its type. -/
  | float (v : LeanCFrontend.Ast.FloatBits)
  /-- The address of a symbol (CompCert's name) plus an offset. -/
  | addr (sym : String) (ofs : Int)

/-- An initialiser in the shape C2C passes to `transl_init`. -/
inductive SInit where
  | single (v : SVal)
  | array (elems : List SInit)
  | struct (members : List SInit)
  | union (member : Nat) (i : SInit)

/-- An initialisation datum, before it is a CompCert `init_data`. -/
inductive Datum where
  | i8 (n : Int) | i16 (n : Int) | i32 (n : Int) | i64 (n : Int)
  | float (v : LeanCFrontend.Ast.FloatBits)
  | space (n : Int)
  | addr (sym : String) (ofs : Int)

def Datum.size : Datum → Int
  | .i8 _ => 1 | .i16 _ => 2 | .i32 _ => 4 | .i64 _ | .addr .. => 8
  | .float v => v.size
  | .space n => max n 0

/-! ## Values of the frontend's static scalars -/

mutual
/-- The value of a folded scalar initialiser (an arithmetic constant, a
null or integer-valued pointer, or an address constant). -/
partial def staticValue (e : AExpr) : M SVal := do
  match e.node with
  | .intConst v => return .int v
  | .floatConst v => return .float v
  | .conv k x _ _ =>
      match k with
      | .arrayDecay | .functionDecay => staticAddress x
      | .toBool =>
          -- A `_Bool` initialised from a pointer constant (lean-c-frontend
          -- #68). `Initializers.do_cast` casts it in the empty memory:
          -- an integer-valued pointer gives 0 or 1, and an address is
          -- not a weakly valid pointer there, so the cast is undefined.
          match ← staticValue x with
          | .int n => return .int (if n == 0 then 0 else 1)
          | .addr .. => fail "initializer element is not a compile-time constant (undefined cast)"
          | .float _ => fail "internal error: a floating static initialiser converted to _Bool"
      | _ => staticValue x
  | .addrOf x => staticAddress x
  | .ptrAdd p i elemSize sub =>
      let base ← staticValue p
      let .int n ← staticValue i | fail "initializer element is not a compile-time constant"
      let d := n * elemSize
      match base with
      | .addr s o => return .addr s (if sub then o - d else o + d)
      | .int m => return .int (if sub then m - d else m + d)
      | _ => fail "initializer element is not a compile-time constant"
  | .cond c a b =>
      -- The frontend keeps the condition of a folded conditional
      -- (lean-c-frontend #367): an arithmetic one is its value, a pointer
      -- one the pointer constant. `Initializers.constval` takes its
      -- `bool_val` in the empty memory: an integer-valued pointer is true
      -- or false, and an address is not a weakly valid pointer there, so
      -- the condition is undefined.
      match ← staticValue c with
      | .int 0 => staticValue b
      | .int _ => staticValue a
      | .addr .. => fail "initializer element is not a compile-time constant (condition is undefined)"
      | .float _ => fail "internal error: a floating condition in a static initialiser"
  | .labelAddr .. => labelsAsValues
  | _ => fail "initializer element is not a compile-time constant"

/-- The address of a static lvalue. -/
partial def staticAddress (e : AExpr) : M SVal := do
  match e.node with
  | .var (.global sym _) => return .addr (← globalName sym) 0
  | .stringLit _ =>
      let .Evar x _ ← convLV e | fail "internal error: string literal"
      return .addr ((← get).atomNames[(PArith.BinPos.Pos.to_nat x) - 1]!) 0
  | .member x comp idx =>
      let some c := (← get).program.composites[comp]? | fail "internal error: composite"
      let some m := c.members[idx]? | fail "internal error: member"
      match ← staticAddress x with
      | .addr s o => return .addr s (o + m.offset)
      | _ => fail "initializer element is not a compile-time constant"
  | .deref p _ => staticValue p
  | .conv .lvalue _ _ _ => unsupported "the value of a constant object in an initializer (not a compile-time constant for CompCert)"
  | _ => staticValue e
end

/-! ## The initialiser in C2C's shape -/

def isUnnamedBitfield (m : LeanCFrontend.Ast.Member) : Bool := m.name.isNone && m.bitField.isSome

/-- `Cutil.default_init`. -/
partial def defaultInit (t : QualType) : M SInit := do
  match t.ty with
  | .array .. => return .array []
  | .composite id =>
      let some c := (← get).program.composites[id]? | fail "internal error: composite"
      let named := (List.range c.members.size).filter fun i => !isUnnamedBitfield c.members[i]!
      if c.isUnion then
        match named with
        | i :: _ => return .union i (← defaultInit c.members[i]!.type)
        | [] => fail "internal error: union without members"
      else
        return .struct (← named.mapM fun i => defaultInit c.members[i]!.type)
  | .pointer _ => return .single (.int 0)
  | .float fk => return .single (.float (.zero (floatFormatOf fk)))
  | _ => return .single (.int 0)

/-- Whether a typed initialiser initialises nothing explicitly. -/
def StaticInit.isZero : StaticInit → Bool
  | .zero => true
  | _ => false

/-- The frontend's typed initialiser in C2C's shape. String literals are
met in C2C's order: it converts the elements of an initialiser last first
(`convertInit`). -/
partial def shapeInit (t : QualType) (i : StaticInit) : M SInit := do
  match i, t.ty with
  | .zero, _ => defaultInit t
  | .scalar e, _ => return .single (← staticValue e)
  | .string units, .array _ len =>
      let n := match len with | .fixed n => n | _ => units.size
      return .array ((List.range n).map fun k => .single (.int (if h : k < units.size then units[k] else 0)))
  | .array elems, .array elem _ =>
      -- Trailing elements without an initialiser are not listed.
      let listed := (elems.toList.reverse.dropWhile StaticInit.isZero).reverse
      let mut out : List SInit := []
      for x in listed.reverse do
        out := (← shapeInit elem x) :: out
      return .array out
  | .struct ms, .composite id =>
      let some c := (← get).program.composites[id]? | fail "internal error: composite"
      let mut out : List SInit := []
      for k in (List.range ms.size).reverse do
        if let some m := c.members[k]? then
          if !isUnnamedBitfield m then
            out := (← shapeInit m.type ms[k]!) :: out
      return .struct out
  | .union k x, .composite id =>
      let some c := (← get).program.composites[id]? | fail "internal error: composite"
      let some m := c.members[k]? | fail "internal error: member"
      return .union k (← shapeInit m.type x)
  | _, _ => fail "internal error: initializer does not follow its type"

/-! ## `transl_init` -/

structure IState where
  /-- Reversed. -/
  init : List Datum := []
  curr : Int := 0
  total : Int

def encodeInt (n : Nat) (v : Int) : List Int :=
  let u := v % (2 ^ (8 * n) : Int)
  (List.range n).map fun k => (u / (2 ^ (8 * k) : Int)) % 256

def addRevBytes (l : List Int) (il : List Datum) : List Datum :=
  l.foldl (fun acc b => .i8 b :: acc) il

def addZeros (n : Int) (il : List Datum) : List Datum :=
  (List.range n.toNat).foldl (fun acc _ => .i8 0 :: acc) il

def initErr {α : Type} (m : String) : M α := fail s!"initializer: {m}"

partial def normalize (il : List Datum) (depth : Int) : M (List Datum) := do
  if depth ≤ 0 then return il
  match il with
  | [] => initErr "normalize: empty list"
  | .i8 n :: il => return .i8 n :: (← normalize il (depth - 1))
  | .i16 n :: il => return addRevBytes (encodeInt 2 n) (← normalize il (depth - 2))
  | .i32 n :: il => return addRevBytes (encodeInt 4 n) (← normalize il (depth - 4))
  | .i64 n :: il => return addRevBytes (encodeInt 8 n) (← normalize il (depth - 8))
  | .float v :: il => return addRevBytes (encodeInt v.size v.toNat) (← normalize il (depth - v.size))
  | .addr .. :: _ => initErr "normalize: Init_addrof"
  | .space n :: il =>
      let n := max 0 n
      if n ≤ depth then return addZeros n (← normalize il (depth - n))
      else return addZeros depth (.space (n - depth) :: il)

partial def decompose (accu : List Int) (il : List Datum) (depth : Int) : M (List Int × List Datum) := do
  if depth ≤ 0 then return (accu, il)
  match il with
  | .i8 n :: il => decompose ((n % 256) :: accu) il (depth - 1)
  | _ => initErr "decompose: wrong shape"

def trisection (il : List Datum) (depth sz : Int) : M (List Int × List Int × List Datum) := do
  let il0 ← normalize il (depth + sz)
  let (b1, il1) ← decompose [] il0 depth
  let (b2, il2) ← decompose [] il1 sz
  return (b1, b2, il2)

def padTo (s : IState) (pos : Int) : IState :=
  if pos ≤ s.curr then s else { s with init := .space (pos - s.curr) :: s.init, curr := pos }

def storeData (s : IState) (pos : Int) (i : Datum) : M IState := do
  let sz := i.size
  unless 0 ≤ pos && pos + sz ≤ s.total do initErr "store out of bounds"
  if s.curr ≤ pos then
    return { s with init := i :: (if s.curr < pos then .space (pos - s.curr) :: s.init else s.init),
                    curr := pos + sz }
  else
    let s' := padTo s (pos + sz)
    let (b1, _, il2) ← trisection s'.init (s'.curr - (pos + sz)) sz
    return { s' with init := addRevBytes b1 (i :: il2) }

def carrierSize : intsize → Int
  | .I8 | .IBool => 1 | .I16 => 2 | .I32 => 4

def loadInt (s : IState) (pos : Int) (sz : intsize) : M Int := do
  let n := carrierSize sz
  unless 0 ≤ pos && pos + n ≤ s.total do initErr "load out of bounds"
  let s' := padTo s (pos + n)
  let (_, b2, _) ← trisection s'.init (s'.curr - (pos + n)) n
  return b2.foldr (fun b acc => b + acc * 256) 0

def storeInt (s : IState) (pos : Int) (sz : intsize) (n : Int) : M IState :=
  storeData s pos (match sz with | .I8 | .IBool => .i8 n | .I16 => .i16 n | .I32 => .i32 n)

/-- `transl_init_single`, on the frontend's values. -/
def initSingle (t : type) (v : SVal) : M Datum := do
  match v, t with
  | .int n, .Tint .I8 _ _ | .int n, .Tint .IBool _ _ => return .i8 n
  | .int n, .Tint .I16 _ _ => return .i16 n
  | .int n, .Tint .I32 _ _ => return .i32 n
  | .int n, .Tlong .. | .int n, .Tpointer .. => return .i64 n
  | .float v, _ => if let some why := unrepresentable? v then initErr why else
      match t with
      | .Tfloat sz _ => if floatSizeOf v == some sz then return .float v else initErr "type mismatch in initializer"
      | _ => initErr "type mismatch in initializer"
  | .addr s o, .Tlong .. | .addr s o, .Tpointer .. => return .addr s o
  | _, _ => initErr "type mismatch in initializer"

def bitfieldInsert (pos width : Int) (c n : Int) : Int :=
  let mask : Int := ((2 ^ width.toNat - 1 : Nat) : Int) * (2 ^ pos.toNat : Nat)
  let c := c % (2 ^ 32 : Int)
  let field := (n * (2 ^ pos.toNat : Nat)) % (2 ^ 32 : Int)
  (c - Int.ofNat (c.toNat &&& mask.toNat)) + Int.ofNat (field.toNat &&& mask.toNat)

def initBitfield (s : IState) (sz : intsize) (p w : Int) (i : SInit) (pos : Int) : M IState := do
  match i with
  | .single (.int n) =>
      let c ← loadInt s pos sz
      storeInt s pos sz (bitfieldInsert p w c n)
  | .single _ => initErr "type mismatch in bitfield initializer"
  | _ => initErr "bitfield initialized by composite initializer"

def memberNotInitialized : member → Bool
  | .Member_plain .. => false
  | .Member_bitfield _ _ _ _ w p => p || intOfZ w ≤ 0

mutual
partial def initRec (s : IState) (t : type) (i : SInit) (pos : Int) : M IState := do
  let ce := (← get).compEnv
  match i, t with
  | .single v, _ => storeData s pos (← initSingle t v)
  | .array il, .Tarray elt n _ =>
      unless (il.length : Int) ≤ max 0 (intOfZ n) do initErr "too many elements in array initializer"
      let sz := intOfZ (sizeof ce elt)
      let mut s := s
      let mut p := pos
      for x in il do
        s ← initRec s elt x p
        p := p + sz
      return s
  | .struct il, .Tstruct id _ =>
      let some co := Lib.Maps.PTree.get id ce | initErr "undefined struct"
      initStruct s co.co_members il pos 0
  | .union k x, .Tunion id _ =>
      let some co := Lib.Maps.PTree.get id ce | initErr "undefined union"
      let ms : List member := co.co_members
      let some m := ms[k]? | initErr "union member"
      match union_field_offset ce (name_member m) ms with
      | .OK (delta, .Full) => initRec s (type_member m) x (pos + intOfZ delta)
      | .OK (delta, .Bits sz _ p w) => initBitfield s sz (intOfZ p) (intOfZ w) x (pos + intOfZ delta)
      | .Error _ => initErr "union member"
  | _, _ => initErr "wrong type for compound initializer"

partial def initStruct (s : IState) (ms : List member) (il : List SInit) (base : Int) (bitpos : Int) :
    M IState := do
  match il with
  | [] => return s
  | i1 :: il' =>
      let ce := (← get).compEnv
      let rec skip (ms : List member) (bitpos : Int) : M IState := do
        match ms with
        | [] => initErr "too many elements in struct initializer"
        | m :: ms' =>
            if memberNotInitialized m then skip ms' (intOfZ (next_field ce (zInt bitpos) m))
            else
              let s1 ← match layout_field ce (zInt bitpos) m with
                | .OK (delta, .Full) => initRec s (type_member m) i1 (base + intOfZ delta)
                | .OK (delta, .Bits sz _ p w) => initBitfield s sz (intOfZ p) (intOfZ w) i1 (base + intOfZ delta)
                | .Error _ => initErr "struct member"
              initStruct s1 ms' il' base (intOfZ (next_field ce (zInt bitpos) m))
      skip ms bitpos
end

def Datum.toInitData : Datum → M Common.AST.init_data
  | .i8 n => return .Init_int8 (mkInt n)
  | .i16 n => return .Init_int16 (mkInt n)
  | .i32 n => return .Init_int32 (mkInt n)
  | .i64 n => return .Init_int64 (mkLong n)
  | .float v => match floatInitData v with
    | some d => return d
    | none => initErr "internal error: floating datum of a format CompCert does not have"
  | .space n => return .Init_space (zInt n)
  | .addr s o => return .Init_addrof (← intern s) (mkPtrofs o)

/-- `Initializers.transl_init`. -/
def translInit (t : type) (i : SInit) : M (List Common.AST.init_data) := do
  let total := intOfZ (sizeof (← get).compEnv t)
  let s ← initRec { total } t i 0
  unless s.curr ≤ s.total do initErr "initializer overflows its object"
  let s := padTo s s.total
  s.init.reverse.mapM Datum.toInitData

end CompCert4Lean.Import
