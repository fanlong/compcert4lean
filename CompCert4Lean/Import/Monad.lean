import CompCert4Lean.Cfrontend.Csyntax
import CompCert4Lean.Import.Api
import CompCert4Lean.Import.Casts

/-!
# The translator's state

Identifiers are interned by name, as CompCert's `intern_string` does: one
positive identifier per distinct string, numbered from 1 in order of first
use. Equal names are equal identifiers, so locals of different functions
share identifiers, as in the OCaml frontend.
-/

namespace CompCert4Lean.Import

open Foundation.Numbers.Rocq.Coq
open Cfrontend.Ctypes

abbrev Ident := Common.AST.ident

instance : Inhabited type := ⟨.Tvoid⟩

/-- A string literal object, numbered in order of first use. -/
structure StringLit where
  /-- The CompCert name, `__stringlit_N`. -/
  name : String
  /-- The element kind and the code units, including the terminating null. -/
  elem : CFrontend.IntKind
  units : Array Nat
  deriving Inhabited

structure LocalInfo where
  name : String
  type : type
  /-- The `_Alignas` attribute (a log2) of an explicit alignment
  (`Types.explicitAlignas`), which the references to it carry. -/
  alignas : Option Nat := none
  deriving Inhabited

/-- CompCert's language options (`-fstruct-passing`, ...). -/
structure Flags where
  structPassing : Bool := false
  varargCalls : Bool := true
  unprototyped : Bool := true
  packedStructs : Bool := false
  inlineAsm : Bool := false
  longDouble : Bool := false
  deriving Inhabited

structure St where
  flags : Flags := {}
  atoms : Std.HashMap String Nat := {}
  atomNames : Array String := #[]
  /-- The composite environment, once the composites are translated. -/
  compEnv : composite_env := Lib.Maps.PTree.empty _
  /-- CompCert's name for each composite of the frontend's table. -/
  compositeNames : Array String := #[]
  /-- The string literals of the frontend (by symbol) that are used. -/
  strings : Std.HashMap String StringLit := {}
  stringOrder : Array String := #[]
  /-- Locals of the current function: frontend name ↦ CompCert name, type. -/
  locals : Std.HashMap String LocalInfo := {}
  /-- Extra locals the translation introduces: struct-return temporaries
  (placeholder name, type), in the order the translator makes them. -/
  temps : Array (String × type) := #[]
  /-- Block-scope compound literals' locals, in the order they are met. -/
  compounds : Array (String × type) := #[]
  /-- CompCert's name for each global symbol of the frontend. -/
  globalNames : Std.HashMap String String := {}
  /-- The `_Alignas` attribute (a log2) of the globals with an explicit
  alignment, by symbol (`Types.explicitAlignas`). -/
  globalAlignas : Std.HashMap String Nat := {}
  /-- CompCert's member names, per composite of the frontend's table. -/
  memberNames : Std.HashMap Nat (Array String) := {}
  /-- The offsets of `for` loops' initialising expressions. -/
  forInits : Std.HashSet Nat := {}
  /-- The offsets of the source's unary `*` operators (`Facts.derefs`). -/
  derefs : Std.HashSet Nat := {}
  /-- The struct-return temporaries of the current function: call offset ↦
  CompCert name. -/
  tempNames : Std.HashMap Nat String := {}
  /-- Global symbols referenced by the code (for dead-declaration removal). -/
  referenced : Std.HashSet String := {}
  /-- Explicit casts recovered from the parse tree: operand offset ↦ count (`Casts.lean`). -/
  castOperands : CastTable := {}
  /-- Symbols whose functions are referenced with a type that the translator
  needs to declare (helpers such as `memcpy`). -/
  needed : Std.HashMap String type := {}
  /-- The return type of the current function, after struct-return lowering. -/
  structReturn : Option type := none
  /-- The offsets of the uses of `__func__`. -/
  funcUses : Std.HashSet Nat := {}
  /-- CompCert's name and type of the current function's `__func__`. -/
  funcGlobal : Option (String × type) := none
  /-- The body of the function being translated. -/
  currentBody : Option CFrontend.Ast.FunctionBody := none
  /-- The frontend program. -/
  program : CFrontend.Ast.Program := default
  /-- The function definitions, by symbol: the offset of the definition
  and its type with the parameters of the definition. -/
  definedTypes : Std.HashMap String (Nat × CFrontend.Ast.QualType) := {}
  /-- The compound literals met since the innermost `Unblock.expand_expr`
  boundary: offset, local and initialiser. -/
  compoundPending : Array (Nat × String × Array CFrontend.Ast.InitStep) := #[]
  /-- The labels SwitchNorm has generated (`SwitchNorm.new_label`). -/
  switchLabels : Nat := 0

abbrev M := StateT St (Except String)

def fail {α : Type} (msg : String) : M α := throw msg

/-- The error for a `long double` type. Without `-flongdouble` it is C2C's
(`convertFkind`). With it, CompCert makes `long double` a `double`, which
the frontend cannot do: its `long double` has x86-64's 16-byte layout,
which `sizeof`, structure layouts and the folded constants already use. -/
def longDoubleError (flongdouble : Bool) : String :=
  if flongdouble then
    "unsupported feature: 'long double' with the Lean C frontend (-flongdouble makes it 'double' for CompCert, while the frontend lays it out as x86-64's 16-byte 'long double')"
  else "unsupported feature: 'long double' type"

/-- A construct that the frontend's profile rejects (`Api.profileFor`), so
that the elaborated program never has it. -/
def excluded {α : Type} (what : String) : M α :=
  fail s!"internal error: {what} in the elaborated program, which the elaboration profile excludes"

def intern (name : String) : M Ident := do
  let s ← get
  match s.atoms.get? name with
  | some n => return PArith.BinPos.Pos.of_nat n
  | none =>
      let n := s.atomNames.size + 1
      set { s with atoms := s.atoms.insert name n, atomNames := s.atomNames.push name }
      return PArith.BinPos.Pos.of_nat n

def zOfNat (n : Nat) : Z := zOfInt (Int.ofNat n)
def zInt (n : Int) : Z := zOfInt n
def natOfZ (z : Z) : Nat := (intOfZ z).toNat

def mkInt (n : Int) : Lib.Integers.int := Lib.Integers.Int.repr (zInt n)
def mkLong (n : Int) : Lib.Integers.int64 := Lib.Integers.Int64.repr (zInt n)
def mkPtrofs (n : Int) : Lib.Integers.ptrofs := Lib.Integers.Ptrofs.repr (zInt n)

/-- A Rocq string (bytes) from a Lean string. -/
def rocqString (value : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  value.toUTF8.toList.foldr .String .EmptyString

def resOk {α : Type} (what : String) : Common.Errors.res α → M α
  | .OK a => pure a
  | .Error _ => fail s!"internal error: {what}"

def sizeofT (t : type) : M Int := do return intOfZ (sizeof (← get).compEnv t)
def alignofT (t : type) : M Int := do return intOfZ (alignof (← get).compEnv t)

end CompCert4Lean.Import
