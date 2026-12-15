import CompCert4Lean.Import.Monad

/-!
# CompCert's builtin functions

The builtin functions CompCert's frontend declares in every translation unit
(`cfrontend/C2C.ml`, `builtins_generic`, and `x86/CBuiltins.ml`), with their
CompCert C types. The OCaml frontend prepends a declaration of each of them
to every program (`Env.initial_declarations`), whether it is used or not,
and so does the translator.

The C frontend knows some of these names itself (the `va_*` builtins,
`__builtin_bswap16/32/64`, `clz`, `ctz`, `fabs`, `sqrt`, `unreachable`,
`expect`). `__builtin_sel` and the variadic `__builtin_annot` and
`__builtin_ais_annot` are declared to it as embedder builtins
(`embedderBuiltins`). The others are declared to it by a prelude,
`preludeText`, so that a call of one of them is an ordinary call that the
translator then recognises by name.
-/

namespace CompCert4Lean.Import

open Cfrontend.Ctypes

structure BuiltinSig where
  name : String
  res : type
  args : List type
  vararg : Bool := false
  /-- The C prototype the prelude gives, if the C frontend does not know
  the builtin. -/
  prelude : Option String := none

private def tUInt : type := .Tint .I32 .Unsigned noattr
private def tInt : type := .Tint .I32 .Signed noattr
private def tUShort : type := .Tint .I16 .Unsigned noattr
private def tULong : type := .Tlong .Unsigned noattr
private def tLong : type := .Tlong .Signed noattr
private def tDouble : type := .Tfloat .F64 noattr
private def tFloat : type := .Tfloat .F32 noattr
private def tVoidPtr : type := .Tpointer .Tvoid noattr
private def tCharPtr : type := .Tpointer (.Tint .I8 .Signed noattr) noattr
private def tBool : type := .Tint .IBool .Unsigned noattr
private def tUShortPtr : type := .Tpointer tUShort noattr
private def tUIntPtr : type := .Tpointer tUInt noattr

/-- The builtins in C2C's order: `builtins_generic`, then the x86 ones. -/
def compcertBuiltins : List BuiltinSig := [
  -- Variadic: an embedder builtin (`embedderBuiltins`).
  { name := "__builtin_ais_annot", res := .Tvoid, args := [tCharPtr], vararg := true },
  { name := "__builtin_bswap64", res := tULong, args := [tULong] },
  { name := "__builtin_bswap", res := tUInt, args := [tUInt],
    prelude := "unsigned int __builtin_bswap(unsigned int);" },
  { name := "__builtin_bswap32", res := tUInt, args := [tUInt] },
  { name := "__builtin_bswap16", res := tUShort, args := [tUShort] },
  { name := "__builtin_clz", res := tInt, args := [tUInt] },
  { name := "__builtin_clzl", res := tInt, args := [tULong] },
  { name := "__builtin_clzll", res := tInt, args := [tULong] },
  { name := "__builtin_ctz", res := tInt, args := [tUInt] },
  { name := "__builtin_ctzl", res := tInt, args := [tULong] },
  { name := "__builtin_ctzll", res := tInt, args := [tULong] },
  { name := "__builtin_fabs", res := tDouble, args := [tDouble] },
  { name := "__builtin_fabsf", res := tFloat, args := [tFloat],
    prelude := "float __builtin_fabsf(float);" },
  { name := "__builtin_fsqrt", res := tDouble, args := [tDouble],
    prelude := "double __builtin_fsqrt(double);" },
  { name := "__builtin_sqrt", res := tDouble, args := [tDouble] },
  { name := "__builtin_memcpy_aligned", res := .Tvoid, args := [tVoidPtr, tVoidPtr, tULong, tULong],
    prelude := "void __builtin_memcpy_aligned(void *, const void *, unsigned long, unsigned long);" },
  -- Type-generic: an embedder builtin (`embedderBuiltins`).
  { name := "__builtin_sel", res := .Tvoid, args := [tBool], vararg := true },
  -- Variadic: an embedder builtin (`embedderBuiltins`).
  { name := "__builtin_annot", res := .Tvoid, args := [tCharPtr], vararg := true },
  { name := "__builtin_annot_intval", res := tInt, args := [tCharPtr, tInt],
    prelude := "int __builtin_annot_intval(const char *, int);" },
  { name := "__builtin_membar", res := .Tvoid, args := [],
    prelude := "void __builtin_membar(void);" },
  { name := "__builtin_va_start", res := .Tvoid, args := [tVoidPtr] },
  { name := "__builtin_va_arg", res := .Tvoid, args := [tVoidPtr, tUInt] },
  { name := "__builtin_va_copy", res := .Tvoid, args := [tVoidPtr, tVoidPtr] },
  { name := "__builtin_va_end", res := .Tvoid, args := [tVoidPtr] },
  { name := "__builtin_unreachable", res := .Tvoid, args := [] },
  { name := "__builtin_expect", res := tLong, args := [tLong, tLong] },
  { name := "__builtin_fmax", res := tDouble, args := [tDouble, tDouble],
    prelude := "double __builtin_fmax(double, double);" },
  { name := "__builtin_fmin", res := tDouble, args := [tDouble, tDouble],
    prelude := "double __builtin_fmin(double, double);" },
  { name := "__builtin_fmadd", res := tDouble, args := [tDouble, tDouble, tDouble],
    prelude := "double __builtin_fmadd(double, double, double);" },
  { name := "__builtin_fmsub", res := tDouble, args := [tDouble, tDouble, tDouble],
    prelude := "double __builtin_fmsub(double, double, double);" },
  { name := "__builtin_fnmadd", res := tDouble, args := [tDouble, tDouble, tDouble],
    prelude := "double __builtin_fnmadd(double, double, double);" },
  { name := "__builtin_fnmsub", res := tDouble, args := [tDouble, tDouble, tDouble],
    prelude := "double __builtin_fnmsub(double, double, double);" },
  { name := "__builtin_read16_reversed", res := tUShort, args := [tUShortPtr],
    prelude := "unsigned short __builtin_read16_reversed(const unsigned short *);" },
  { name := "__builtin_read32_reversed", res := tUInt, args := [tUIntPtr],
    prelude := "unsigned int __builtin_read32_reversed(const unsigned int *);" },
  { name := "__builtin_write16_reversed", res := .Tvoid, args := [tUShortPtr, tUShort],
    prelude := "void __builtin_write16_reversed(unsigned short *, unsigned short);" },
  { name := "__builtin_write32_reversed", res := .Tvoid, args := [tUIntPtr, tUInt],
    prelude := "void __builtin_write32_reversed(unsigned int *, unsigned int);" }]

def builtinCallconv (b : BuiltinSig) : Common.AST.calling_convention :=
  { cc_vararg := if b.vararg then some (zOfNat b.args.length) else none,
    cc_unproto := false, cc_structret := false }

def builtinType (b : BuiltinSig) : type := .Tfunction b.args b.res (builtinCallconv b)

def findBuiltin (name : String) : Option BuiltinSig :=
  compcertBuiltins.find? (·.name == name)

/-- An embedder builtin's type for a type of a libc builtin's prototype
(`void`, `int`, `size_t` and pointers to `void` and `char`). -/
partial def libcBuiltinType? : CFrontend.Ast.QualType → Option CFrontend.Ast.BuiltinType
  | .mk .void _ _ => some .void
  | .mk (.int k) _ _ => some (.int k)
  | .mk (.pointer p@(.mk _ q _)) _ _ => (libcBuiltinType? p).map (.pointer · { const := q.const })
  | _ => none

/-- GCC's libc string and memory builtins (`__builtin_memset`,
`__builtin_strlen`, ...: `CFrontend.Ast.libcBuiltinNames`), which the
frontend makes calls of the libc functions. CompCert does not have them:
Elab rejects each use (`use of unknown builtin`). Declared as embedder
builtins, which take precedence over the frontend's own, a use is a
`builtin .embedder` node that the translator rejects with Elab's
diagnostic (`Expr.convBuiltin`). The further arguments are not checked,
as Elab does not check them before its error; the result has the libc
function's type, so that the call's context elaborates. -/
def libcBuiltins : Array CFrontend.Ast.BuiltinDecl :=
  CFrontend.Ast.libcBuiltinNames.toArray.filterMap fun f => do
    let .mk ret _ _ _ ← CFrontend.Ast.libcBuiltinType .ulong f
    let t ← libcBuiltinType? ret
    return { name := "__builtin_" ++ f, params := #[], result := .typed t, variadic := true }

/-- The CompCert builtins declared to the frontend as embedder builtins
(`Env.builtins`): `__builtin_sel(c, a, b)`, of the common type of `a` and
`b` (`Elab`'s typing of it), and the annotations `void
__builtin_annot(const char *, ...)` and `void __builtin_ais_annot(const
char *, ...)`, whose further arguments get the default argument
promotions, as for C2C's prototype of them. Also GCC's libc builtins,
which CompCert rejects (`libcBuiltins`). -/
def embedderBuiltins : Array CFrontend.Ast.BuiltinDecl :=
  let annot (name : String) : CFrontend.Ast.BuiltinDecl :=
    { name, params := #[.typed (.pointer (.int .char) { const := true })], result := .typed .void,
      variadic := true }
  #[{ name := "__builtin_sel", params := #[.scalar, .common, .common], result := .common },
    annot "__builtin_annot", annot "__builtin_ais_annot"] ++ libcBuiltins

/-- Declarations of the builtins the C frontend does not know. -/
def preludeText : String :=
  String.intercalate "\n" (compcertBuiltins.filterMap (·.prelude)) ++ "\n"

/-- The `__compcert_*` runtime helpers C2C declares (`helper_functions`),
in its order. -/
def runtimeHelpers : List (String × type × List type) := [
  ("__compcert_va_int32", tUInt, [tVoidPtr]),
  ("__compcert_va_int64", tULong, [tVoidPtr]),
  ("__compcert_va_float64", tDouble, [tVoidPtr]),
  ("__compcert_va_composite", tVoidPtr, [tVoidPtr, tULong]),
  ("__compcert_i64_dtos", tLong, [tDouble]),
  ("__compcert_i64_dtou", tULong, [tDouble]),
  ("__compcert_i64_stod", tDouble, [tLong]),
  ("__compcert_i64_utod", tDouble, [tULong]),
  ("__compcert_i64_stof", tFloat, [tLong]),
  ("__compcert_i64_utof", tFloat, [tULong]),
  ("__compcert_i64_sdiv", tLong, [tLong, tLong]),
  ("__compcert_i64_udiv", tULong, [tULong, tULong]),
  ("__compcert_i64_smod", tLong, [tLong, tLong]),
  ("__compcert_i64_umod", tULong, [tULong, tULong]),
  ("__compcert_i64_shl", tLong, [tLong, tInt]),
  ("__compcert_i64_shr", tULong, [tULong, tInt]),
  ("__compcert_i64_sar", tLong, [tLong, tInt]),
  ("__compcert_i64_smulh", tLong, [tLong, tLong]),
  ("__compcert_i64_umulh", tULong, [tULong, tULong])]

end CompCert4Lean.Import
