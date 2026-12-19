import CFrontend

/-!
# The C frontend's API, in one place

Every call into lean-c-frontend (`CFrontend`) is in this file: building the
preprocessing environment, preprocessing, parsing, elaborating and checking.
The rest of `CompCert4Lean.Import` sees only `CFrontend.Ast` and
`CFrontend.Syntax` values.

The environment is explicit (`CFrontend.Env`, lean-c-frontend #38): the
x86-64 glibc target, the search list the driver gives (CompCert's `-stdlib`
and `-I` directories, then the frontend's own headers, then the system
directories of the C compiler CompCert preprocesses with), the dialect, the
profile and the macros. Nothing probes a host compiler. Headers are read
from the disk as the preprocessor asks for them (`InternalCpp.runEnvIO`, as
`elaborateIO` does).

The preprocessed text then goes through the frontend's own
`elaboratePreprocessed` (lexer, parser, elaborator, checker), once. The
translator reads everything from the elaborated AST.

The profile rejects every feature class that CompCert does not support
(lean-c-frontend #40, #102), so the translator never sees them.

**The interface.** The translator reads the Lean `Ast.Program`, not its
JSON encoding, so the AST's version 1 stability (lean-c-frontend #39,
`docs/AST.md`, *Versioning*), a promise about the JSON, does not cover it;
the frontend announces every change to its public Lean types in
`STATUS.md`, *Notes for consumers*, before it lands (`docs/INTERFACE.md`,
*Versioning*), and the pin moves only after reading them. Besides the
documented `Env` (`Env.forTarget`, the fields, `Profile`), this file calls
three functions that `docs/INTERFACE.md`, *The Lean API*, does not list:
`InternalCpp.runEnvIO`, `InternalCpp.dateAndTime` and
`elaboratePreprocessed` (with `Env.toOptions` and `displayName`). They are
exactly the body of the documented `elaborateIO`, which takes the main file
as a `String`: several sources of the corpus (`spass`) are not UTF-8, and
CompCert reads them as bytes, so the bytes are given to the preprocessor
directly.
-/

namespace CompCert4Lean.Import

open CFrontend

/-- What the driver asks the frontend for. -/
structure FrontendRequest where
  /-- The C source file. -/
  file : String
  /-- User include directories (`-stdlib`'s `include`, then `-I`), in order. -/
  includeDirs : Array String := #[]
  /-- System include directories, searched after the frontend's own headers. -/
  systemDirs : Array String := #[]
  /-- `-D` and `-U`, in order: `("D", "NAME=VALUE")` or `("U", "NAME")`. -/
  macros : Array (String × String) := #[]
  /-- `c99`, `c11` or `c18`, as for the OCaml frontend. -/
  standard : String := "c99"
  /-- Whether `-funstructured-switch` is in effect. -/
  unstructuredSwitch : Bool := false
  /-- Declarations read before the file, under a `#line` that restores the
  file's own positions. -/
  prelude : String := ""
  /-- The embedder builtins (`Env.builtins`). -/
  builtins : Array Ast.BuiltinDecl := #[]
  /-- Whether `-flongdouble` is in effect: `long double` is then `double`,
  otherwise the profile rejects it (`profileFor`). -/
  longDouble : Bool := false

/-- An elaborated translation unit. -/
structure Elaborated where
  program : Ast.Program
  warnings : Array Diagnostic

/-- The dialect for a CompCert `-std=` value: GNU, as CompCert's parser
accepts GNU syntax (`asm`, attributes, stray `;`) and the C11 keywords
whatever the standard. The driver adds the macros of the strict dialect
(`Main.compcertMacros`), as CompCert runs its preprocessor in it. -/
def dialectFor : String → Option Dialect
  | "c99" => some ⟨.c99, true⟩
  | "c11" => some ⟨.c11, true⟩
  | "c18" => some ⟨.c17, true⟩
  | _ => none

/-- The features CompCert does not support, rejected by the frontend
itself. Unstructured `switch` is rejected unless `-funstructured-switch`
asks for CompCert's normalisation, which the translator does not have, so
it is rejected then too.

`long double` is rejected unless `-flongdouble` makes it `double`
(`Clflags.option_flongdouble`, `C2C.convertFkind`). The class rejects it
written anywhere outside the system headers, and every `long double` value:
CompCert rejects it only where C2C meets the type, after Elab has folded
the constant expressions (array bounds, `case` labels, enumerators) and
Cleanup has removed unused declarations and typedefs, so these, which
CompCert accepts, are rejected here (`tests/long-double/cases.c`).

The four classes of lean-c-frontend #102 are GNU C that CompCert rejects
(`tests/inline-asm/rejected.c`, `tests/reject-classes/cases.c`):
- `asm-label`: CompCert's parser has no `asm` label on a declaration. The
  class does not reject the labels of declarations in system headers;
  glibc's are behind `__GNUC__`, which the driver undefines
  (`Main.compcertMacros`), as CompCert's preprocessor does. Should a
  header's labels make several names share a symbol, the translator
  rejects the program (`Program.checkSharedNames`, lean-c-frontend #184).
- `register-variable`: an explicit register variable has an `asm` label, a
  syntax error for CompCert too.
- `nonscalar-cast`: Elab casts only to `void` or a scalar type; GCC's cast
  of a structure or union to its own type is an error for it.
- `bit-field-type`: `sizeof`, `_Alignof`, `typeof`, `__auto_type` and
  `_Generic` of a bit-field value whose GCC type (that of the field's
  width) is not the declared one, which is the type CompCert gives it.

Two classes of lean-c-frontend #114 likewise (`tests/gcc-extensions/cases.c`):
- `mode`: CompCert ignores GCC's `mode` attribute (`unknown attribute`), so
  a declaration has its declared type. The class rejects a `mode` that
  changes that type, which the frontend would otherwise apply as GCC does.
  A `mode` that gives the declared type (`mode(SI)` on `int`, `mode(DF)` on
  `double`) is kept: the AST then has the declared type, as CompCert, and
  the Csyntax is equal. Modes in system headers are not rejected; glibc's
  (`register_t`'s `mode(word)`, `_Float16`, `__cfloat128`) are behind
  `__GNUC__` or GCC-version tests, which fail without `__GNUC__`.
- `libc-builtin`: Elab has none of GCC's libc builtins
  (`__builtin_memset`, `__builtin_strlen`, ...) and rejects each use
  (`use of unknown builtin`); the class makes them unknown to the frontend
  too. `__has_builtin` is then 0 for them, where CompCert's preprocessor,
  GCC's, says 1.

The third, `machine-constraint`, is not used: CompCert's `ExtendedAsm`
reads a constraint by the letters `r`, `m`, `i` and `n` alone, and rejects
one with none of them (`"N"`, `"d"`), while the class rejects every
constraint with a machine letter, `"Nr"` and `"rd"` among them, which
CompCert reads as `r`. The translator applies `ExtendedAsm`'s rules to the
constraint as written (`Asm.lean`), which agrees with CompCert on every
constraint the frontend accepts (`tests/inline-asm/rejected.c`). -/
def profileFor (req : FrontendRequest) : Profile :=
  Profile.ofList ((if req.unstructuredSwitch then [] else [.unstructuredSwitch]) ++
    [.stmtExpr, .vla, .atomics, .threadLocal, .complex, .int128] ++
    (if req.longDouble then [] else [.longDouble]) ++ [.bitInt, .memcpyNonConstant] ++
    [.asmLabel, .registerVariable, .nonscalarCast, .bitFieldType] ++
    [.modeAttr, .libcBuiltin])

def macroOption : String × String → Option MacroOption
  | ("D", arg) => some (.define arg)
  | ("U", name) => some (.undef name)
  | _ => none

def renderDiagnostics (ds : Array Diagnostic) : String :=
  String.intercalate "\n" (ds.toList.map Diagnostic.render)

/-- The frontend's environment for a request.

- `permissive` (`-fpermissive`): CompCert's Elab only warns about what it
  makes warnings (implicit `int`, implicit function declarations,
  integer/pointer conversions without a cast, incompatible pointer
  assignments, a character array initialised from a longer string, which
  it truncates, and an escape sequence out of range for a character
  constant, whose low byte it keeps), and so does the frontend then. The
  frontend's AST has the `pointerToInt` conversion of an integer from a
  pointer without a cast; it is implicit, and the translator, as C2C, leaves
  it to the assignment, initialisation, return or call. The frontend also
  accepts out-of-range escapes in string literals and multi-character
  constants, which CompCert rejects. CompCert has no option
  that makes them errors, other than `-Werror`, which the driver does not
  pass here.
- No `annex-f` profile class: CompCert's preprocessor (GCC's, with glibc's
  `stdc-predef.h`) defines `__STDC_IEC_559__` 1 and `__GCC_IEC_559` 2, as
  the frontend does without the class.
- The `STDC FENV_ACCESS` pragma, which CompCert ignores (its "unknown
  pragma" warning is off by default): the frontend accepts it where C11
  7.6.1 allows it and flags the floating-point operations in its scope
  (`fenvAccess`), and the translator ignores the flags. A misplaced or
  malformed one, and `FENV_ROUND` other than to nearest, are errors for
  the frontend; there is no option.
- The target is `x86_64-linux-ldbl64` (GCC's `-mlong-double-64`), with or
  without `-flongdouble`: CompCert's x86-64 configuration
  (`Machine.x86_64`) gives `long double` the size and alignment of
  `double`, 8 and 8, in both cases, and the values are binary64 when
  `-flongdouble` accepts them. Its predefined macros differ from those of
  CompCert's preprocessor, GCC's for an x87 `long double`:
  `__SIZEOF_LONG_DOUBLE__` is 8 (16 for CompCert), the `__LDBL_*__`
  macros are binary64's and `__LONG_DOUBLE_64__` is defined. `<float.h>`
  is CompCert's own (`-stdlib`), binary64 in both. -/
def envFor (req : FrontendRequest) : IO (Except String Env) := do
  let some dialect := dialectFor req.standard
    | return .error s!"unsupported C standard {req.standard}"
  let (date, time) ← InternalCpp.dateAndTime
  return .ok { Env.forTarget Target.x86_64_linux_ldbl64 req.systemDirs req.includeDirs with
    dialect, profile := profileFor req, macros := req.macros.filterMap macroOption, date, time,
    builtins := req.builtins, permissive := true }

/-- Preprocess, parse, elaborate and check the request's file. -/
def elaborate (req : FrontendRequest) : IO (Except String Elaborated) := do
  let env ← match ← envFor req with
    | .error e => return .error e
    | .ok env => pure env
  let body ← IO.FS.readBinFile req.file
  let source := if req.prelude.isEmpty then body else
    (req.prelude ++ s!"#line 1 \"{req.file}\"\n").toUTF8 ++ body
  let r ← InternalCpp.runEnvIO env req.file (some source) (track := true)
  if !r.ok then return .error (renderDiagnostics r.diagnostics)
  let options := env.toOptions
  let name := displayName req.file
  match elaboratePreprocessed options name r.text r.provenance r.diagnostics with
  | .error ds => return .error (renderDiagnostics ds)
  | .ok e => return .ok { program := e.program, warnings := e.diagnostics }

end CompCert4Lean.Import
