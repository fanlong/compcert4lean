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
`elaboratePreprocessed` (lexer, parser, elaborator, checker). The
translator also reads the tokens and the parse tree (`Casts.lean`), so
they are lexed and parsed once more here: the pure `CFrontend.elaborate`
returns only the program. When the AST carries what the translator now
reads from the parse tree (lean-c-frontend #44, #46, #47), this becomes a
single call of `CFrontend.elaborateIO`.

The profile rejects every feature class that CompCert does not support
(lean-c-frontend #40), so the translator never sees them.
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
  /-- Identifiers rejected before elaboration, with the reason. -/
  rejectedNames : List (String × String) := []
  /-- The error for `long double` written outside system headers, if any
  (`Main.longDoubleError`). -/
  longDoubleError : Option String := none

/-- An elaborated translation unit with its parse tree. -/
structure Elaborated where
  program : Ast.Program
  tree : Syntax.TranslationUnit
  /-- The tokens the tree was parsed from. -/
  tokens : Array Syntax.Token
  warnings : Array Diagnostic

/-- The dialect for a CompCert `-std=` value: GNU, as CompCert's parser
accepts GNU syntax (`asm`, attributes, stray `;`) whatever the standard.
The frontend has no C99 dialect; C11 is the nearest, and differs from C99
only in features that C99 programs do not use (and in `__STDC_VERSION__`).
The driver adds the macros of the strict dialect (`Main.compcertMacros`).
WORKAROUND for kim-em/lean-c-frontend#45 (a C99 dialect): map `c99` to it
once it exists. -/
def dialectFor : String → Option Dialect
  | "c99" | "c11" => some ⟨.c11, true⟩
  | "c18" => some ⟨.c17, true⟩
  | _ => none

/-- The features CompCert does not support, rejected by the frontend
itself. Unstructured `switch` is rejected unless `-funstructured-switch`
asks for CompCert's normalisation, which the translator does not have, so
it is rejected then too. -/
def profileFor (req : FrontendRequest) : Profile :=
  Profile.ofList ((if req.unstructuredSwitch then [] else [.unstructuredSwitch]) ++
    [.stmtExpr, .vla, .atomics, .threadLocal, .complex, .int128, .longDouble, .bitInt,
     .memcpyNonConstant])

def macroOption : String × String → Option MacroOption
  | ("D", arg) => some (.define arg)
  | ("U", name) => some (.undef name)
  | _ => none

def renderDiagnostics (ds : Array Diagnostic) : String :=
  String.intercalate "\n" (ds.toList.map Diagnostic.render)

/-- The first `long double` type specifier outside system headers: a run of
keywords with both `long` and `double` (C11 6.7.2p2 allows any order and
qualifiers in between). The elaborated program keeps no trace of a
`long double` in a `sizeof` or `_Alignof` operand (lean-c-frontend #44),
so it is found in the tokens.
WORKAROUND for kim-em/lean-c-frontend#44 (sizeof operand types). -/
def longDoubleAt? (toks : Array Syntax.Token) : Option Syntax.Token := Id.run do
  let mut hasLong := false
  let mut hasDouble := false
  for t in toks do
    match t.kind with
    | .kw k =>
        if k == .long then hasLong := true
        if k == .double then hasDouble := true
        if hasLong && hasDouble && !t.sysHeader then return some t
    | _ => hasLong := false; hasDouble := false
  return none

/-- The frontend's environment for a request. -/
def envFor (req : FrontendRequest) : IO (Except String Env) := do
  let some dialect := dialectFor req.standard
    | return .error s!"unsupported C standard {req.standard}"
  let (date, time) ← InternalCpp.dateAndTime
  return .ok { Env.x86_64LinuxGlibc req.systemDirs req.includeDirs with
    dialect, profile := profileFor req, macros := req.macros.filterMap macroOption, date, time }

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
  let (toks, _, _) := lexPreprocessed options.dialect name r.text r.provenance
  for t in toks do
    -- WORKAROUND for kim-em/lean-c-frontend#46 (type-generic embedder
    -- builtins): delete `rejectedNames` once `__builtin_sel` can be declared.
    if let .ident n := t.kind then
      if let some why := req.rejectedNames.lookup n then
        return .error s!"{t.pos.file}:{t.pos.line}:{t.pos.col}: error: {why}"
  if let some why := req.longDoubleError then
    if let some t := longDoubleAt? toks then
      return .error s!"{t.pos.file}:{t.pos.line}:{t.pos.col}: error: {why}"
  match elaboratePreprocessed options name r.text r.provenance r.diagnostics with
  | .error ds => return .error (renderDiagnostics ds)
  | .ok e =>
    -- The parse tree of the tokens just elaborated (no diagnostics: the
    -- same parse succeeded in `elaboratePreprocessed`).
    let (tu, _) := Syntax.parse options.dialect toks
    return .ok { program := e.program, tree := tu, tokens := toks, warnings := e.diagnostics }

end CompCert4Lean.Import
