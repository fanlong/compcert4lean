import CFrontend

/-!
# The C frontend's API, in one place

Every call into lean-c-frontend (`CFrontend`) is in this file: building the
preprocessing environment, preprocessing, parsing, elaborating and checking.
The rest of `CompCert4Lean.Import` sees only `CFrontend.Ast` and
`CFrontend.Syntax` values.

The entry point used is the pinned revision's `Env.probe` with the built-in
preprocessor and the `elaborateIO` pipeline (lean-c-frontend #38). We repeat
`elaboratePreprocessed`'s five steps here because the translator also reads
the parse tree, to find the casts the source writes (see `Casts.lean`).
When the frontend records casts in the elaborated AST, `parseTree` can go,
and `elaborate` becomes a single call of `CFrontend.elaborateIO`.

The profile rejects every feature class that CompCert does not support
(lean-c-frontend #40), so the translator never sees them.
-/

namespace CompCert4Lean.Import

open CFrontend

/-- What the driver asks the frontend for. -/
structure FrontendRequest where
  /-- The C source file. -/
  file : String
  /-- `-I` directories, in order. -/
  includeDirs : Array String := #[]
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
    [.stmtExpr, .vla, .atomics, .threadLocal, .complex, .int128, .longDouble, .bitInt])

def macroOption : String × String → Option MacroOption
  | ("D", arg) => some (.define arg)
  | ("U", name) => some (.undef name)
  | _ => none

def renderDiagnostics (ds : Array Diagnostic) : String :=
  String.intercalate "\n" (ds.toList.map Diagnostic.render)

/-- Preprocess, parse, elaborate and check the request's file. -/
def elaborate (req : FrontendRequest) : IO (Except String Elaborated) := do
  let some dialect := dialectFor req.standard
    | return .error s!"unsupported C standard {req.standard}"
  let opts : Options :=
    { dialect, hostCC := "gcc", includeDirs := req.includeDirs,
      macros := req.macros.filterMap macroOption, profile := profileFor req }
  let env ← match ← Env.probe opts with
    | .error d => return .error (renderDiagnostics #[d])
    | .ok env => pure env
  let body ← IO.FS.readBinFile req.file
  let source := if req.prelude.isEmpty then body else
    (req.prelude ++ s!"#line 1 \"{req.file}\"\n").toUTF8 ++ body
  let record ← IO.mkRef ({} : InternalCpp.Recorded)
  let r ← InternalCpp.runEnvIO env req.file (some source) (track := true) (record := some record)
  if !r.ok then return .error (renderDiagnostics r.diagnostics)
  let options := env.toOptions
  let name := displayName req.file
  let (toks, lexDiags, origins) := lexPreprocessed options.dialect name r.text r.provenance
  for t in toks do
    -- WORKAROUND for kim-em/lean-c-frontend#46 (type-generic embedder
    -- builtins): delete `rejectedNames` once `__builtin_sel` can be declared.
    if let .ident n := t.kind then
      if let some why := req.rejectedNames.lookup n then
        return .error s!"{t.pos.file}:{t.pos.line}:{t.pos.col}: error: {why}"
  let sys := toks.foldl (fun (acc : Std.HashSet String) t =>
    if t.sysHeader then acc.insert t.pos.file else acc) {}
  let (tu, parseDiags) := Syntax.parse options.dialect toks
  let front := r.diagnostics ++
    TokenOrigins.annotate origins (lexDiags.map (lexDiagnostic options) ++ parseDiags)
  if front.any (·.severity == .error) then return .error (renderDiagnostics front)
  let (p, ds) := Elab.elaborate options sys tu
  let diags := front ++ TokenOrigins.annotate origins ds
  if diags.any (·.severity == .error) then return .error (renderDiagnostics diags)
  match Check.checkWellTyped options.target p with
  | .ok () => return .ok { program := p, tree := tu, tokens := toks, warnings := diags }
  | .error e => return .error s!"internal error in the C frontend: the elaborated program is not well typed ({e.msg})"

end CompCert4Lean.Import
