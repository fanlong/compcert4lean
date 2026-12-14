import CompCert4Lean.Import.Emit

/-!
# `leanFrontend`

`leanFrontend SOURCE OUTPUT [options]` takes a C file through the Lean C
frontend and the translator, and writes the Csyntax interchange file that
`leanCompiler` reads. The options are CompCert's: `-I`, `-D`, `-U`, `-std=`,
the language options (`-fstruct-passing`, `-fall`, `-fno-...`), and the
configuration (`-fpic`, `-fcommon`, `-O0`/`-O2`).
-/

namespace CompCert4Lean.Import

structure Options where
  source : String := ""
  /-- CompCert's `-stdlib`: its `include` directory comes before the `-I`
  directories, as in `Frontend.preprocess`. -/
  stdlib : Option String := none
  output : String := ""
  request : FrontendRequest := { file := "" }
  flags : Flags := {}
  config : Configuration := {}

def setLanguage (f : Flags) (name : String) (on : Bool) : Except String Flags :=
  match name with
  | "struct-passing" => .ok { f with structPassing := on }
  | "vararg-calls" => .ok { f with varargCalls := on }
  | "unprototyped" => .ok { f with unprototyped := on }
  | "packed-structs" => .ok { f with packedStructs := on }
  | "inline-asm" => .ok { f with inlineAsm := on }
  | "longdouble" => .ok { f with longDouble := on }
  | "unstructured-switch" => .ok f
  | _ => .error s!"unknown language option -f{name}"

def allFlags (on : Bool) : Flags :=
  { structPassing := on, varargCalls := on, unprototyped := on, packedStructs := on,
    inlineAsm := on, longDouble := on }

partial def parseArgs (o : Options) : List String → Except String Options
  | [] => .ok o
  | "-stdlib" :: d :: rest => parseArgs { o with stdlib := some d } rest
  | "-isystem" :: d :: rest => parseArgs { o with request.systemDirs := o.request.systemDirs.push d } rest
  | "-I" :: d :: rest => parseArgs { o with request.includeDirs := o.request.includeDirs.push d } rest
  | "-D" :: d :: rest => parseArgs { o with request.macros := o.request.macros.push ("D", d) } rest
  | "-U" :: d :: rest => parseArgs { o with request.macros := o.request.macros.push ("U", d) } rest
  | a :: rest =>
      if a.startsWith "-I" then parseArgs { o with request.includeDirs := o.request.includeDirs.push (a.drop 2).toString } rest
      else if a.startsWith "-D" then parseArgs { o with request.macros := o.request.macros.push ("D", (a.drop 2).toString) } rest
      else if a.startsWith "-U" then parseArgs { o with request.macros := o.request.macros.push ("U", (a.drop 2).toString) } rest
      else if a.startsWith "-std=" then parseArgs { o with request.standard := (a.drop 5).toString } rest
      else if a == "-fall" then parseArgs { o with flags := allFlags true, request.unstructuredSwitch := true } rest
      else if a == "-fnone" then parseArgs { o with flags := allFlags false, request.unstructuredSwitch := false } rest
      else if a == "-fpic" || a == "-fPIC" then parseArgs { o with config.pic := true } rest
      else if a == "-fno-pic" || a == "-fno-PIC" then parseArgs { o with config.pic := false } rest
      else if a == "-fcommon" then parseArgs { o with config.common := true } rest
      else if a == "-fno-common" then parseArgs { o with config.common := false } rest
      else if a == "-O0" || a == "-O2" then parseArgs { o with config.optimization := (a.drop 1).toString } rest
      else if a.startsWith "-fno-" then do
        let f ← setLanguage o.flags (a.drop 5).toString false
        parseArgs { o with flags := f, request.unstructuredSwitch :=
          if a == "-fno-unstructured-switch" then false else o.request.unstructuredSwitch } rest
      else if a.startsWith "-f" then do
        let f ← setLanguage o.flags (a.drop 2).toString true
        parseArgs { o with flags := f, request.unstructuredSwitch :=
          if a == "-funstructured-switch" then true else o.request.unstructuredSwitch } rest
      else if a.startsWith "-" then .error s!"unknown option {a}"
      else if o.source.isEmpty then parseArgs { o with source := a } rest
      else if o.output.isEmpty then parseArgs { o with output := a } rest
      else .error s!"unexpected argument {a}"

/-- The macros CompCert's driver sets (`Frontend.predefined_macros`,
`abi_macros`, and `CPREPRO_OPTIONS` of the x86-64 Linux configuration),
for CompCert 3.17, less those that the profile sets (`Api.profileFor`:
`__STDC_NO_VLA__`, `__STDC_NO_ATOMICS__` and `__STDC_NO_COMPLEX__` 1, no
`__SIZEOF_INT128__`). CompCert's `-U__STDC_IEC_559_COMPLEX__` has no effect
with glibc, whose `stdc-predef.h`, which GCC includes after the command
line, defines it again from GCC's `__GCC_IEC_559_COMPLEX` 2; the frontend
does not include that header and sets `__GCC_IEC_559_COMPLEX` to 0 under
the profile, so both are set here as CompCert's programs see them. -/
def compcertMacros : Array (String × String) := #[
  ("U", "__GNUC__"),
  ("D", "__COMPCERT__"), ("D", "__COMPCERT_MAJOR__=3"), ("D", "__COMPCERT_MINOR__=17"),
  ("D", "__COMPCERT_VERSION__=317"),
  ("U", "__GCC_IEC_559_COMPLEX"), ("D", "__GCC_IEC_559_COMPLEX=2"),
  ("D", "__STDC_IEC_559_COMPLEX__=1"),
  ("D", "__STDC_NO_THREADS__"), ("D", "__COMPCERT_WCHAR_TYPE__=int"),
  -- CompCert's parser accepts GNU syntax whatever `-std=` says, but runs
  -- GCC's preprocessor with `-std=c99` (or `c11`, `c18`): the frontend
  -- takes the GNU dialect with the strict dialect's macros.
  ("D", "__STRICT_ANSI__=1"), ("U", "linux"), ("U", "unix")]

/-- `__STDC_VERSION__` for `-std=c99`, which the frontend's C11 dialect
would give as `201112L` (`Api.dialectFor`).
WORKAROUND for kim-em/lean-c-frontend#45 (a C99 dialect). -/
def stdcVersion (standard : String) : Array (String × String) :=
  if standard == "c99" then #[("U", "__STDC_VERSION__"), ("D", "__STDC_VERSION__=199901L")] else #[]

def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs {} args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"leanFrontend: {e}"; return 2
  if o.source.isEmpty || o.output.isEmpty then
    IO.eprintln "usage: leanFrontend SOURCE OUTPUT [-stdlib DIR] [options]"
    return 2
  let req := { o.request with
    file := o.source, prelude := preludeText, rejectedNames := rejectedBuiltins,
    longDoubleError := some (longDoubleError o.flags.longDouble),
    systemDirs := if o.request.systemDirs.isEmpty then #["/usr/local/include", "/usr/include"]
      else o.request.systemDirs,
    includeDirs := (match o.stdlib with | some d => #[d ++ "/include"] | none => #[]) ++ o.request.includeDirs,
    macros := compcertMacros ++ stdcVersion o.request.standard ++ o.request.macros }
  let elabd ← match ← elaborate req with
    | .ok e => pure e
    | .error msg => IO.eprintln msg; return 1
  let pragmas := elabd.tokens.filterMap fun t => match t.kind with
    | .pragma text => some (t.pos.offset, text)
    | _ => none
  let facts := { castTable elabd.tree with compositeDefs := compositeDefinitions elabd.tokens, pragmas }
  match (translate elabd.program facts o.flags).run {} with
  | .error msg => IO.eprintln s!"{o.source}: error: {msg}"; return 1
  | .ok (out, _) =>
      match outputJson o.config out with
      | .error msg => IO.eprintln s!"{o.source}: error: {msg}"; return 1
      | .ok json =>
          IO.FS.writeFile o.output (json.compress ++ "\n")
          return 0

end CompCert4Lean.Import
