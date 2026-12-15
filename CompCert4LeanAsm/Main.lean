import CompCert4Lean.Prototype.Codecs
import CompCert4LeanAsm.Emit

/-!
# `leanPrinter`: the `--printer=lean` back end

```
leanPrinter CSYNTAX.json ASM.json OUTPUT.s [OUTPUT.o]
leanPrinter --server
```

reads the frontend's interchange file (for the assembly names and declaration facts of the
symbols, its `names` and `declarations`) and the Lean compiler's assembly interchange file, then

1. expands the pseudo-instructions and builtins (`CompCert4LeanAsm.Expand`),
2. lowers the result to a lean-verified-asm program (`CompCert4LeanAsm.Emit`),
3. runs the library's checkers for the configured code model and prints the checked program
   as GNU `as` source; with `OUTPUT.o`, also writes the library's own ELF object.

In server mode each input line is a JSON object with `csyntax`, `input`, `output` and optionally
`object`; each output line is `{"ok": true}` or `{"ok": false, "error": ...}`.
-/

namespace CompCert4LeanAsm

open Lean
open CompCert4Lean
open CompCert4Lean.Foundation.Numbers
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Prototype
open Emit

def codecFuel := 16777216
def formatVersion := "compcert4lean-prototype-v3"

def field (value : Json) (name : String) : CodecResult Json := value.getObjVal? name

def decodeName (value : Json) : CodecResult String :=
  match value with
  | .str s => pure s
  | bytes => do
      let s ← dec_string codecFuel bytes
      match String.fromUTF8? (ByteArray.mk (stringBytes s).toArray) with
      | some s => pure s
      | none => throw "a symbol name is not valid UTF-8"

def decodeInitialized : Json → CodecResult Initialized
  | .str "uninit" => pure .uninit
  | .str "init" => pure .init
  | .str "init_reloc" => pure .initReloc
  | _ => throw "invalid section initialisation"

def smallInt (value : Json) : CodecResult Nat := do
  let n ← decimal value
  unless n ≥ 0 do throw "expected a nonnegative integer"
  return n.toNat

def decodeSection (value : Json) : CodecResult SectionSpec := do
  match (← value.getArr?).toList with
  | [.str "text"] => pure .text
  | [.str "data", i] => .data <$> decodeInitialized i
  | [.str "small_data", i] => .smallData <$> decodeInitialized i
  | [.str "const", i] => .const <$> decodeInitialized i
  | [.str "small_const", i] => .smallConst <$> decodeInitialized i
  | [.str "string", n] => .string <$> smallInt n
  | [.str "literal", n] => .literal <$> smallInt n
  | [.str "jumptable"] => pure .jumptable
  | [.str "user", n, .bool w, .bool x] => return .user (← decodeName n) w x
  | _ => throw "invalid section"

def decodeDeclaration (value : Json) : CodecResult Emit.Declaration := do
  let storage ← match ← (← field value "storage").getStr? with
    | "default" => pure Storage.default
    | "extern" => pure .extern
    | "static" => pure .static
    | _ => throw "invalid storage class"
  let inlineStatus ← match ← (← field value "inline").getStr? with
    | "none" => pure InlineStatus.none
    | "inline" => pure .inline
    | "noinline" => pure .noinline
    | _ => throw "invalid inline status"
  return { storage, inline := inlineStatus
           defined := ← (← field value "defined").getBool?
           size := ← decOption decimal (← field value "size")
           alignment := ← decOption smallInt (← field value "alignment")
           sections := ← decList decodeSection (← field value "sections") }

/-- Everything the back end reads. -/
structure Input where
  program : CompCert4Lean.X86.Asm.program
  pic : Bool
  common : Bool
  names : Std.HashMap Nat String
  declarations : Std.HashMap Nat Emit.Declaration

def decodeInput (csyntax asm : Json) : CodecResult Input := do
  unless (← (← field asm "format").getStr?) == formatVersion do
    throw "unsupported assembly interchange version"
  let configuration ← field asm "configuration"
  unless (← field csyntax "configuration") == configuration do
    throw "the assembly and frontend interchange files disagree on the configuration"
  if ← (← field configuration "pie").getBool? then throw "PIE is not supported by this profile"
  match asm.getObjVal? "allocationContext", csyntax.getObjVal? "allocationContext" with
  | .ok a, .ok b => unless a == b do throw "inconsistent reserved-register allocation context"
  | _, _ => pure ()
  let names ← decList (decPair (dec_pos codecFuel) decodeName) (← field csyntax "names")
  let declarations ← decList (decPair (dec_pos codecFuel) decodeDeclaration)
    (← field csyntax "declarations")
  let mut nameMap : Std.HashMap Nat String := {}
  for (id, n) in names do
    if nameMap.contains (posToNat id) then throw s!"duplicate name for identifier {posToNat id}"
    nameMap := nameMap.insert (posToNat id) n
  let mut declMap : Std.HashMap Nat Emit.Declaration := {}
  for (id, d) in declarations do
    if declMap.contains (posToNat id) then
      throw s!"duplicate declaration for identifier {posToNat id}"
    declMap := declMap.insert (posToNat id) d
  return { program := ← dec_AProgram codecFuel (← field asm "program")
           pic := ← (← field configuration "pic").getBool?
           common := ← (← field configuration "common").getBool?
           names := nameMap, declarations := declMap }

/-- The CPU features of the library target. CompCert expands `__builtin_fmadd` and its family
to FMA3 instructions whatever the CPU, so the feature `fma` is enabled; no other instruction
CompCert emits needs an optional feature. Inline assembly may use these features and no
others.

`rdtscp` stays off. CompCert's x86-64 target has no CPU-model option (`-march`, `-mcpu`) and
never emits `rdtscp` itself, and `RDTSCP` (CPUID.80000001H:EDX[27]) is in no x86-64 psABI
micro-architecture level, so nothing about the target says the CPU has it; enabling it would
let a template run an instruction that faults (`#UD`) on a conforming CPU. A template using it
is refused (`rejected (.featureDisabled .rdtscp)`); `rdtsc`, `pause`, `lfence`,
`sfence` and `cpuid`, which need no feature, are accepted. -/
def features : Lib.FeatureSet := [.fma]

/-- The library program for an input. -/
def lower (input : Input) : CodecResult Lib.Program := do
  -- `Asmexpand` interns `__compcert_va_saveregs`: an existing identifier of that name, or a
  -- fresh one.
  let helper := "__compcert_va_saveregs"
  let existing := input.names.fold (fun acc id n => if n == helper then some id else acc) none
  let fresh := input.names.fold (fun acc id _ => max acc (id + 1)) 1
  let fresh := input.program.prog_defs.foldl (fun acc (id, _) => max acc (posToNat id + 1)) fresh
  let vaId := existing.getD fresh
  let names := input.names.insert vaId helper
  let nameOf (id : ident) := names[posToNat id]?
  let expanded ← Expand.expandProgram (posOfNat vaId) (fun id => (nameOf id).getD "?") input.program
  Emit.run { pic := input.pic, common := input.common, name := nameOf
             declaration := fun id => input.declarations[posToNat id]?, features } expanded

/-- The library target, with `features`.

Without `-fpic`, CompCert's code reaches every global variable directly (`movl x(%rip), %eax`,
as GCC's `-fno-pic` code does), including those defined elsewhere and common symbols, which
the library treats as preemptible. `assumeCopyRelocs` accepts these direct references to
undefined and common data objects (`Symbol.copyable`): `ld` resolves them into the executable,
statically or with a copy relocation. That is a property of the whole link, which the user of
a non-PIC object guarantees as with CompCert's own output (the contract in lean-verified-asm's
`docs/ASM-x86_64.md`, *Copy relocations*: such objects are linked into non-PIE executables).
`assumeCanonicalPlt` stays off: see `Emit.emitProgram`. -/
def target (input : Input) : Lib.Target :=
  { codeModel := if input.pic then .pic else .nonPic, features
    assumeCopyRelocs := !input.pic }

/-- Compile one input to assembly text and, optionally, the library's ELF object. -/
def printFiles (csyntax asm output : System.FilePath) (object : Option System.FilePath) :
    IO (Except String Unit) := do
  let csyntaxText ← IO.FS.readFile csyntax
  let asmText ← IO.FS.readFile asm
  let result : CodecResult (Lib.CheckedProgram) := do
    let input ← decodeInput (← Json.parse csyntaxText) (← Json.parse asmText)
    let program ← lower input
    match Lib.check (target input) program with
    | .ok c => pure c
    | .error errors =>
        throw ("the assembly library refuses the program:\n" ++
          "\n".intercalate (errors.toList.map toString))
  match result with
  | .error e => return .error e
  | .ok c =>
      IO.FS.writeFile output (Lib.print c)
      if let some object := object then
        match Lib.encodeObject c with
        | .ok bytes => IO.FS.writeBinFile object bytes
        | .error e => return .error (toString e)
      return .ok ()

def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then return 0
    let result ← try
      match Json.parse line with
      | .error e => pure (.error e)
      | .ok request =>
          match (do
              let csyntax ← (← field request "csyntax").getStr?
              let input ← (← field request "input").getStr?
              let output ← (← field request "output").getStr?
              let object ← match request.getObjVal? "object" with
                | .ok o => some <$> o.getStr?
                | .error _ => pure none
              return (csyntax, input, output, object) : CodecResult _) with
          | .error e => pure (.error e)
          | .ok (csyntax, input, output, object) =>
              printFiles csyntax input output (object.map System.FilePath.mk)
    catch e => pure (.error (toString e))
    let response := match result with
      | .ok () => Json.mkObj [("ok", .bool true)]
      | .error e => Json.mkObj [("ok", .bool false), ("error", .str e)]
    stdout.putStrLn response.compress
    stdout.flush
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--server"] => serve
  | [csyntax, asm, output] | [csyntax, asm, output, _] =>
      let object := match args with | [_, _, _, o] => some (System.FilePath.mk o) | _ => none
      match ← printFiles csyntax asm output object with
      | .ok () => return 0
      | .error e => IO.eprintln s!"leanPrinter: {e}"; return 1
  | _ =>
      IO.eprintln "usage: leanPrinter CSYNTAX.json ASM.json OUTPUT.s [OUTPUT.o] | --server"
      return 2

end CompCert4LeanAsm

def main (args : List String) : IO UInt32 := CompCert4LeanAsm.main args
