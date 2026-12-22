import Std.Data.HashMap
/-!
# CompCert's pragmas

`#pragma section`, `#pragma use_section` and `#pragma reserve_register`
(`CPragmas`), with the section table they act on (`Sections`). The Lean C
frontend keeps the pragmas outside function bodies (`Program.pragmas`); they
take effect, as in C2C, for the globals that follow them.
-/

namespace CompCert4Lean.Import

/-- `Sections.section_name`, as the interchange file spells it. -/
inductive Section where
  | text
  | data (init : String)
  | smallData (init : String)
  | const (init : String)
  | smallConst (init : String)
  | string (size : Nat)
  | literal (size : Nat)
  | jumptable
  | user (name : String) (writable executable : Bool)
  deriving Inhabited

/-- `Sections.section_info`. -/
structure SectionInfo where
  init : Section
  initReloc : Section
  uninit : Section
  writable : Bool
  executable : Bool
  /-- `default`, `near` or `far`. -/
  access : String := "default"
  deriving Inhabited

def SectionInfo.uniform (s : Section) (w x : Bool) (access := "default") : SectionInfo :=
  ⟨s, s, s, w, x, access⟩

/-- `Sections.builtin_sections`. -/
def builtinSections : List (String × SectionInfo) := [
  ("CODE", .uniform .text false true),
  ("DATA", ⟨.data "init", .data "init_reloc", .data "uninit", true, false, "default"⟩),
  ("SDATA", ⟨.smallData "init", .smallData "init_reloc", .smallData "uninit", true, false, "near"⟩),
  ("CONST", ⟨.const "init", .const "init_reloc", .const "uninit", false, false, "default"⟩),
  ("SCONST", ⟨.smallConst "init", .smallConst "init_reloc", .smallConst "uninit", false, false, "near"⟩),
  ("STRING", .uniform (.string 0) false false),
  ("LITERAL", .uniform (.literal 0) false false),
  ("JUMPTABLE", .uniform .jumptable false false)]

structure PragmaState where
  table : Std.HashMap String SectionInfo := Std.HashMap.ofList builtinSections
  /-- `Sections.use_section_table`, by identifier. -/
  uses : Std.HashMap String SectionInfo := {}
  /-- `CPragmas.reserved_registers`, by canonical name. -/
  reserved : Array String := #[]
  deriving Inhabited

/-- `Tokenize.string`. -/
def tokenizePragma (s : String) : List String := Id.run do
  let identStart (c : Char) := c.isAlphanum || c == '$' || c == '_'
  let identCont (c : Char) := identStart c || c == '-' || c == '.'
  let cs := s.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then i := i + 1
    else if c == '"' || c == '\'' then
      let mut buf := ""
      i := i + 1
      while i < cs.size && cs[i]! != c do
        if c == '"' && cs[i]! == '\\' && i + 1 < cs.size then
          let d := cs[i+1]!
          buf := buf.push (match d with | 't' => '\t' | 'n' => '\n' | 'r' => '\r' | d => d)
          i := i + 2
        else
          buf := buf.push cs[i]!
          i := i + 1
      out := out.push buf
      i := i + 1
    else if identStart c then
      let mut buf := ""
      while i < cs.size && identCont cs[i]! do
        buf := buf.push cs[i]!
        i := i + 1
      out := out.push buf
    else
      out := out.push (String.singleton c)
      i := i + 1
  return out.toList

/-- `Sections.define_section`. -/
def PragmaState.define (st : PragmaState) (name iname uname addrmode accmode : String) : PragmaState :=
  let si := st.table.getD name ⟨.data "init", .data "init_reloc", .data "uninit", true, false, "default"⟩
  let writable := if accmode.isEmpty then si.writable else accmode.contains 'W'
  let executable := if accmode.isEmpty then si.executable else accmode.contains 'X'
  let access := match addrmode with
    | "" => si.access
    | "near-data" => "near"
    | "far-data" => "far"
    | _ => "default"
  let user (n : String) := Section.user n writable executable
  let si' : SectionInfo :=
    { init := if iname.isEmpty then si.init else user iname,
      initReloc := if iname.isEmpty then si.initReloc else user iname,
      uninit := if uname.isEmpty then si.uninit else user uname,
      writable, executable, access }
  { st with table := st.table.insert name si' }

/-- The callee-save registers `reserve_register` accepts, by the names
`Machregs.register_by_name` knows, with the bridge's canonical names. -/
def calleeSaveNames : List (String × String) :=
  [("RBX", "RBX"), ("EBX", "RBX"), ("RBP", "RBP"), ("EBP", "RBP"),
   ("R12", "R12"), ("R13", "R13"), ("R14", "R14"), ("R15", "R15")]

def allRegisterNames : List String :=
  ["RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "EAX", "EBX", "ECX", "EDX", "ESI", "EDI", "EBP",
   "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"] ++
  (List.range 16).map (s!"XMM{·}") ++ ["ST0"]

/-- `CPragmas.process_pragma`: `none` if the pragma is not one of
CompCert's (C2C then warns and ignores it). -/
def PragmaState.process (st : PragmaState) (text : String) : Except String (Option PragmaState) :=
  let defineSec (cls i u addr acc : String) := pure (some (st.define cls i u addr acc))
  match tokenizePragma text with
  | ["section", cls, i, u, addr, acc] => defineSec cls i u addr acc
  | ["section", cls, i, u, acc] => defineSec cls i u "" acc
  | "section" :: _ => throw "ill-formed `section' pragma"
  | "use_section" :: cls :: ids => do
      let mut st := st
      for id in ids do
        if id == "," || id == ";" then continue
        let ok := match id.toList with
          | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_')
          | [] => false
        unless ok do throw s!"bad identifier `{id}' in #pragma use_section"
        let some si := st.table.get? cls | throw s!"unknown section name `{cls}'"
        st := { st with uses := st.uses.insert id si }
      return some st
  | "use_section" :: _ => throw "ill-formed `use_section' pragma"
  | ["reserve_register", reg] =>
      let r := reg.toUpper
      match calleeSaveNames.lookup r with
      | some n => pure (some { st with reserved := st.reserved.push n })
      | none =>
          if allRegisterNames.contains r then throw "cannot reserve this register (not a callee-save)"
          else throw "unknown register in `reserve_register' pragma"
  | "reserve_register" :: _ => throw "ill-formed `reserve_register' pragma"
  | _ => pure none

end CompCert4Lean.Import
