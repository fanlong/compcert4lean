import CompCert4LeanAsm.Expand
import CompCert4LeanAsm.Library

/-!
# Lowering expanded x86-64 assembly to a lean-verified-asm program

A Lean adaptation of the parts of CompCert's `x86/TargetPrinter.ml` (ELF), `backend/PrintAsm.ml`
and `backend/PrintAsmaux.ml` that decide what an object contains, for System V x86-64 ELF
without `-g`. Where CompCert prints text, this builds the sections, items and symbols of an
`X86Asm.Program`, with Kraken instructions, so that `as` makes the same object from the
library's printed program as from CompCert's:

* the same instructions in the same order, written so that `as` picks the same encodings;
* the same sections, fragments and data, the same `.L` label numbers (`as` keeps some of them
  in the symbol table: those relocations into mergeable sections refer to), literal pools per
  function, jump tables, and the `__negd_mask` family;
* the same CFI: `.cfi_startproc`, `.cfi_endproc` and CompCert's relative
  `.cfi_adjust_cfa_offset` (the library checks and encodes it as the absolute
  `.cfi_def_cfa_offset` `as` resolves it to);
* symbols in the order CompCert's output first names them, with their declarations printed
  at their first use (`PrintOptions.declsAtUse`, `Library.print`), so that `as` creates them,
  and the section symbols between them, in the same order: the same ELF symbol table;
* common symbols' `.comm` where CompCert prints it, in definition order (`Item.comm`);
* alignment padded by the assembler (`AlignFill.assembler`), as CompCert's `.align` is.

Two choices differ from CompCert's text without changing the object: direct calls and jumps to
symbols defined elsewhere carry `@PLT` in position-dependent code (`as` emits
`R_X86_64_PLT32` for them either way), and the cross-section jump-table entries
`.L1 - .L2` are written relative to themselves (`.L1 + 4k - .`, the same value and
relocation).

Of CompCert's assembler comments, which no object contains, the annotations of
`__builtin_annot` and `__builtin_annot_intval` are kept, with CompCert's text
(`annotation: "..."`, operands substituted, OCaml string escapes), as library comment items,
printed on a line of their own after a tab, and so are the `begin inline assembly` and
`end inline assembly` around inline assembly. The others are not: the header naming the
CompCert version and the `ccomp` command line, which this back end does not see; the decimal
value CompCert writes at the end of a line loading or defining a float constant, which a
comment item could only put on a line of its own; and those of debug annotations, which the
frontend makes only with `-g` (whose line annotations this back end refuses).

Inline assembly (`EF_inline_asm`, `-finline-asm`) is not printed as text. Its template is
substituted as `PrintAsmaux.print_inline_asm` does, then parsed by the library
(`Lib.parseTemplate`) into checked instructions, whose writes are checked against the
block's output register and declared clobbers, the status flags being implicitly clobbered as
in GCC (`Lib.checkClobbers`, see `inlineAsm`). A template the library
refuses, or whose writes fall outside the declared ones, is refused with the library's
diagnostic (`inlineAsm`).
-/

namespace CompCert4LeanAsm.Emit

open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Asm
open CompCert4LeanAsm.Expand (zi rocqText)

/-! ## The frontend's facts about symbols (`C2C.atom_info`) -/

inductive Initialized | uninit | init | initReloc
  deriving DecidableEq, Repr

/-- `Sections.section_name`, for the sections the frontend gives a global. -/
inductive SectionSpec where
  | text
  | data (i : Initialized)
  | smallData (i : Initialized)
  | const (i : Initialized)
  | smallConst (i : Initialized)
  | string (size : Nat)
  | literal (size : Nat)
  | jumptable
  | user (name : String) (writable executable : Bool)
  deriving DecidableEq, Repr

inductive Storage | default | extern | static
  deriving DecidableEq, Repr

inductive InlineStatus | none | inline | noinline
  deriving DecidableEq, Repr

structure Declaration where
  storage : Storage
  defined : Bool
  size : Option Int
  alignment : Option Nat
  sections : List SectionSpec
  inline : InlineStatus
  deriving Repr

structure Config where
  pic : Bool
  common : Bool
  /-- The assembly name of each identifier. -/
  name : ident → Option String
  /-- The frontend's declaration facts of each identifier. -/
  declaration : ident → Option Declaration
  /-- The CPU features the target enables (the instructions of inline assembly may use these). -/
  features : Lib.FeatureSet := []

/-! ## State -/

structure Fragment where
  name : Lib.SectionName
  items : Array Lib.Item := #[]

structure State where
  sections : Array Fragment := #[]
  /-- `PrintAsmaux.next_label`. -/
  nextLabel : Nat := 100
  /-- `current_function_labels`: the printed number of each label of the current function. -/
  labels : Std.HashMap Nat Nat := {}
  literal64 : Array (UInt64 × Nat) := #[]
  literal32 : Array (UInt32 × Nat) := #[]
  /-- The jump tables of the current function, most recent first. -/
  jumptables : List (Nat × List label) := []
  needMasks : Bool := false
  /-- Symbol names in the order CompCert's output first names them. -/
  mentions : Array String := #[]
  mentioned : Std.HashSet String := {}
  functionCount : Nat := 0
  /-- The name of the function being printed (for diagnostics). -/
  currentFunction : String := ""

abbrev M := ReaderT Config (StateT State (Except String))

def fail {α} (msg : String) : M α := throw msg

def nameOf (id : ident) : M String := do
  match (← read).name id with
  | some n => return n
  | none => fail s!"no name for identifier {posToNat id}"

def mention (n : String) : M Unit := modify fun s =>
  if s.mentioned.contains n then s
  else { s with mentions := s.mentions.push n, mentioned := s.mentioned.insert n }

/-- A symbol, as printed: named, and so mentioned. -/
def symbol (id : ident) : M String := do
  let n ← nameOf id
  mention n
  return n

def declOf (id : ident) : M (Option Declaration) := return (← read).declaration id

def isStatic (id : ident) : M Bool := do
  return (← declOf id).any (·.storage == .static)

def newLabel : M Nat := modifyGet fun s => (s.nextLabel, { s with nextLabel := s.nextLabel + 1 })

def labelName (n : Nat) : String := s!".L{n}"

/-- `transl_label`. -/
def translLabel (l : label) : M String := do
  let k := posToNat l
  match (← get).labels[k]? with
  | some n => return labelName n
  | none =>
      let n ← newLabel
      modify fun s => { s with labels := s.labels.insert k n }
      return labelName n

/-- Starts a section fragment (a `.section` directive). -/
def startSection (n : Lib.SectionName) : M Unit :=
  modify fun s => { s with sections := s.sections.push { name := n } }

def item (i : Lib.Item) : M Unit := modify fun s =>
  let k := s.sections.size - 1
  { s with sections := s.sections.modify k fun f => { f with items := f.items.push i } }

/-! ## Sections -/

def customSection (name : String) (flags : Lib.SectionFlags) : Lib.SectionName :=
  .custom name flags

/-- `name_of_section` for ELF, as a library section; `none` for `COMM`. -/
def sectionName (common : Bool) : SectionSpec → Except String (Option Lib.SectionName)
  | .text => pure (some .text)
  | .data i | .smallData i => pure (match i with
      | .uninit => if common then none else some .bss
      | .init | .initReloc => some .data)
  | .const i | .smallConst i => pure (match i with
      | .uninit => if common then none else some .rodata
      | .init => some .rodata
      | .initReloc => some (customSection ".data.rel.ro" { write := true }))
  | .string 0 | .literal 0 | .jumptable => pure (some .rodata)
  | .string 1 => pure (some .rodataStr)
  | .string n =>
      if n == 2 || n == 4 then
        pure (some (customSection s!".rodata.str{n}.{n}" { merge := true, strings := true, entsize := n }))
      else throw s!"invalid string section size {n}"
  | .literal 8 => pure (some .rodataCst8)
  | .literal 16 => pure (some .rodataCst16)
  | .literal 4 => pure (some (customSection ".rodata.cst4" { merge := true, entsize := 4 }))
  | .literal n => throw s!"invalid literal section size {n}"
  | .user n w x => pure (some (customSection n { write := w, exec := x }))

def section' (s : SectionSpec) : M Unit := do
  match sectionName (← read).common s with
  | .ok (some n) => startSection n
  | .ok none => fail "a common symbol has no section"
  | .error e => fail e

def withSize (sz : Nat) : SectionSpec → SectionSpec
  | .string _ => .string sz
  | .literal _ => .literal sz
  | s => s

def log2 (n : Nat) : Nat := if n ≤ 1 then 0 else 1 + log2 (n / 2)

/-- `print_align`: `.align n`, for a power of two `n`, padded as CompCert's `.align` is, with
the assembler's own fill (`.p2align` without fill: `as`'s multi-byte no-ops in code). -/
def align (n : Nat) : M Unit := do
  unless n > 0 && n &&& (n - 1) == 0 do fail s!"alignment {n} is not a power of two"
  item (VerifiedAsm.Item.align (log2 n) .assembler)

/-! ## Registers, operands and instructions -/

def reg64 : ireg → Reg64
  | .RAX => .rax | .RBX => .rbx | .RCX => .rcx | .RDX => .rdx
  | .RSI => .rsi | .RDI => .rdi | .RBP => .rbp | .RSP => .rsp
  | .R8 => .r8 | .R9 => .r9 | .R10 => .r10 | .R11 => .r11
  | .R12 => .r12 | .R13 => .r13 | .R14 => .r14 | .R15 => .r15

def gr (w : Width) (r : ireg) : Reg w := .low (reg64 r) w

def mm : freg → RegMm
  | .XMM0 => .mm0 | .XMM1 => .mm1 | .XMM2 => .mm2 | .XMM3 => .mm3
  | .XMM4 => .mm4 | .XMM5 => .mm5 | .XMM6 => .mm6 | .XMM7 => .mm7
  | .XMM8 => .mm8 | .XMM9 => .mm9 | .XMM10 => .mm10 | .XMM11 => .mm11
  | .XMM12 => .mm12 | .XMM13 => .mm13 | .XMM14 => .mm14 | .XMM15 => .mm15

def xr (f : freg) : AvxReg .W128 := .xmm (mm f)

def cc : testcond → CondCode
  | .Cond_e => .z | .Cond_ne => .nz | .Cond_b => .c | .Cond_be => .be | .Cond_ae => .nc
  | .Cond_a => .a | .Cond_l => .l | .Cond_le => .le | .Cond_ge => .ge | .Cond_g => .g
  | .Cond_p => .p | .Cond_np => .np

def negCc : testcond → CondCode
  | .Cond_e => .nz | .Cond_ne => .z | .Cond_b => .nc | .Cond_be => .a | .Cond_ae => .c
  | .Cond_a => .be | .Cond_l => .ge | .Cond_le => .g | .Cond_ge => .l | .Cond_g => .le
  | .Cond_p => .np | .Cond_np => .p

def i64 (n : Int) : ConstExpr := .int64 (Int64.ofInt n)

/-- `sym + ofs`, with a nonnegative addend written after a `-` when it is negative. -/
def symPlus (s : String) (ofs : Int) : ConstExpr :=
  if ofs == 0 then .label s else if ofs > 0 then .add (.label s) (i64 ofs) else .sub (.label s) (i64 (-ofs))

def ripAddr (target : ConstExpr) : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub target .after_current_instruction }

def ripLabel (l : String) : AddrExpr := ripAddr (.label l)

def scaleWidth : Int → Except String Width
  | 1 => pure .W8 | 2 => pure .W16 | 4 => pure .W32 | 8 => pure .W64
  | n => throw s!"invalid scale {n}"

def liftE {α} (x : Except String α) : M α := fun _ s => do return (← x, s)

/-- `addressing`: base and index registers and an integer displacement, or a symbol relative
to `%rip`. -/
def addressing (a : addrmode) : M AddrExpr := do
  let .Addrmode base ofs cst := a
  let idx ← match ofs with
    | none => pure none
    | some (r, sc) => pure (some ⟨reg64 r, ← liftE (scaleWidth (zi sc))⟩)
  match cst with
  | .inl n => return { base := base.map (.reg ∘ reg64), idx, disp := i64 (zi n) }
  | .inr (id, delta) =>
      unless base.isNone && idx.isNone do
        fail "a symbolic address with base or index registers has no x86-64 form"
      let s ← symbol id
      return ripAddr (symPlus s (zi (Lib.Integers.Ptrofs.signed delta)))

/-- Whether `addressing32` prints 32-bit registers (and so a 32-bit address size). -/
def hasRegisters : addrmode → Bool
  | .Addrmode base ofs _ => base.isSome || ofs.isSome

def ins (w : Width) (op : Operation w) : Lib.Instr := .regular .W64 w op false
def avx (op : AvxOperation .W128) : Lib.Instr := .avx .W64 .W128 op

def instr (i : Lib.Instr) : M Unit := item (.kraken (.instr i))
def labelItem (l : String) : M Unit := item (.kraken (.label l))

def oreg {w} (r : Reg w) : Operand w := .regOrMem (.reg r)
def omem {w} (a : AddrExpr) : Operand w := .regOrMem (.mem a)
def oimm {w} (n : Int) : Operand w := .imm (i64 n)

def signed32 (n : Lib.Integers.int) : Int := zi (Lib.Integers.Int.signed n)
def signed64 (n : Lib.Integers.int64) : Int := zi (Lib.Integers.Int64.signed n)

def bits64 (n : Lib.Integers.int64) : UInt64 := (zi (Lib.Integers.Int64.unsigned n)).toNat.toUInt64
def bits32 (n : Lib.Integers.int) : UInt32 := (zi (Lib.Integers.Int.unsigned n)).toNat.toUInt32

/-! ## Annotations (`PrintAsmaux.annot_text`) -/

/-- C's `printf("%.18g", x)` (glibc, exact round-half-even) for the finite nonzero value
`m * 2 ^ e`, as OCaml's `sprintf "%.18g"` prints a float. -/
def formatG18 (m : Nat) (e : Int) : String := Id.run do
  -- The value is `num / den`.
  let (num, den) := if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
  -- `x`, the decimal exponent: `10 ^ x ≤ num / den < 10 ^ (x + 1)`.
  let atLeast (k : Int) : Bool :=
    if k ≥ 0 then num ≥ den * 10 ^ k.toNat else num * 10 ^ (-k).toNat ≥ den
  let mut x : Int := ((Nat.log2 num : Int) - Nat.log2 den) * 3 / 10
  while !atLeast x do x := x - 1
  while atLeast (x + 1) do x := x + 1
  -- Eighteen significant digits, rounded to nearest, ties to even.
  let s := 17 - x
  let (n, d) := if s ≥ 0 then (num * 10 ^ s.toNat, den) else (num, den * 10 ^ (-s).toNat)
  let mut q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q := q + 1
  if q == 10 ^ 18 then
    q := 10 ^ 17
    x := x + 1
  let digits := (toString q).toList
  let stripFraction (int frac : List Char) : String :=
    let frac := (frac.reverse.dropWhile (· == '0')).reverse
    String.ofList (if frac.isEmpty then int else int ++ '.' :: frac)
  if x < -4 || x ≥ 18 then
    let mag := toString x.natAbs
    let exp := (if x < 0 then "-" else "+") ++ (if x.natAbs < 10 then "0" else "") ++ mag
    return stripFraction (digits.take 1) (digits.drop 1) ++ "e" ++ exp
  else if x ≥ 0 then
    return stripFraction (digits.take (x.toNat + 1)) (digits.drop (x.toNat + 1))
  else
    return stripFraction ['0'] (List.replicate ((-x).toNat - 1) '0' ++ digits)

/-- `%.18g` of an IEEE binary float of `bits` with `fracBits` fraction bits and `expBits`
exponent bits (a `float32` is printed as the double it converts to exactly). -/
def formatFloat (bits fracBits expBits : Nat) : String :=
  let frac := bits % 2 ^ fracBits
  let biased := bits / 2 ^ fracBits % 2 ^ expBits
  let sign := if bits / 2 ^ (fracBits + expBits) % 2 == 1 then "-" else ""
  let bias : Int := 2 ^ (expBits - 1) - 1
  if biased == 2 ^ expBits - 1 then sign ++ (if frac == 0 then "inf" else "nan")
  else if biased == 0 && frac == 0 then sign ++ "0"
  else if biased == 0 then sign ++ formatG18 frac (1 - bias - fracBits)
  else sign ++ formatG18 (2 ^ fracBits + frac) (biased - bias - fracBits)

/-- `camlint_of_coqint` (`Z.to_int32`) of a value: its low 32 bits, signed. -/
def wrap32 (z : Int) : Int :=
  let u := z % 2 ^ 32
  if u ≥ 2 ^ 31 then u - 2 ^ 32 else u

/-- `TargetPrinter.preg_annot`. -/
def pregAnnot : preg → M String
  | .IR r => return "%" ++ (match r with
      | .RAX => "rax" | .RBX => "rbx" | .RCX => "rcx" | .RDX => "rdx"
      | .RSI => "rsi" | .RDI => "rdi" | .RBP => "rbp" | .RSP => "rsp"
      | .R8 => "r8" | .R9 => "r9" | .R10 => "r10" | .R11 => "r11"
      | .R12 => "r12" | .R13 => "r13" | .R14 => "r14" | .R15 => "r15")
  | .FR r => return "%xmm" ++ toString (match r with
      | .XMM0 => 0 | .XMM1 => 1 | .XMM2 => 2 | .XMM3 => 3 | .XMM4 => 4 | .XMM5 => 5
      | .XMM6 => 6 | .XMM7 => 7 | .XMM8 => 8 | .XMM9 => 9 | .XMM10 => 10 | .XMM11 => 11
      | .XMM12 => 12 | .XMM13 => 13 | .XMM14 => 14 | .XMM15 => 15 : Nat)
  | _ => fail "an annotation operand is not an integer or float register"

/-- `annot_arg preg_annot "esp"`: an annotation operand as CompCert's x86-64 printer writes it
(the stack pointer is written `esp` there, as in CompCert). -/
def annotArg : builtin_arg preg → M String
  | .BA r => pregAnnot r
  | .BA_int n => return toString (signed32 n)
  | .BA_long n => return toString (signed64 n)
  | .BA_float f => return formatFloat (bits64 (Lib.Floats.Float.to_bits f)).toNat 52 11
  | .BA_single f => return formatFloat (bits32 (Lib.Floats.Float32.to_bits f)).toNat 23 8
  | .BA_loadstack chunk ofs =>
      return s!"mem(esp + {wrap32 (zi (Lib.Integers.Ptrofs.unsigned ofs))}, \
        {wrap32 (zi (Common.Memdata.size_chunk chunk))})"
  | .BA_addrstack ofs => return s!"(esp + {wrap32 (zi (Lib.Integers.Ptrofs.unsigned ofs))})"
  | .BA_loadglobal chunk id ofs =>
      return s!"mem(\"{← nameOf id}\" + {wrap32 (zi (Lib.Integers.Ptrofs.unsigned ofs))}, \
        {wrap32 (zi (Common.Memdata.size_chunk chunk))})"
  | .BA_addrglobal id ofs =>
      return s!"(\"{← nameOf id}\" + {wrap32 (zi (Lib.Integers.Ptrofs.unsigned ofs))})"
  | .BA_splitlong hi lo => return s!"({← annotArg hi} * 0x100000000 + {← annotArg lo})"
  | .BA_addptr a1 a2 => return s!"({← annotArg a1} + {← annotArg a2})"

/-- `annot_text`: the annotation's bytes with `%%` as `%` and `%n` as the `n`th operand. -/
def annotText (txt : List UInt8) (args : List (builtin_arg preg)) : M (List UInt8) := do
  let isDigit (b : UInt8) := '0'.toNat.toUInt8 ≤ b && b ≤ '9'.toNat.toUInt8
  let pct := '%'.toNat.toUInt8
  let mut out : Array UInt8 := #[]
  let mut rest := txt
  while !rest.isEmpty do
    match rest with
    | b :: b' :: more =>
        if b == pct && b' == pct then
          out := out.push pct
          rest := more
        else if b == pct && isDigit b' && b' != '0'.toNat.toUInt8 then
          let ds := (b' :: more).takeWhile isDigit
          rest := (b' :: more).drop ds.length
          let n := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0
          let text ← match args[n - 1]? with
            | some a => annotArg a
            | none => pure s!"<bad parameter %{n}>"
          out := out ++ text.toUTF8.toList
        else
          out := out.push b
          rest := b' :: more
    | b :: more =>
        out := out.push b
        rest := more
    | [] => pure ()
  return out.toList

/-- OCaml's `%S`: a string literal, with `"`, `\`, `\n`, `\t`, `\r` and `\b` escaped by a
backslash and every other byte outside `' '`..`'~'` as `\ddd` in decimal. Its text is printable
ASCII, so it is a valid comment (`commentOk`). -/
def camlString (bytes : List UInt8) : String :=
  let esc (b : UInt8) : String :=
    match b.toNat with
    | 0x22 => "\\\"" | 0x5c => "\\\\" | 0x0a => "\\n" | 0x09 => "\\t" | 0x0d => "\\r"
    | 0x08 => "\\b"
    | n => if 0x20 ≤ n && n ≤ 0x7e then Char.ofNat n |>.toString
           else String.ofList ('\\' :: (toString (1000 + n)).toList.drop 1)
  "\"" ++ String.join (bytes.map esc) ++ "\""

/-! ## Inline assembly (`PrintAsmaux.print_inline_asm`)

The operand substitution is a Lean adaptation of CompCert's `backend/PrintAsmaux.ml`
(`print_inline_asm`, `print_asm_argument`, `builtin_arg_of_res`) and `x86/TargetPrinter.ml`
(`preg_asm`, `int64_reg_name`, `int32_reg_name`), and carries the INRIA terms with the rest of
this file (`Emit.lean.license`). What CompCert then prints as text is parsed and checked by the
library instead (`inlineAsm`). -/

/-- `TargetPrinter.int64_reg_name`. -/
def int64RegName : ireg → String
  | .RAX => "%rax" | .RBX => "%rbx" | .RCX => "%rcx" | .RDX => "%rdx"
  | .RSI => "%rsi" | .RDI => "%rdi" | .RBP => "%rbp" | .RSP => "%rsp"
  | .R8 => "%r8" | .R9 => "%r9" | .R10 => "%r10" | .R11 => "%r11"
  | .R12 => "%r12" | .R13 => "%r13" | .R14 => "%r14" | .R15 => "%r15"

/-- `TargetPrinter.int32_reg_name`. -/
def int32RegName : ireg → String
  | .RAX => "%eax" | .RBX => "%ebx" | .RCX => "%ecx" | .RDX => "%edx"
  | .RSI => "%esi" | .RDI => "%edi" | .RBP => "%ebp" | .RSP => "%esp"
  | .R8 => "%r8d" | .R9 => "%r9d" | .R10 => "%r10d" | .R11 => "%r11d"
  | .R12 => "%r12d" | .R13 => "%r13d" | .R14 => "%r14d" | .R15 => "%r15d"

/-- `TargetPrinter.preg_asm`: an integer register at 64 bits for `Tlong` and at 32 bits
otherwise (`Tany64` included), a float register as `%xmmN`. -/
def pregAsm (ty : typ) : preg → M String
  | .IR r => return if ty == .Tlong then int64RegName r else int32RegName r
  | .FR r => pregAnnot (.FR r)
  | _ => fail "an inline assembly operand is not an integer or float register"

/-- `PrintAsmaux.print_asm_argument`; `none` where CompCert fails with `bad asm argument`,
which `print_inline_asm` prints as `<bad parameter ...>`. -/
def asmArgument (modifier : String) (ty : typ) : builtin_arg preg → M (Option String)
  | .BA r => some <$> pregAsm ty r
  | .BA_splitlong (.BA hi) (.BA lo) =>
      match modifier with
      | "R" => some <$> pregAsm .Tint hi
      | "Q" => some <$> pregAsm .Tint lo
      | _ => return some ((← pregAsm .Tint hi) ++ ":" ++ (← pregAsm .Tint lo))
  | _ => return none

/-- `PrintAsmaux.builtin_arg_of_res`. -/
def argOfRes : builtin_res preg → M (builtin_arg preg)
  | .BR r => return .BA r
  | .BR_splitlong (.BR hi) (.BR lo) => return .BA_splitlong (.BA hi) (.BA lo)
  | _ => fail "an inline assembly result is not a register"

/-- `print_inline_asm`'s text: the template with `%%` as `%`, and each `%n`, `%Qn` and `%Rn`
(`Str.regexp "%%\\|%[QR]?[0-9]+"`, scanned left to right) as the `n`th operand: the result
first, if the signature has one, then the arguments, each at its signature type. An operand
that does not exist or cannot be printed is `<bad parameter %...>`, as in CompCert. -/
def inlineAsmText (txt : List UInt8) (sg : signature) (args : List (builtin_arg preg))
    (res : builtin_res preg) : M (List UInt8) := do
  let (operands, types) ← match sg.sig_res with
    | .Xvoid => pure (args, proj_sig_args sg)
    | tres => pure ((← argOfRes res) :: args, proj_xtype tres :: proj_sig_args sg)
  let byte (c : Char) : UInt8 := c.toNat.toUInt8
  let isDigit (b : UInt8) := byte '0' ≤ b && b ≤ byte '9'
  let mut out : Array UInt8 := #[]
  let mut rest := txt
  while !rest.isEmpty do
    match rest with
    | b :: more =>
        if b == byte '%' then
          match more with
          | b' :: more' =>
              if b' == byte '%' then
                out := out.push b
                rest := more'
                continue
              -- `[QR]?`, then one or more digits.
              let (modifier, afterMod) :=
                if (b' == byte 'Q' || b' == byte 'R') && (more'.head?.any isDigit) then
                  ([b'], more')
                else ([], more)
              let ds := afterMod.takeWhile isDigit
              if ds.isEmpty then
                out := out.push b
                rest := more
                continue
              rest := afterMod.drop ds.length
              let n := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0
              -- `int_of_string` fails (uncaught in CompCert) beyond OCaml's `max_int`.
              if n ≥ 2 ^ 62 then fail "an inline assembly operand number is out of range"
              let delim : List UInt8 := b :: modifier ++ ds
              let mstr := String.fromUTF8! (ByteArray.mk modifier.toArray)
              let text ← match operands[n]?, types[n]? with
                | some a, some ty => asmArgument mstr ty a
                | _, _ => pure none
              let text := text.getD
                ("<bad parameter " ++ String.fromUTF8! (ByteArray.mk delim.toArray) ++ ">")
              out := out ++ text.toUTF8.toList
          | [] =>
              out := out.push b
              rest := []
        else
          out := out.push b
          rest := more
    | [] => pure ()
  return out.toList

/-- A clobber as CompCert gives it (`C2C.convertAsm` upper-cases them; CompCert accepts the
names of `Machregs.register_names`, `memory` and `cc`), as a GCC clobber name for the
library: lower case, and `st0` (CompCert's name of the x87 top of stack) as `st`. -/
def clobberName (c : String) : String :=
  let c := c.toLower
  if c == "st0" then "st" else c

/-- The register outputs of an inline-asm block: its result register, if any. -/
def asmOutputs : builtin_res preg → List Lib.InlineAsmOutput
  | .BR (.IR r) => [.gpr (reg64 r)]
  | .BR (.FR r) => [.vec (Lib.vectorIndex (mm r))]
  | .BR_splitlong hi lo => asmOutputs hi ++ asmOutputs lo
  | _ => []

/-- `EF_inline_asm`: the template, substituted as `print_inline_asm` does, parsed by the library
into checked instructions, and their writes checked against the result register and the
declared clobbers. Between CompCert's `begin inline assembly` and `end inline assembly`
comments. -/
def inlineAsm (txt : List UInt8) (sg : signature) (clob : List Expand.RocqString)
    (args : List (builtin_arg preg)) (res : builtin_res preg) : M Unit := do
  let text ← inlineAsmText txt sg args res
  let fn := (← get).currentFunction
  let template := camlString txt ++
    (if text == txt then "" else s!" (after operand substitution: {camlString text})")
  let refuse {α} (why : String) : M α :=
    fail s!"inline assembly in function `{fn}` is refused: {why}\n  template: {template}"
  let source ← match String.fromUTF8? (ByteArray.mk text.toArray) with
    | some t => pure t
    | none => refuse "the template is not valid UTF-8"
  let clobbers := clob.map (clobberName ∘ rocqText)
  let items ← match Lib.parseTemplate source clobbers (← read).features with
    | .ok items => pure items
    | .error e => refuse (toString e)
  -- `implicitCc := true`: the status flags are taken as clobbered whether or not `"cc"` is
  -- declared, as GCC does on x86. This is sound because CompCert keeps no flags live across an
  -- inline-asm statement:
  -- * the flags (`CR ZF`, `CF`, `PF`, `SF`, `OF`) are Asm pseudo-registers with no Mach
  --   counterpart (`preg_of` never yields a `CR`), so the register allocator cannot keep a value
  --   in them;
  -- * `Asmgen` translates every Mach instruction on its own, and Asmgenproof's invariant between
  --   two Mach instructions (`agree`) constrains only the Mach registers and `SP`, never a flag:
  --   the code of every Mach instruction is correct whatever the flags on entry, so a flag read
  --   (`jcc`, `setcc`, `cmov` from `Mcond`, `Mop` of a comparison or `Osel`) is of one set by the
  --   same instruction's code. `EF_inline_asm` is a single `Mbuiltin`, so nothing after it reads
  --   flags set before it;
  -- * the Asm semantics of `Pbuiltin` (`exec_step_builtin`) ends with `nextinstr_nf`, which
  --   undefines all five flags for every builtin, inline asm included, whatever
  --   `destroyed_by_builtin` (here `destroyed_by_clobber`, which ignores `"cc"`: it is not a
  --   register name) says; `ExtendedAsm.check_clobbers` accepts `"cc"` and gives it no effect.
  -- The direction flag is not covered: the library checks it separately in either mode. In
  -- either mode a block that reads flags it did not set itself is refused (`flagsInput`).
  match Lib.checkClobbers items (asmOutputs res) clobbers (implicitCc := true) with
  | .ok () => pure ()
  | .error e => refuse (toString e)
  item (.comment "begin inline assembly")
  for i in items do
    for n in Lib.mentions i do mention n
    item i
  item (.comment "end inline assembly")

/-- `label_literal64`. -/
def literal64 (b : UInt64) : M String := do
  match (← get).literal64.find? (·.1 == b) with
  | some (_, l) => return labelName l
  | none =>
      let l ← newLabel
      modify fun s => { s with literal64 := s.literal64.push (b, l) }
      return labelName l

def literal32 (b : UInt32) : M String := do
  match (← get).literal32.find? (·.1 == b) with
  | some (_, l) => return labelName l
  | none =>
      let l ← newLabel
      modify fun s => { s with literal32 := s.literal32.push (b, l) }
      return labelName l

/-- `intconst64`: an immediate if it fits 32 signed bits, else a constant in memory. -/
def intconst64 {w} (n : Lib.Integers.int64) : M (Operand w) := do
  let v := signed64 n
  if -2147483648 ≤ v && v < 2147483648 then return oimm v
  else return omem (ripLabel (← literal64 (bits64 n)))

/-- `symbol_function`: `@PLT` when CompCert prints it (`-fpic`, a non-static symbol), and, in
position-dependent code, for symbols not defined in this object, whose calls `as` relocates
with `R_X86_64_PLT32` whether or not `@PLT` is written. -/
def branchTarget (id : ident) (definedHere : ident → Bool) : M ConstExpr := do
  let s ← symbol id
  let static ← isStatic id
  let plt := if (← read).pic then !static else !definedHere id
  return .sub (if plt then .sym .plt s else .label s) .after_current_instruction

def mask (name : String) : M AddrExpr := do
  modify fun s => { s with needMasks := true }
  mention name
  return ripLabel name

def instruction (definedHere : ident → Bool) (i : instruction) : M Unit := do
  let r64 := gr .W64
  let r32 := gr .W32
  let r16 := gr .W16
  let r8 := gr .W8
  let unsupported (what : String) : M Unit :=
    fail s!"{what} has no lowering to the assembly library"
  match i with
  | .Pmov_rr rd r1 => instr (ins .W64 (.mov (.reg (r64 rd)) (oreg (r64 r1))))
  | .Pmovl_ri rd n => instr (ins .W32 (.mov (.reg (r32 rd)) (oimm (signed32 n))))
  | .Pmovq_ri rd n =>
      let v := signed64 n
      let u := zi (Lib.Integers.Int64.unsigned n)
      if u < 4294967296 then instr (ins .W32 (.mov (.reg (r32 rd)) (oimm u)))
      else instr (ins .W64 (.mov (.reg (r64 rd)) (oimm v)))
  | .Pmov_rs rd id =>
      let s ← symbol id
      instr (ins .W64 (.mov (.reg (r64 rd)) (omem (ripAddr (.sym .got s)))))
  | .Pmovl_rm rd a => instr (ins .W32 (.mov (.reg (r32 rd)) (omem (← addressing a))))
  | .Pmovq_rm rd a | .Pmov_rm_a rd a =>
      instr (ins .W64 (.mov (.reg (r64 rd)) (omem (← addressing a))))
  | .Pmovl_mr a r1 => instr (ins .W32 (.mov (.mem (← addressing a)) (oreg (r32 r1))))
  | .Pmovq_mr a r1 | .Pmov_mr_a a r1 =>
      instr (ins .W64 (.mov (.mem (← addressing a)) (oreg (r64 r1))))
  | .Pmovsd_ff rd r1 => instr (avx (.movapd (.avx (xr rd)) (.avx (xr r1))))
  | .Pmovsd_fi rd n =>
      let l ← literal64 (bits64 (Lib.Floats.Float.to_bits n))
      instr (avx (.movsd (.avx (xr rd)) (.mem (ripLabel l))))
  | .Pmovsd_fm rd a | .Pmovsd_fm_a rd a =>
      instr (avx (.movsd (.avx (xr rd)) (.mem (← addressing a))))
  | .Pmovsd_mf a r1 | .Pmovsd_mf_a a r1 =>
      instr (avx (.movsd (.mem (← addressing a)) (.avx (xr r1))))
  | .Pmovss_fi rd n =>
      let l ← literal32 (bits32 (Lib.Floats.Float32.to_bits n))
      instr (avx (.movss (.avx (xr rd)) (.mem (ripLabel l))))
  | .Pmovss_fm rd a => instr (avx (.movss (.avx (xr rd)) (.mem (← addressing a))))
  | .Pmovss_mf a r1 => instr (avx (.movss (.mem (← addressing a)) (.avx (xr r1))))
  | .Pfldl_m _ | .Pfstpl_m _ | .Pflds_m _ | .Pfstps_m _ => unsupported "an x87 instruction"
  | .Pmovb_mr a r1 => instr (ins .W8 (.mov (.mem (← addressing a)) (oreg (r8 r1))))
  | .Pmovw_mr a r1 => instr (ins .W16 (.mov (.mem (← addressing a)) (oreg (r16 r1))))
  | .Pmovzb_rr rd r1 => instr (ins .W32 (.movzx (.reg (r32 rd)) (.reg (r8 r1))))
  | .Pmovzb_rm rd a =>
      instr (ins .W32 (.movzx (w' := .W8) (.reg (r32 rd)) (.mem (← addressing a))))
  | .Pmovsb_rr rd r1 => instr (ins .W32 (.movsx (.reg (r32 rd)) (.reg (r8 r1))))
  | .Pmovsb_rm rd a =>
      instr (ins .W32 (.movsx (w' := .W8) (.reg (r32 rd)) (.mem (← addressing a))))
  | .Pmovzw_rr rd r1 => instr (ins .W32 (.movzx (.reg (r32 rd)) (.reg (r16 r1))))
  | .Pmovzw_rm rd a =>
      instr (ins .W32 (.movzx (w' := .W16) (.reg (r32 rd)) (.mem (← addressing a))))
  | .Pmovsw_rr rd r1 => instr (ins .W32 (.movsx (.reg (r32 rd)) (.reg (r16 r1))))
  | .Pmovsw_rm rd a =>
      instr (ins .W32 (.movsx (w' := .W16) (.reg (r32 rd)) (.mem (← addressing a))))
  | .Pmovzl_rr rd r1 => instr (ins .W32 (.mov (.reg (r32 rd)) (oreg (r32 r1))))
  | .Pmovsl_rr rd r1 => instr (ins .W64 (.movsx (.reg (r64 rd)) (.reg (r32 r1))))
  | .Pmovls_rr _ => pure ()
  | .Pcvtsd2ss_ff rd r1 => instr (avx (.cvtsd2ss (xr rd) (.avx (xr r1))))
  | .Pcvtss2sd_ff rd r1 => instr (avx (.cvtss2sd (xr rd) (.avx (xr r1))))
  | .Pcvttsd2si_rf rd r1 => instr (avx (.cvttsd2si .W32 (r32 rd) (.avx (xr r1))))
  | .Pcvtsi2sd_fr rd r1 => instr (avx (.cvtsi2sd .W32 (xr rd) (.reg (r32 r1))))
  | .Pcvttss2si_rf rd r1 => instr (avx (.cvttss2si .W32 (r32 rd) (.avx (xr r1))))
  | .Pcvtsi2ss_fr rd r1 => instr (avx (.cvtsi2ss .W32 (xr rd) (.reg (r32 r1))))
  | .Pcvttsd2sl_rf rd r1 => instr (avx (.cvttsd2si .W64 (r64 rd) (.avx (xr r1))))
  | .Pcvtsl2sd_fr rd r1 => instr (avx (.cvtsi2sd .W64 (xr rd) (.reg (r64 r1))))
  | .Pcvttss2sl_rf rd r1 => instr (avx (.cvttss2si .W64 (r64 rd) (.avx (xr r1))))
  | .Pcvtsl2ss_fr rd r1 => instr (avx (.cvtsi2ss .W64 (xr rd) (.reg (r64 r1))))
  | .Pleal rd a =>
      let aw := if hasRegisters a then Width.W32 else .W64
      instr (.regular aw .W32 (.lea (r32 rd) (← addressing a)) false)
  | .Pleaq rd a => instr (ins .W64 (.lea (r64 rd) (← addressing a)))
  | .Pnegl rd => instr (ins .W32 (.neg (.reg (r32 rd))))
  | .Pnegq rd => instr (ins .W64 (.neg (.reg (r64 rd))))
  | .Paddl_ri rd n => instr (ins .W32 (.add (.reg (r32 rd)) (oimm (signed32 n))))
  | .Paddq_ri rd n => instr (ins .W64 (.add (.reg (r64 rd)) (← intconst64 n)))
  | .Psubl_rr rd r1 => instr (ins .W32 (.sub (.reg (r32 rd)) (oreg (r32 r1))))
  | .Psubq_rr rd r1 => instr (ins .W64 (.sub (.reg (r64 rd)) (oreg (r64 r1))))
  | .Pimull_rr rd r1 => instr (ins .W32 (.imul none (.reg (r32 rd)) (oreg (r32 r1))))
  | .Pimulq_rr rd r1 => instr (ins .W64 (.imul none (.reg (r64 rd)) (oreg (r64 r1))))
  | .Pimull_ri rd n => instr (ins .W32 (.imul none (.reg (r32 rd)) (oimm (signed32 n))))
  | .Pimulq_ri rd n => instr (ins .W64 (.imul none (.reg (r64 rd)) (← intconst64 n)))
  | .Pimull_r r1 => instr (ins .W32 (.imul1 (.reg (r32 r1))))
  | .Pimulq_r r1 => instr (ins .W64 (.imul1 (.reg (r64 r1))))
  | .Pmull_r r1 => instr (ins .W32 (.mul (.reg (r32 r1))))
  | .Pmulq_r r1 => instr (ins .W64 (.mul (.reg (r64 r1))))
  | .Pcltd => instr (ins .W32 .cwd)
  | .Pcqto => instr (ins .W64 .cwd)
  | .Pdivl r1 => instr (ins .W32 (.div (.reg (r32 r1))))
  | .Pdivq r1 => instr (ins .W64 (.div (.reg (r64 r1))))
  | .Pidivl r1 => instr (ins .W32 (.idiv (.reg (r32 r1))))
  | .Pidivq r1 => instr (ins .W64 (.idiv (.reg (r64 r1))))
  | .Pandl_rr rd r1 => instr (ins .W32 (.and (.reg (r32 rd)) (oreg (r32 r1))))
  | .Pandq_rr rd r1 => instr (ins .W64 (.and (.reg (r64 rd)) (oreg (r64 r1))))
  | .Pandl_ri rd n => instr (ins .W32 (.and (.reg (r32 rd)) (oimm (signed32 n))))
  | .Pandq_ri rd n => instr (ins .W64 (.and (.reg (r64 rd)) (← intconst64 n)))
  | .Porl_rr rd r1 => instr (ins .W32 (.or (.reg (r32 rd)) (oreg (r32 r1))))
  | .Porq_rr rd r1 => instr (ins .W64 (.or (.reg (r64 rd)) (oreg (r64 r1))))
  | .Porl_ri rd n => instr (ins .W32 (.or (.reg (r32 rd)) (oimm (signed32 n))))
  | .Porq_ri rd n => instr (ins .W64 (.or (.reg (r64 rd)) (← intconst64 n)))
  | .Pxorl_r rd => instr (ins .W32 (.xor (.reg (r32 rd)) (oreg (r32 rd))))
  | .Pxorq_r rd => instr (ins .W64 (.xor (.reg (r64 rd)) (oreg (r64 rd))))
  | .Pxorl_rr rd r1 => instr (ins .W32 (.xor (.reg (r32 rd)) (oreg (r32 r1))))
  | .Pxorq_rr rd r1 => instr (ins .W64 (.xor (.reg (r64 rd)) (oreg (r64 r1))))
  | .Pxorl_ri rd n => instr (ins .W32 (.xor (.reg (r32 rd)) (oimm (signed32 n))))
  | .Pxorq_ri rd n => instr (ins .W64 (.xor (.reg (r64 rd)) (← intconst64 n)))
  | .Pnotl rd => instr (ins .W32 (.not (.reg (r32 rd))))
  | .Pnotq rd => instr (ins .W64 (.not (.reg (r64 rd))))
  | .Psall_rcl rd => instr (ins .W32 (.shl (.reg (r32 rd)) .cl))
  | .Psalq_rcl rd => instr (ins .W64 (.shl (.reg (r64 rd)) .cl))
  | .Psall_ri rd n => instr (ins .W32 (.shl (.reg (r32 rd)) (.imm8 (i64 (signed32 n)))))
  | .Psalq_ri rd n => instr (ins .W64 (.shl (.reg (r64 rd)) (.imm8 (i64 (signed32 n)))))
  | .Pshrl_rcl rd => instr (ins .W32 (.shr (.reg (r32 rd)) .cl))
  | .Pshrq_rcl rd => instr (ins .W64 (.shr (.reg (r64 rd)) .cl))
  | .Pshrl_ri rd n => instr (ins .W32 (.shr (.reg (r32 rd)) (.imm8 (i64 (signed32 n)))))
  | .Pshrq_ri rd n => instr (ins .W64 (.shr (.reg (r64 rd)) (.imm8 (i64 (signed32 n)))))
  | .Psarl_rcl rd => instr (ins .W32 (.sar (.reg (r32 rd)) .cl))
  | .Psarq_rcl rd => instr (ins .W64 (.sar (.reg (r64 rd)) .cl))
  | .Psarl_ri rd n => instr (ins .W32 (.sar (.reg (r32 rd)) (.imm8 (i64 (signed32 n)))))
  | .Psarq_ri rd n => instr (ins .W64 (.sar (.reg (r64 rd)) (.imm8 (i64 (signed32 n)))))
  | .Pshld_ri rd r1 n =>
      instr (ins .W32 (.shld (.reg (r32 rd)) (r32 r1) (.imm8 (i64 (signed32 n)))))
  | .Prorl_ri rd n => instr (ins .W32 (.ror (.reg (r32 rd)) (.imm8 (i64 (signed32 n)))))
  | .Prorq_ri rd n => instr (ins .W64 (.ror (.reg (r64 rd)) (.imm8 (i64 (signed32 n)))))
  | .Pcmpl_rr r1 r2 => instr (ins .W32 (.cmp (.reg (r32 r1)) (oreg (r32 r2))))
  | .Pcmpq_rr r1 r2 => instr (ins .W64 (.cmp (.reg (r64 r1)) (oreg (r64 r2))))
  | .Pcmpl_ri r1 n => instr (ins .W32 (.cmp (.reg (r32 r1)) (oimm (signed32 n))))
  | .Pcmpq_ri r1 n => instr (ins .W64 (.cmp (.reg (r64 r1)) (← intconst64 n)))
  | .Ptestl_rr r1 r2 => instr (ins .W32 (.test (.reg (r32 r1)) (oreg (r32 r2))))
  | .Ptestq_rr r1 r2 => instr (ins .W64 (.test (.reg (r64 r1)) (oreg (r64 r2))))
  | .Ptestl_ri r1 n => instr (ins .W32 (.test (.reg (r32 r1)) (oimm (signed32 n))))
  | .Ptestq_ri _ _ =>
      unsupported "Ptestq_ri (CompCert prints it as testl with a 64-bit register, which as rejects)"
  | .Pcmov c rd r1 => instr (ins .W64 (.cmovcc (cc c) (r64 rd) (.reg (r64 r1))))
  | .Psetcc c rd =>
      instr (ins .W8 (.setcc (cc c) (.reg (r8 rd))))
      instr (ins .W32 (.movzx (.reg (r32 rd)) (.reg (r8 rd))))
  | .Paddd_ff rd r1 => instr (avx (.addsd (xr rd) (.avx (xr r1))))
  | .Psubd_ff rd r1 => instr (avx (.subsd (xr rd) (.avx (xr r1))))
  | .Pmuld_ff rd r1 => instr (avx (.mulsd (xr rd) (.avx (xr r1))))
  | .Pdivd_ff rd r1 => instr (avx (.divsd (xr rd) (.avx (xr r1))))
  | .Pnegd rd => instr (avx (.xorpd (.avx (xr rd)) (.mem (← mask "__negd_mask"))))
  | .Pabsd rd => instr (avx (.andpd (.avx (xr rd)) (.mem (← mask "__absd_mask"))))
  | .Pcomisd_ff r1 r2 => instr (avx (.comisd (xr r1) (.avx (xr r2))))
  | .Pxorpd_f rd => instr (avx (.xorpd (.avx (xr rd)) (.avx (xr rd))))
  | .Padds_ff rd r1 => instr (avx (.addss (xr rd) (.avx (xr r1))))
  | .Psubs_ff rd r1 => instr (avx (.subss (xr rd) (.avx (xr r1))))
  | .Pmuls_ff rd r1 => instr (avx (.mulss (xr rd) (.avx (xr r1))))
  | .Pdivs_ff rd r1 => instr (avx (.divss (xr rd) (.avx (xr r1))))
  | .Pnegs rd => instr (avx (.xorpd (.avx (xr rd)) (.mem (← mask "__negs_mask"))))
  | .Pabss rd => instr (avx (.andpd (.avx (xr rd)) (.mem (← mask "__abss_mask"))))
  | .Pcomiss_ff r1 r2 => instr (avx (.comiss (xr r1) (.avx (xr r2))))
  -- CompCert prints `Pxorps_f` as `xorpd`.
  | .Pxorps_f rd => instr (avx (.xorpd (.avx (xr rd)) (.avx (xr rd))))
  | .Pjmp_l l =>
      let l ← translLabel l
      instr (ins .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)) false))
  | .Pjmp_s f _ => instr (ins .W64 (.jmp (.rel (← branchTarget f definedHere)) false))
  | .Pjmp_r r _ => instr (ins .W64 (.jmp (.reg (r64 r)) false))
  | .Pjcc c l => instr (ins .W64 (.jcc (cc c) (← translLabel l)))
  | .Pjcc2 c1 c2 l =>
      let l ← translLabel l
      let l' := labelName (← newLabel)
      instr (ins .W64 (.jcc (negCc c1) l'))
      instr (ins .W64 (.jcc (cc c2) l))
      labelItem l'
  | .Pjmptbl r tbl =>
      let l ← newLabel
      modify fun s => { s with jumptables := (l, tbl) :: s.jumptables }
      let (tmp1, tmp2) := if r == .RAX then (ireg.RDX, ireg.RAX) else (.RAX, .RDX)
      instr (ins .W64 (.lea (r64 tmp1) (ripLabel (labelName l))))
      instr (ins .W64 (.movsx (w' := .W32) (.reg (r64 tmp2))
        (.mem { base := some (.reg (reg64 tmp1)), idx := some ⟨reg64 r, .W32⟩ })))
      instr (ins .W64 (.add (.reg (r64 tmp1)) (oreg (r64 tmp2))))
      instr (ins .W64 (.jmp (.reg (r64 tmp1)) false))
  | .Pcall_s f _ => instr (ins .W64 (.call (.rel (← branchTarget f definedHere)) false))
  | .Pcall_r r _ => instr (ins .W64 (.call (.reg (r64 r)) false))
  | .Pret => instr (ins .W64 .ret)
  | .Padcl_ri rd n => instr (ins .W32 (.adc (.reg (r32 rd)) (oimm (signed32 n))))
  | .Padcl_rr rd r2 => instr (ins .W32 (.adc (.reg (r32 rd)) (oreg (r32 r2))))
  | .Paddl_mi a n => instr (ins .W32 (.add (.mem (← addressing a)) (oimm (signed32 n))))
  | .Paddl_rr rd r2 => instr (ins .W32 (.add (.reg (r32 rd)) (oreg (r32 r2))))
  | .Pbsfl rd r1 => instr (ins .W32 (.bsf (r32 rd) (.reg (r32 r1))))
  | .Pbsfq rd r1 => instr (ins .W64 (.bsf (r64 rd) (.reg (r64 r1))))
  | .Pbsrl rd r1 => instr (ins .W32 (.bsr (r32 rd) (.reg (r32 r1))))
  | .Pbsrq rd r1 => instr (ins .W64 (.bsr (r64 rd) (.reg (r64 r1))))
  | .Pbswap64 rd => instr (ins .W64 (.bswap (r64 rd)))
  | .Pbswap32 rd => instr (ins .W32 (.bswap (r32 rd)))
  | .Pbswap16 rd => instr (ins .W16 (.rol (.reg (r16 rd)) (.imm8 (i64 8))))
  | .Pcfi_adjust n => item (.cfi (.adjustCfaOffset (signed32 n)))
  -- The FMA3 scalar double forms. CompCert prints `Pfmadd132 res a1 a2` as
  -- `vfmadd132sd a2, a1, res` (AT&T order), Kraken's `vfmadd132sd res a1 a2`. They need the
  -- CPU feature `fma`, which `target` enables.
  | .Pfmadd132 rd r1 r2 => instr (avx (.vfmadd132sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfmadd213 rd r1 r2 => instr (avx (.vfmadd213sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfmadd231 rd r1 r2 => instr (avx (.vfmadd231sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfmsub132 rd r1 r2 => instr (avx (.vfmsub132sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfmsub213 rd r1 r2 => instr (avx (.vfmsub213sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfmsub231 rd r1 r2 => instr (avx (.vfmsub231sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmadd132 rd r1 r2 => instr (avx (.vfnmadd132sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmadd213 rd r1 r2 => instr (avx (.vfnmadd213sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmadd231 rd r1 r2 => instr (avx (.vfnmadd231sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmsub132 rd r1 r2 => instr (avx (.vfnmsub132sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmsub213 rd r1 r2 => instr (avx (.vfnmsub213sd (xr rd) (xr r1) (.avx (xr r2))))
  | .Pfnmsub231 rd r1 r2 => instr (avx (.vfnmsub231sd (xr rd) (xr r1) (.avx (xr r2))))
  -- CompCert's `__builtin_fmax`/`fmin` are raw `maxsd`/`minsd` (the second operand on a NaN or
  -- equal operands, `x86/Builtins1.v`), not C11 `fmax`/`fmin`, so the library's `Builtin.minmax`
  -- blocks, which are C11's, would change the semantics, not only the bytes. Likewise the unsigned
  -- conversions stay CompCert's, made by instruction selection: the 32-bit ones are
  -- `movl; cvtsi2sdq` and `cvttsd2si` into a 64-bit register, the same instructions as the
  -- library's `u32ToFloat` and `floatToU32`, and the 64-bit ones are calls to
  -- `__compcert_i64_utod` and its family, which the library's `u64ToFloat`/`floatToU64` blocks
  -- could only replace by a change to selection (and to the objects).
  | .Pmaxsd rd r2 => instr (avx (.maxsd (xr rd) (.avx (xr r2))))
  | .Pminsd rd r2 => instr (avx (.minsd (xr rd) (.avx (xr r2))))
  | .Pmovb_rm rd a => instr (ins .W8 (.mov (.reg (r8 rd)) (omem (← addressing a))))
  | .Pmovq_rf rd r1 => instr (avx (.movOut .W64 (.reg (r64 rd)) (xr r1)))
  | .Pmovsq_mr a rs => instr (avx (.movOut .W64 (.mem (← addressing a)) (xr rs)))
  | .Pmovsq_rm rd a => instr (avx (.movIn .W64 (xr rd) (.mem (← addressing a))))
  | .Pmovsb => instr (ins .W8 (.movs false))
  | .Pmovsw => instr (ins .W16 (.movs false))
  | .Pmovw_rm rd a => instr (ins .W16 (.mov (.reg (r16 rd)) (omem (← addressing a))))
  | .Pnop => instr (ins .W64 (.nop 1))
  | .Prep_movsl => instr (ins .W32 (.movs true))
  | .Psbbl_rr rd r2 => instr (ins .W32 (.sbb (.reg (r32 rd)) (oreg (r32 r2))))
  | .Psqrtsd rd r1 => instr (avx (.sqrtsd (xr rd) (.avx (xr r1))))
  | .Psubl_ri rd n => instr (ins .W32 (.sub (.reg (r32 rd)) (oimm (signed32 n))))
  | .Psubq_ri rd n => instr (ins .W64 (.sub (.reg (r64 rd)) (← intconst64 n)))
  | .Plabel l => labelItem (← translLabel l)
  | .Pallocframe .. | .Pfreeframe .. => fail "a frame pseudo-instruction survived expansion"
  | .Pbuiltin ef args res =>
      match ef with
      | .EF_annot kind txt _ =>
          match posToNat kind with
          -- A comment in CompCert's output (`# annotation: "..."`); nothing in the object.
          | 1 =>
              let text ← annotText (Expand.rocqBytes txt) args
              item (.comment s!"annotation: {camlString text}")
          | 2 => unsupported "an aiT annotation (__builtin_ais_annot)"
          | _ => fail "invalid annotation kind"
      | .EF_debug kind _ _ =>
          if posToNat kind == 1 then unsupported "a debug line annotation (-g)" else pure ()
      | .EF_inline_asm txt sg clob => inlineAsm (Expand.rocqBytes txt) sg clob args res
      | _ => fail "a builtin survived expansion"

/-! ## Functions and variables -/

def sectionsOf (id : ident) : M (List SectionSpec) := do
  return ((← declOf id).map (·.sections)).getD []

/-- `emit_constants`: the literal pools of the function just printed. -/
def emitConstants (lit : SectionSpec) : M Unit := do
  let s ← get
  unless s.literal64.isEmpty do
    section' (withSize 8 lit)
    align 8
    for (b, l) in s.literal64.qsort (fun a b => a.2 < b.2) do
      labelItem (labelName l)
      item (VerifiedAsm.Item.float64Bits b)
  unless s.literal32.isEmpty do
    section' (withSize 4 lit)
    align 4
    for (b, l) in s.literal32.qsort (fun a b => a.2 < b.2) do
      labelItem (labelName l)
      item (VerifiedAsm.Item.float32Bits b)
  modify fun s => { s with literal64 := #[], literal32 := #[] }

/-- `print_jumptable`. -/
def emitJumptables (sec : SectionSpec) : M Unit := do
  let tables := (← get).jumptables
  unless tables.isEmpty do
    section' sec
    align 4
    for (l, tbl) in tables do
      labelItem (labelName l)
      for (target, k) in tbl.zipIdx do
        item (Lib.symPcRel32 (← translLabel target) (Int64.ofNat (4 * k)))
    modify fun s => { s with jumptables := [] }

/-- `print_function`. Returns the function's end label. -/
def emitFunction (definedHere : ident → Bool) (id : ident) (f : function) : M String := do
  modify fun s => { s with labels := {} }
  let (textSec, lit, jmptbl) ← match ← sectionsOf id with
    | [t, l, j] => pure (t, l, j)
    | _ => pure (SectionSpec.text, SectionSpec.literal 0, SectionSpec.jumptable)
  section' textSec
  align 16
  let n ← symbol id
  modify fun s => { s with currentFunction := n }
  labelItem n
  item (.cfi .startproc)
  let body : List X86.Asm.instruction := f.fn_code
  for i in body do instruction definedHere i
  item (.cfi .endproc)
  let k := (← get).functionCount
  modify fun s => { s with functionCount := k + 1 }
  let endLabel := s!".Lfunction_end{k}"
  labelItem endLabel
  emitConstants lit
  emitJumptables jmptbl
  return endLabel

def initItems (d : init_data) : M (List Lib.Item) := do
  let le (n : Nat) (v : Int) := [VerifiedAsm.Item.bytes (VerifiedAsm.Item.leBytes n v)]
  match d with
  | .Init_int8 n => return le 1 (zi (Lib.Integers.Int.unsigned n))
  | .Init_int16 n => return le 2 (zi (Lib.Integers.Int.unsigned n))
  | .Init_int32 n => return le 4 (zi (Lib.Integers.Int.unsigned n))
  | .Init_int64 n => return le 8 (zi (Lib.Integers.Int64.unsigned n))
  | .Init_float32 f => return [VerifiedAsm.Item.float32Bits (bits32 (Lib.Floats.Float32.to_bits f))]
  | .Init_float64 f => return [VerifiedAsm.Item.float64Bits (bits64 (Lib.Floats.Float.to_bits f))]
  | .Init_space n => return if zi n > 0 then [VerifiedAsm.Item.zero (zi n).toNat] else []
  | .Init_addrof s ofs =>
      let s ← symbol s
      return [Lib.symAbs 8 s (Int64.ofInt (zi (Lib.Integers.Ptrofs.signed ofs)))]

/-- How a variable is defined in the object. -/
inductive VarKind where
  | atLabel (size : Nat) (log2Align : Nat)
  | common (size align : Nat)

/-- `print_var`. -/
def emitVariable (id : ident) (v : globvar Unit) : M (Option VarKind) := do
  if v.gvar_init.isEmpty then return none
  let sec := match ← sectionsOf id with
    | [s] => s
    | _ => .data .init
  let al := ((← declOf id).bind Declaration.alignment).getD 8
  match sectionName (← read).common sec with
  | .error e => fail e
  | .ok (some name) =>
      startSection name
      align al
      let n ← symbol id
      labelItem n
      for d in v.gvar_init do
        for i in ← initItems d do item i
      return some (.atLabel (zi (init_data_list_size v.gvar_init)).toNat (log2 al))
  | .ok none =>
      -- `print_comm_symb`: the `.comm` (after `.local` for a static symbol) where CompCert
      -- prints it, in definition order and in whatever section is current, which `.comm` does
      -- not depend on (`Item.comm`). Before any section, `as` is in `.text`.
      let [.Init_space sz] := v.gvar_init | fail "a common symbol must be uninitialised"
      let n ← symbol id
      if (← get).sections.isEmpty then startSection .text
      item (.comm n)
      return some (.common (zi sz).toNat al)

/-- `print_epilogue`: the masks of `Pnegd`, `Pabsd`, `Pnegs` and `Pabss`. -/
def emitMasks : M Unit := do
  if (← get).needMasks then
    section' (.literal 16)
    align 16
    let words (ws : List Int) (n : Nat) : Lib.Item :=
      VerifiedAsm.Item.bytes (ws.foldl (fun b w => b ++ VerifiedAsm.Item.leBytes n w) ByteArray.empty)
    mention "__negd_mask"; labelItem "__negd_mask"; item (words [0x8000000000000000, 0] 8)
    mention "__absd_mask"; labelItem "__absd_mask"; item (words [0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF] 8)
    mention "__negs_mask"; labelItem "__negs_mask"; item (words [0x80000000, 0, 0, 0] 4)
    mention "__abss_mask"; labelItem "__abss_mask"; item (words [0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF] 4)

def masks : List String := ["__negd_mask", "__absd_mask", "__negs_mask", "__abss_mask"]

/-- `atom_is_iso_inline_definition`: a C99 inline definition, which is not printed. -/
def isIsoInline (id : ident) : M Bool := do
  return (← declOf id).any fun d => d.storage == .default && d.inline == .inline

/-- What a printed definition is. -/
inductive Defined where
  | fn (endLabel : String)
  | var (k : VarKind)

def symbolOf (n : String) (b : VerifiedAsm.Binding) (t : VerifiedAsm.SymType)
    (d : Option VerifiedAsm.Definition) : Lib.Symbol :=
  VerifiedAsm.Symbol.mk n b .default t d

/-- `print_program`: the library program for an expanded CompCert program. -/
def emitProgram (p : program) : M Lib.Program := do
  -- The functions this object defines.
  let mut printed : Std.HashSet Nat := {}
  for (id, d) in p.prog_defs do
    if let .Gfun (.Internal _) := d then
      unless ← isIsoInline id do printed := printed.insert (posToNat id)
  let definedHere (id : ident) := printed.contains (posToNat id)
  let mut defined : Std.HashMap String (ident × Defined) := {}
  -- The variables declared but not defined here (`extern`): undefined symbols of type `object`,
  -- which the library lets non-PIC code reach directly, through a copy relocation if a shared
  -- library defines them (`Symbol.copyable`, `Target.assumeCopyRelocs`). `as` gives an
  -- undefined symbol no type, and the library prints `.type` only for defined symbols, so the
  -- object is the same. Functions defined elsewhere stay untyped, as CompCert leaves them
  -- (`STT_NOTYPE`). Non-PIC code takes their address with a PC-relative `leaq f(%rip)` alone,
  -- which `ld` resolves to an ordinary, non-canonical PLT entry when a shared library defines
  -- `f`; the library refuses it (`preemptibleDirect`). `Target.assumeCanonicalPlt` would not
  -- accept it either (CompCert makes no absolute reference that forces a canonical entry), and
  -- it needs the imports typed `function`, which it then prints `STT_FUNC` (`typedImports`):
  -- a different object. So it stays off.
  let mut externData : Std.HashSet String := {}
  for (id, d) in p.prog_defs do
    match d with
    | .Gfun (.Internal f) =>
        if definedHere id then
          let e ← emitFunction definedHere id f
          defined := defined.insert (← nameOf id) (id, .fn e)
    | .Gfun (.External _) => pure ()
    | .Gvar v =>
        if let some k ← emitVariable id v then
          defined := defined.insert (← nameOf id) (id, .var k)
        else externData := externData.insert (← nameOf id)
  emitMasks
  let s ← get
  let mut symbols : Array Lib.Symbol := #[]
  for n in s.mentions do
    let sym : Lib.Symbol ← if masks.contains n then
        pure (symbolOf n .local .notype (some (.atLabel (.bytes 0))))
      else match defined[n]? with
        | some (id, d) => do
            let b := if ← isStatic id then VerifiedAsm.Binding.local else .global
            pure (match d with
              | .fn e => symbolOf n b .«function» (some (.atLabel (.untilLabel e) 4))
              | .var (.atLabel size al) => symbolOf n b .object (some (.atLabel (.bytes size) al))
              | .var (.common size al) => symbolOf n b .object (some (.common size al)))
        | none => pure (symbolOf n .global (if externData.contains n then .object else .notype) none)
    symbols := symbols.push sym
  return { sections := s.sections.toList.map fun f => { name := f.name, items := f.items.toList },
           symbols := symbols.toList }

def run (c : Config) (p : program) : Except String Lib.Program := do
  let (prog, _) ← (emitProgram p).run c |>.run {}
  return prog

end CompCert4LeanAsm.Emit
