import X86Asm.Interface
import X86Asm.InlineAsm

/-!
# The assembly library, as this package uses it

Every module of `CompCert4LeanAsm` reaches lean-verified-asm (`X86Asm`, `VerifiedAsm`) and
Kraken through this file only. The library is reorganising its modules (its milestone 13), so
an import or namespace change upstream should need an edit here and nowhere else.
-/

namespace CompCert4LeanAsm.Lib

/-- An x86-64 assembly program of the library. -/
abbrev Program := X86Asm.Program
abbrev Item := X86Asm.Item
abbrev Section := X86Asm.Section
abbrev SectionName := VerifiedAsm.SectionName
abbrev SectionFlags := VerifiedAsm.SectionFlags
abbrev Symbol := VerifiedAsm.Symbol
abbrev CfiDirective := VerifiedAsm.CfiDirective
abbrev CodeModel := VerifiedAsm.CodeModel
abbrev Target := X86Asm.Target
abbrev Error := X86Asm.Error
abbrev CheckedProgram := X86Asm.CheckedProgram

/-- Kraken's x86-64 instructions and operands. -/
abbrev Instr := _root_.Instr
abbrev ConstExpr := _root_.ConstExpr
abbrev AddrExpr := _root_.AddrExpr

def symAbs := X86Asm.Item.symAbs
def symPcRel32 := X86Asm.Item.symPcRel32

/-- Run every checker of the library for `t`. -/
def check (t : Target) (p : Program) : Except (Array Error) CheckedProgram := X86Asm.check t p

/-- GNU `as` source for a checked program, with each symbol's declarations just before the
first item that mentions it (`PrintOptions.declsAtUse`), as CompCert places them. -/
def print (c : CheckedProgram) : String := X86Asm.print c { declsAtUse := true }

/-- The optional CPU features instructions may use. -/
abbrev FeatureSet := X86Asm.FeatureSet

/-! ### Inline assembly -/

/-- A refusal of `parseTemplate`: its position in the template, the statement and the reason. -/
abbrev InlineAsmError := X86Asm.InlineAsm.Error
/-- A declared register output of an inline-asm block. -/
abbrev InlineAsmOutput := X86Asm.InlineAsm.Output
abbrev ClobberCheckError := X86Asm.InlineAsm.ClobberCheckError

/-- A GNU extended inline-asm template, after operand substitution, as checked instructions in
the current section, or a refusal. `clobbers` are GCC clobber names (lower case). -/
def parseTemplate (template : String) (clobbers : List String) (features : FeatureSet) :
    Except InlineAsmError (Array Item) :=
  X86Asm.InlineAsm.parseTemplate template clobbers features

/-- The instructions' writes against the declared outputs and clobbers. With `implicitCc`, a
status-flag write needs no `"cc"` clobber (sound only for a compiler that keeps no flags live
across the block). -/
def checkClobbers (items : Array Item) (outputs : List InlineAsmOutput) (clobbers : List String)
    (implicitCc : Bool) : Except ClobberCheckError Unit :=
  X86Asm.InlineAsm.checkClobbers items outputs clobbers implicitCc

/-- The vector register number of an `xmm` register. -/
def vectorIndex (r : _root_.RegMm) : Nat := X86Asm.InlineAsm.mmIndex r

/-- The names an item mentions, in order. -/
def mentions (i : Item) : List String := VerifiedAsm.Print.mentions i

/-- The ELF object the library writes directly for a checked program. -/
def encodeObject (c : CheckedProgram) : Except Error ByteArray := X86Asm.encodeObject c

end CompCert4LeanAsm.Lib
