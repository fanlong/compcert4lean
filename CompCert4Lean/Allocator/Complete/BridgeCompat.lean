import CompCert4Lean.Allocator.TargetConstraints
import CompCert4Lean.X86.Asm

/-!
# The bridge's builtin compatibility check

After Asmgen, the OCaml bridge (`bridge/bridge.ml`, `check_builtin` and
`check_program_compatibility`) checks every `Pbuiltin` before CompCert's
`Asmexpand` expands it. It rejects operand shapes the expansion cannot handle.
This file restates that check in Lean, clause for clause, as
`builtinCompatible` and `asmProgramCompatible`.

Whole-pipeline acceptance additionally needs `asmProgramCompatible` of
Asmgen's output. It is a hypothesis here, checked on allocator output by
`--allocator-report`. Its fixed-register clause is the allocator's
`builtinConstraints` (CompCert's `mregs_for_builtin`; the 32-bit `bswap64`
case does not apply on x86-64). The other clauses restrict operand shapes
that come from Selection (address and annotation operands) or depend on
where the allocator puts builtin arguments.
-/

namespace CompCert4Lean.Allocator.Complete.BridgeCompat

open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Asm
open CompCert4Lean.X86.Machregs

abbrev Arg := builtin_arg preg
abbrev Res := builtin_res preg

def isIR : preg → Bool
  | .IR _ => true
  | _ => false

def isFR : preg → Bool
  | .FR _ => true
  | _ => false

def supportedAddressArg : Arg → Bool
  | .BA (.IR _) => true
  | .BA_addrstack _ | .BA_addrglobal _ _ => true
  | .BA_addptr (.BA (.IR _)) (.BA_int _)
  | .BA_addptr (.BA (.IR _)) (.BA_long _) => true
  | _ => false

def addressMentions (r : ireg) : Arg → Bool
  | .BA (.IR c) => c == r
  | .BA_addptr (.BA (.IR c)) _ => c == r
  | _ => false

def addressIsExact (r : ireg) : Arg → Bool
  | .BA (.IR c) => c == r
  | _ => false

def supportedAnnotationArg : Arg → Bool
  | .BA (.IR _) | .BA (.FR _) => true
  | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _ => true
  | .BA_loadstack _ _ | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => true
  | .BA _ => false
  | .BA_splitlong hi lo | .BA_addptr hi lo =>
      supportedAnnotationArg hi && supportedAnnotationArg lo

def intChunk : memory_chunk → Bool
  | .Mbool | .Mint8signed | .Mint8unsigned | .Mint16signed | .Mint16unsigned
  | .Mint32 | .Mint64 => true
  | _ => false

def floatChunk : memory_chunk → Bool
  | .Mfloat32 | .Mfloat64 => true
  | _ => false

def supportedVloadResult (chunk : memory_chunk) : Res → Bool
  | .BR (.IR _) => intChunk chunk
  | .BR (.FR _) => floatChunk chunk
  | .BR_splitlong (.BR (.IR _)) (.BR (.IR _)) => chunk == .Mint64
  | _ => false

def argumentRegisters : Arg → List preg
  | .BA r => [r]
  | .BA_splitlong a b | .BA_addptr a b => argumentRegisters a ++ argumentRegisters b
  | _ => []

def resultRegisters : Res → List preg
  | .BR r => [r]
  | .BR_splitlong a b => resultRegisters a ++ resultRegisters b
  | .BR_none => []

def satisfiesConstraints : List preg → List (Option mreg) → Bool
  | _, [] | [], _ => true
  | r :: rest, c :: cs =>
      (match c with
        | none => true
        | some expected => r == preg_of expected) && satisfiesConstraints rest cs

def nodup : List preg → Bool
  | [] => true
  | r :: rest => !rest.contains r && nodup rest

def named (name : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string)
    (names : List String) : Bool :=
  names.any (stringEqual name)

def supportedInline (name : CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string)
    (args : List Arg) (res : Res) : Bool :=
  let unary := ["__builtin_bswap", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64",
    "__builtin_clz", "__builtin_clzl", "__builtin_clzll",
    "__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll",
    "__builtin_read16_reversed", "__builtin_read32_reversed"]
  (named name unary && match args, res with
    | [.BA (.IR _)], .BR (.IR _) => true
    | _, _ => false) ||
  (named name ["__builtin_clzll", "__builtin_ctzll"] && match args, res with
    | [.BA_splitlong (.BA (.IR _)) (.BA (.IR _))], .BR (.IR _) => true
    | _, _ => false) ||
  (named name ["__builtin_bswap64"] && match args, res with
    | [.BA_splitlong (.BA (.IR .RAX)) (.BA (.IR .RDX))],
      .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
    | _, _ => false) ||
  (named name ["__builtin_fsqrt", "__builtin_sqrt"] && match args, res with
    | [.BA (.FR _)], .BR (.FR _) => true
    | _, _ => false) ||
  (named name ["__builtin_fmadd", "__builtin_fmsub", "__builtin_fnmadd", "__builtin_fnmsub"] &&
    match args, res with
    | [.BA (.FR _), .BA (.FR _), .BA (.FR _)], .BR (.FR _) => true
    | _, _ => false) ||
  (named name ["__builtin_negl"] && match args, res with
    | [.BA_splitlong (.BA (.IR .RDX)) (.BA (.IR .RAX))],
      .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
    | _, _ => false) ||
  (named name ["__builtin_addl", "__builtin_subl"] && match args, res with
    | [.BA_splitlong (.BA (.IR .RDX)) (.BA (.IR .RAX)),
       .BA_splitlong (.BA (.IR .RCX)) (.BA (.IR .RBX))],
      .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
    | _, _ => false) ||
  (named name ["__builtin_mull"] && match args, res with
    | [.BA (.IR .RAX), .BA (.IR .RDX)], .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
    | _, _ => false) ||
  (named name ["__builtin_write16_reversed", "__builtin_write32_reversed"] && match args with
    | [.BA (.IR _), .BA (.IR _)] => true
    | _ => false) ||
  (named name ["__builtin_va_start"] && match args with
    | [.BA (.IR .RDX)] => true
    | _ => false) ||
  (named name ["__builtin_membar", "__builtin_nop", "__builtin_unreachable"] && args.isEmpty)

/-- The bridge's `check_builtin`: true exactly when it does not fail. -/
def builtinCompatible (variadic : Bool) (ef : external_function) (args : List Arg)
    (res : Res) : Bool :=
  let results := resultRegisters res
  nodup results &&
  satisfiesConstraints (args.flatMap argumentRegisters) (builtinConstraints ef).1 &&
  satisfiesConstraints results (builtinConstraints ef).2 &&
  match ef with
  | .EF_memcpy size _ =>
      let size := CompCert4Lean.Foundation.Numbers.Rocq.Coq.intOfZ size
      0 ≤ size && match args, res with
        | [dst, src], .BR_none =>
            supportedAddressArg dst && supportedAddressArg src &&
              (if size ≤ 32 then
                !(addressMentions .RCX dst || addressMentions .RCX src)
              else
                addressIsExact .RSI src || !addressMentions .RSI dst)
        | _, _ => false
  | .EF_vload chunk => match args with
      | [addr] => supportedAddressArg addr && supportedVloadResult chunk res
      | _ => false
  | .EF_vstore chunk => match args, res with
      | [addr, value], .BR_none =>
          supportedAddressArg addr && match value with
            | .BA (.IR _) => intChunk chunk
            | .BA (.FR _) => floatChunk chunk
            | .BA_splitlong (.BA (.IR _)) (.BA (.IR _)) => chunk == .Mint64
            | _ => false
      | _, _ => false
  | .EF_builtin name _ =>
      if stringEqual name "__builtin_va_start" then
        variadic && match args, res with
          | [.BA (.IR r)], .BR_none => r == .RDX
          | _, _ => false
      else supportedInline name args res
  | .EF_annot .. | .EF_debug .. => args.all supportedAnnotationArg
  | .EF_annot_val .. => match args, res with
      | [.BA (.IR _)], .BR (.IR _) | [.BA (.FR _)], .BR (.FR _) => true
      | _, _ => false
  | .EF_inline_asm .. =>
      args.all supportedAnnotationArg && results.all (fun r => isIR r || isFR r)
  | _ => false

/-- The bridge's `check_program_compatibility` on one function. -/
def asmFunctionCompatible (f : CompCert4Lean.X86.Asm.function) : Bool :=
  (f.fn_code : List instruction).all fun
    | .Pbuiltin ef args res => builtinCompatible f.fn_sig.sig_cc.cc_vararg.isSome ef args res
    | _ => true

/-- The bridge's `check_program_compatibility`. -/
def asmProgramCompatible (p : CompCert4Lean.X86.Asm.program) : Bool :=
  (p.prog_defs : List (ident × globdef (fundef CompCert4Lean.X86.Asm.function) Unit)).all fun
    | (_, .Gfun (.Internal f)) => asmFunctionCompatible f
    | _ => true

end CompCert4Lean.Allocator.Complete.BridgeCompat
