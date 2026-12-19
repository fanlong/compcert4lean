import CompCert4Lean.X86.Asmgen

/-!
# Expansion of x86-64 pseudo-instructions and builtins

A Lean adaptation of CompCert's `x86/Asmexpand.ml` and the parts of
`backend/Asmexpandaux.ml` it uses, for System V x86-64 ELF without `-g`:
frame allocation and release (`Pallocframe`, `Pfreeframe`), the `%al` count
before variadic and unprototyped calls, and the builtins the bridge accepts
(`bridge/bridge.ml`, `check_builtin`, which is ported here as
`checkBuiltin`). The output is again an `X86.Asm` program, whose remaining
pseudo-instructions (`Plabel`, `Pjcc2`, `Pjmptbl`, `Pcfi_adjust`, the `_a`
moves, the float constants and the annotation builtins) the emitter
(`CompCert4LeanAsm.Emit`) lowers as CompCert's printer does.

Every case that CompCert's expansion rejects (with `assert false` or an
error) is an error here.
-/

namespace CompCert4LeanAsm.Expand

open CompCert4Lean
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.X86.Asm

abbrev RocqString := CompCert4Lean.Foundation.RocqString.Rocq.Coq.Strings.String.string

def rocqBytes : RocqString → List UInt8
  | .EmptyString => []
  | .String b rest => b :: rocqBytes rest

def rocqText (s : RocqString) : String :=
  String.fromUTF8! (ByteArray.mk (rocqBytes s).toArray)

def zi (z : Z) : Int := intOfZ z
def iz (i : Int) : Z := zOfInt i

def int32 (n : Int) : Lib.Integers.int := Lib.Integers.Int.repr (iz n)
def int64 (n : Int) : Lib.Integers.int64 := Lib.Integers.Int64.repr (iz n)

/-- The state of the expansion of one function. -/
structure State where
  code : Array instruction := #[]
  /-- The next fresh label (`Asmexpandaux.new_label`). -/
  nextLabel : Nat
  /-- The frame size including the return address, set by `Pallocframe`. -/
  stacksize : Int := 0

/-- What expansion knows of the current function. -/
structure Context where
  sig : signature
  /-- The identifier of `__compcert_va_saveregs`, which the frame of a variadic function calls. -/
  vaSaveregs : ident

abbrev M := ReaderT Context (StateT State (Except String))

def emit (i : instruction) : M Unit := modify fun s => { s with code := s.code.push i }

def newLabel : M label := do
  let s ← get
  set { s with nextLabel := s.nextLabel + 1 }
  return posOfNat s.nextLabel

def variadic : M Bool := return (← read).sig.sig_cc.cc_vararg.isSome

def alignUp (n a : Int) : Int := if n ≥ 0 then (n + a - 1) / a * a else n / a * a

/-- `sp_adjustment_elf64`: the `%rsp` adjustment, and the offset of the register save area of a
variadic function (`-1` otherwise). -/
def spAdjustment (sz : Int) (isVariadic : Bool) : Int × Int :=
  if isVariadic then
    let ofs := alignUp (sz - 8) 16
    let sz := alignUp (ofs + 176 + 8) 16
    (sz - 8, ofs)
  else (alignUp sz 16 - 8, -1)

def linearAddr (r : ireg) (ofs : Int) : addrmode := .Addrmode (some r) none (.inl (iz ofs))

def offsetAddressing (a : addrmode) (delta : Int) : addrmode :=
  match a with
  | .Addrmode base ofs (.inl n) => .Addrmode base ofs (.inl (iz (zi n + delta)))
  | .Addrmode base ofs (.inr (id, n)) =>
      .Addrmode base ofs (.inr (id, Lib.Integers.Ptrofs.add n (Lib.Integers.Ptrofs.repr (iz delta))))

/-- `emit_leaq`: a `leaq` whose displacement does not overflow. -/
def emitLeaq (r : ireg) (a : addrmode) : M Unit :=
  match X86.Asmgen.normalize_addrmode_64 a with
  | (a, none) => emit (.Pleaq r a)
  | (a, some delta) => do emit (.Pleaq r a); emit (.Paddq_ri r delta)

def addressingOfBuiltinArg : builtin_arg preg → Except String addrmode
  | .BA (.IR r) => pure (linearAddr r 0)
  | .BA_addrstack ofs => pure (linearAddr .RSP (zi (Lib.Integers.Ptrofs.unsigned ofs)))
  | .BA_addrglobal id ofs => pure (.Addrmode none none (.inr (id, ofs)))
  | .BA_addptr (.BA (.IR r)) (.BA_int n) => pure (linearAddr r (zi (Lib.Integers.Int.signed n)))
  | .BA_addptr (.BA (.IR r)) (.BA_long n) => pure (linearAddr r (zi (Lib.Integers.Int64.signed n)))
  | _ => throw "builtin argument is not an address"

def liftE {α} (x : Except String α) : M α := fun _ s => do return (← x, s)

/-! ## memcpy -/

partial def memcpySmall (src dst : addrmode) (sz : Int) : M Unit := do
  if sz ≥ 8 then
    emit (.Pmovq_rm .RCX src); emit (.Pmovq_mr dst .RCX)
    memcpySmall (offsetAddressing src 8) (offsetAddressing dst 8) (sz - 8)
  else if sz ≥ 4 then
    emit (.Pmovl_rm .RCX src); emit (.Pmovl_mr dst .RCX)
    memcpySmall (offsetAddressing src 4) (offsetAddressing dst 4) (sz - 4)
  else if sz ≥ 2 then
    emit (.Pmovw_rm .RCX src); emit (.Pmovw_mr dst .RCX)
    memcpySmall (offsetAddressing src 2) (offsetAddressing dst 2) (sz - 2)
  else if sz ≥ 1 then
    emit (.Pmovb_rm .RCX src); emit (.Pmovb_mr dst .RCX)
    memcpySmall (offsetAddressing src 1) (offsetAddressing dst 1) (sz - 1)

def memcpyBig (sz : Int) (src dst : builtin_arg preg) : M Unit := do
  if src != .BA (.IR .RSI) then emitLeaq .RSI (← liftE (addressingOfBuiltinArg src))
  if dst != .BA (.IR .RDI) then emitLeaq .RDI (← liftE (addressingOfBuiltinArg dst))
  emit (.Pmovl_ri .RCX (int32 (sz / 4)))
  emit .Prep_movsl
  if sz % 4 ≥ 2 then emit .Pmovsw
  if sz % 2 ≥ 1 then emit .Pmovsb

def memcpy (sz : Int) (args : List (builtin_arg preg)) : M Unit := do
  let [dst, src] := args | throw "memcpy must have two operands"
  if sz ≤ 32 then
    memcpySmall (← liftE (addressingOfBuiltinArg src)) (← liftE (addressingOfBuiltinArg dst)) sz
  else memcpyBig sz src dst

/-! ## Volatile loads and stores -/

def vload (chunk : memory_chunk) (args : List (builtin_arg preg)) (res : builtin_res preg) :
    M Unit := do
  let [a] := args | throw "vload must have one operand"
  let addr ← liftE (addressingOfBuiltinArg a)
  match chunk, res with
  | .Mbool, .BR (.IR r) | .Mint8unsigned, .BR (.IR r) => emit (.Pmovzb_rm r addr)
  | .Mint8signed, .BR (.IR r) => emit (.Pmovsb_rm r addr)
  | .Mint16unsigned, .BR (.IR r) => emit (.Pmovzw_rm r addr)
  | .Mint16signed, .BR (.IR r) => emit (.Pmovsw_rm r addr)
  | .Mint32, .BR (.IR r) => emit (.Pmovl_rm r addr)
  | .Mint64, .BR (.IR r) => emit (.Pmovq_rm r addr)
  | .Mint64, .BR_splitlong (.BR (.IR r1)) (.BR (.IR r2)) =>
      let addr' := offsetAddressing addr 4
      if !X86.Asmgen.addressing_mentions addr r2 then
        emit (.Pmovl_rm r2 addr); emit (.Pmovl_rm r1 addr')
      else
        emit (.Pmovl_rm r1 addr'); emit (.Pmovl_rm r2 addr)
  | .Mfloat32, .BR (.FR r) => emit (.Pmovss_fm r addr)
  | .Mfloat64, .BR (.FR r) => emit (.Pmovsd_fm r addr)
  | _, _ => throw "vload has an incompatible result"

def vstore (chunk : memory_chunk) (args : List (builtin_arg preg)) : M Unit := do
  let [a, src] := args | throw "vstore must have an address and a value"
  let addr ← liftE (addressingOfBuiltinArg a)
  match chunk, src with
  | .Mbool, .BA (.IR r) | .Mint8signed, .BA (.IR r) | .Mint8unsigned, .BA (.IR r) =>
      emit (.Pmovb_mr addr r)
  | .Mint16signed, .BA (.IR r) | .Mint16unsigned, .BA (.IR r) => emit (.Pmovw_mr addr r)
  | .Mint32, .BA (.IR r) => emit (.Pmovl_mr addr r)
  | .Mint64, .BA (.IR r) => emit (.Pmovq_mr addr r)
  | .Mint64, .BA_splitlong (.BA (.IR r1)) (.BA (.IR r2)) =>
      emit (.Pmovl_mr addr r2); emit (.Pmovl_mr (offsetAddressing addr 4) r1)
  | .Mfloat32, .BA (.FR r) => emit (.Pmovss_mf addr r)
  | .Mfloat64, .BA (.FR r) => emit (.Pmovsd_mf addr r)
  | _, _ => throw "vstore has an incompatible value"

/-! ## Varargs -/

/-- `next_arg_locations`: integer and float registers used, and the stack offset. -/
def nextArgLocations : Nat → Nat → Int → List typ → Nat × Nat × Int
  | ir, fr, ofs, [] => (ir, fr, ofs)
  | ir, fr, ofs, t :: l =>
      match t with
      | .Tint | .Tlong | .Tany32 | .Tany64 =>
          if ir < 6 then nextArgLocations (ir + 1) fr ofs l else nextArgLocations ir fr (ofs + 8) l
      | .Tfloat | .Tsingle =>
          if fr < 8 then nextArgLocations ir (fr + 1) ofs l else nextArgLocations ir fr (ofs + 8) l

def vaStart (r : ireg) : M Unit := do
  unless ← variadic do throw "va_start used in a non-variadic function"
  let (ir, fr, ofs) := nextArgLocations 0 0 0 (proj_sig_args (← read).sig)
  let size := (← get).stacksize
  if r == .RAX then throw "va_start requires a register other than RAX"
  emit (.Pmovl_ri .RAX (int32 (ir * 8)))
  emit (.Pmovl_mr (linearAddr r 0) .RAX)
  emit (.Pmovl_ri .RAX (int32 (6 * 8 + fr * 16)))
  emit (.Pmovl_mr (linearAddr r 4) .RAX)
  emitLeaq .RAX (linearAddr .RSP (size + ofs))
  emit (.Pmovq_mr (linearAddr r 8) .RAX)
  emitLeaq .RAX (linearAddr .RSP (size - 192))
  emit (.Pmovq_mr (linearAddr r 16) .RAX)

/-! ## Inline builtins -/

/-- `expand_fma`: `res := a1 * a2 + a3`, in the form whose destination is an operand. -/
def fma (args : List (builtin_arg preg)) (res : builtin_res preg)
    (i132 i213 i231 : freg → freg → freg → instruction) : M Unit :=
  match args, res with
  | [.BA (.FR a1), .BA (.FR a2), .BA (.FR a3)], .BR (.FR r) =>
      if r == a1 then emit (i132 a1 a3 a2)
      else if r == a2 then emit (i213 a2 a1 a3)
      else if r == a3 then emit (i231 a3 a1 a2)
      else do emit (.Pmovsd_ff r a3); emit (i231 r a1 a2)
  | _, _ => throw "ill-formed fma builtin"

def inlineBuiltin (name : String) (args : List (builtin_arg preg)) (res : builtin_res preg) :
    M Unit := do
  let unsupported : M Unit := throw s!"unsupported operands for {name}"
  match name, args, res with
  | "__builtin_bswap", [.BA (.IR a1)], .BR (.IR r) | "__builtin_bswap32", [.BA (.IR a1)], .BR (.IR r) =>
      if a1 != r then emit (.Pmov_rr r a1)
      emit (.Pbswap32 r)
  | "__builtin_bswap64", [.BA (.IR a1)], .BR (.IR r) =>
      if a1 != r then emit (.Pmov_rr r a1)
      emit (.Pbswap64 r)
  | "__builtin_bswap64", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))],
      .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) =>
      unless ah == .RAX && al == .RDX && rh == .RDX && rl == .RAX do unsupported
      emit (.Pbswap32 .RAX); emit (.Pbswap32 .RDX)
  | "__builtin_bswap16", [.BA (.IR a1)], .BR (.IR r) =>
      if a1 != r then emit (.Pmov_rr r a1)
      emit (.Pbswap16 r)
  | "__builtin_clz", [.BA (.IR a1)], .BR (.IR r) =>
      emit (.Pbsrl r a1); emit (.Pxorl_ri r (int32 31))
  | "__builtin_clzl", [.BA (.IR a1)], .BR (.IR r) | "__builtin_clzll", [.BA (.IR a1)], .BR (.IR r) =>
      emit (.Pbsrq r a1); emit (.Pxorl_ri r (int32 63))
  | "__builtin_clzll", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))], .BR (.IR r) =>
      let l1 ← newLabel
      let l2 ← newLabel
      emit (.Ptestl_rr ah ah); emit (.Pjcc .Cond_e l1)
      emit (.Pbsrl r ah); emit (.Pxorl_ri r (int32 31)); emit (.Pjmp_l l2)
      emit (.Plabel l1); emit (.Pbsrl r al); emit (.Pxorl_ri r (int32 63))
      emit (.Plabel l2)
  | "__builtin_ctz", [.BA (.IR a1)], .BR (.IR r) => emit (.Pbsfl r a1)
  | "__builtin_ctzl", [.BA (.IR a1)], .BR (.IR r) | "__builtin_ctzll", [.BA (.IR a1)], .BR (.IR r) =>
      emit (.Pbsfq r a1)
  | "__builtin_ctzll", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))], .BR (.IR r) =>
      let l1 ← newLabel
      let l2 ← newLabel
      emit (.Ptestl_rr al al); emit (.Pjcc .Cond_e l1)
      emit (.Pbsfl r al); emit (.Pjmp_l l2)
      emit (.Plabel l1); emit (.Pbsfl r ah); emit (.Paddl_ri r (int32 32))
      emit (.Plabel l2)
  | "__builtin_fsqrt", [.BA (.FR a1)], .BR (.FR r) | "__builtin_sqrt", [.BA (.FR a1)], .BR (.FR r) =>
      emit (.Psqrtsd r a1)
  | "__builtin_fmadd", _, _ => fma args res .Pfmadd132 .Pfmadd213 .Pfmadd231
  | "__builtin_fmsub", _, _ => fma args res .Pfmsub132 .Pfmsub213 .Pfmsub231
  | "__builtin_fnmadd", _, _ => fma args res .Pfnmadd132 .Pfnmadd213 .Pfnmadd231
  | "__builtin_fnmsub", _, _ => fma args res .Pfnmsub132 .Pfnmsub213 .Pfnmsub231
  | "__builtin_negl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al))],
      .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) =>
      unless ah == .RDX && al == .RAX && rh == .RDX && rl == .RAX do unsupported
      emit (.Pnegl .RAX); emit (.Padcl_ri .RDX (int32 0)); emit (.Pnegl .RDX)
  | "__builtin_addl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al)),
      .BA_splitlong (.BA (.IR bh)) (.BA (.IR bl))], .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) =>
      unless ah == .RDX && al == .RAX && bh == .RCX && bl == .RBX && rh == .RDX && rl == .RAX do
        unsupported
      emit (.Paddl_rr .RAX .RBX); emit (.Padcl_rr .RDX .RCX)
  | "__builtin_subl", [.BA_splitlong (.BA (.IR ah)) (.BA (.IR al)),
      .BA_splitlong (.BA (.IR bh)) (.BA (.IR bl))], .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) =>
      unless ah == .RDX && al == .RAX && bh == .RCX && bl == .RBX && rh == .RDX && rl == .RAX do
        unsupported
      emit (.Psubl_rr .RAX .RBX); emit (.Psbbl_rr .RDX .RCX)
  | "__builtin_mull", [.BA (.IR a), .BA (.IR b)], .BR_splitlong (.BR (.IR rh)) (.BR (.IR rl)) =>
      unless a == .RAX && b == .RDX && rh == .RDX && rl == .RAX do unsupported
      emit (.Pmull_r .RDX)
  | "__builtin_read16_reversed", [.BA (.IR a1)], .BR (.IR r) =>
      emit (.Pmovzw_rm r (linearAddr a1 0)); emit (.Pbswap16 r)
  | "__builtin_read32_reversed", [.BA (.IR a1)], .BR (.IR r) =>
      emit (.Pmovl_rm r (linearAddr a1 0)); emit (.Pbswap32 r)
  | "__builtin_write16_reversed", [.BA (.IR a1), .BA (.IR a2)], _ =>
      let tmp := if a1 == .RCX then .RDX else .RCX
      if a2 != tmp then emit (.Pmov_rr tmp a2)
      emit (.Pbswap16 tmp); emit (.Pmovw_mr (linearAddr a1 0) tmp)
  | "__builtin_write32_reversed", [.BA (.IR a1), .BA (.IR a2)], _ =>
      let tmp := if a1 == .RCX then .RDX else .RCX
      if a2 != tmp then emit (.Pmov_rr tmp a2)
      emit (.Pbswap32 tmp); emit (.Pmovl_mr (linearAddr a1 0) tmp)
  | "__builtin_va_start", [.BA (.IR a)], _ =>
      unless a == .RDX do unsupported
      vaStart a
  | "__builtin_membar", [], _ => pure ()
  | "__builtin_nop", [], _ => emit .Pnop
  | "__builtin_unreachable", [], _ => pure ()
  | _, _, _ => throw s!"unrecognized builtin {name}"

/-! ## Calls and instructions -/

/-- `fixup_funcall_elf64`: `%al` holds the number of vector registers used by the arguments of a
variadic or unprototyped call. -/
def fixupFuncall (sg : signature) : M Unit := do
  if sg.sig_cc.cc_vararg.isSome || sg.sig_cc.cc_unproto then
    let (_, fr, _) := nextArgLocations 0 0 0 (proj_sig_args sg)
    emit (.Pmovl_ri .RAX (int32 fr))

def expandInstruction (i : instruction) : M Unit := do
  match i with
  | .Pallocframe sz _ ofsLink =>
      let (sz, saveRegs) := spAdjustment (zi sz) (← variadic)
      emit (.Psubq_ri .RSP (int64 sz))
      emit (.Pcfi_adjust (int32 sz))
      if saveRegs ≥ 0 then
        emitLeaq .R10 (linearAddr .RSP saveRegs)
        emit (.Pcall_s (← read).vaSaveregs { sig_args := [], sig_res := .Xvoid, sig_cc := cc_default })
      let fullsz := sz + 8
      emitLeaq .RAX (linearAddr .RSP fullsz)
      emit (.Pmovq_mr (linearAddr .RSP (zi (Lib.Integers.Ptrofs.unsigned ofsLink))) .RAX)
      modify fun s => { s with stacksize := fullsz }
  | .Pfreeframe sz _ _ =>
      let (sz, _) := spAdjustment (zi sz) (← variadic)
      emit (.Paddq_ri .RSP (int64 sz))
  | .Pjmp_s _ sg | .Pjmp_r _ sg | .Pcall_s _ sg | .Pcall_r _ sg =>
      fixupFuncall sg; emit i
  | .Pbuiltin ef args res =>
      match ef with
      | .EF_builtin name _ => inlineBuiltin (rocqText name) args res
      | .EF_vload chunk => vload chunk args res
      | .EF_vstore chunk => vstore chunk args
      | .EF_memcpy sz _ => memcpy (zi sz) args
      | .EF_annot_val kind txt targ =>
          emit (.Pbuiltin (.EF_annot kind txt [targ]) args .BR_none)
          match args, res with
          | [.BA (.IR src)], .BR (.IR dst) => if dst != src then emit (.Pmov_rr dst src)
          | [.BA (.FR src)], .BR (.FR dst) => if dst != src then emit (.Pmovsd_ff dst src)
          | _, _ => throw "ill-formed __builtin_annot_intval"
      | .EF_annot _ _ _ | .EF_debug _ _ _ | .EF_inline_asm _ _ _ => emit i
      | _ => throw "external call is not an expandable builtin"
  | _ => emit i

/-- The first label after every `Plabel` of the code (`new_label`'s on-demand computation). -/
def firstFreeLabel (c : code) : Nat :=
  c.foldl (fun next i => match i with
    | .Plabel l => max next (posToNat l + 1)
    | _ => next) 1

/-- `expand_simple`: an annotation of kind 2 followed by a label gets a `nop` after it. -/
def labelFollows : List instruction → Bool
  | .Plabel _ :: _ => true
  | _ => false

def expandCode : List instruction → M Unit
  | [] => pure ()
  | i :: rest => do
      expandInstruction i
      match i with
      | .Pbuiltin (.EF_annot kind _ _) _ _ =>
          if posToNat kind == 2 && labelFollows rest then emit .Pnop
      | _ => pure ()
      expandCode rest

/-! ## Builtin compatibility (`bridge/bridge.ml`, `check_builtin`) -/

def supportedAddressArg : builtin_arg preg → Bool
  | .BA (.IR _) | .BA_addrstack _ | .BA_addrglobal _ _ => true
  | .BA_addptr (.BA (.IR _)) (.BA_int _) | .BA_addptr (.BA (.IR _)) (.BA_long _) => true
  | _ => false

def addressMentions (r : ireg) : builtin_arg preg → Bool
  | .BA (.IR c) | .BA_addptr (.BA (.IR c)) _ => c == r
  | _ => false

def addressIsExact (r : ireg) : builtin_arg preg → Bool
  | .BA (.IR c) => c == r
  | _ => false

def supportedAnnotationArg : builtin_arg preg → Bool
  | .BA (.IR _) | .BA (.FR _) | .BA_int _ | .BA_long _ | .BA_float _ | .BA_single _
  | .BA_loadstack _ _ | .BA_addrstack _ | .BA_loadglobal _ _ _ | .BA_addrglobal _ _ => true
  | .BA _ => false
  | .BA_splitlong h l | .BA_addptr h l => supportedAnnotationArg h && supportedAnnotationArg l

def intChunk : memory_chunk → Bool
  | .Mbool | .Mint8signed | .Mint8unsigned | .Mint16signed | .Mint16unsigned | .Mint32
  | .Mint64 => true
  | _ => false

def floatChunk : memory_chunk → Bool
  | .Mfloat32 | .Mfloat64 => true
  | _ => false

def supportedVloadResult (chunk : memory_chunk) : builtin_res preg → Bool
  | .BR (.IR _) => intChunk chunk
  | .BR (.FR _) => floatChunk chunk
  | .BR_splitlong (.BR (.IR _)) (.BR (.IR _)) => chunk == .Mint64
  | _ => false

def argumentRegisters : builtin_arg preg → List preg
  | .BA r => [r]
  | .BA_splitlong a b | .BA_addptr a b => argumentRegisters a ++ argumentRegisters b
  | _ => []

def resultRegisters : builtin_res preg → List preg
  | .BR r => [r]
  | .BR_splitlong a b => resultRegisters a ++ resultRegisters b
  | .BR_none => []

/-- `Machregs.mregs_for_builtin` on x86-64, as the registers of the arguments and results. -/
def registersForBuiltin : external_function → List (Option ireg) × List (Option ireg)
  | .EF_memcpy sz _ =>
      if zi sz ≤ 32 then ([some .RAX, some .RDX], []) else ([some .RDI, some .RSI], [])
  | .EF_builtin name _ =>
      match rocqText name with
      | "__builtin_negl" => ([some .RDX, some .RAX], [some .RDX, some .RAX])
      | "__builtin_addl" | "__builtin_subl" =>
          ([some .RDX, some .RAX, some .RCX, some .RBX], [some .RDX, some .RAX])
      | "__builtin_mull" => ([some .RAX, some .RDX], [some .RDX, some .RAX])
      | "__builtin_va_start" => ([some .RDX], [])
      | _ => ([], [])
  | _ => ([], [])

def satisfiesConstraints : List preg → List (Option ireg) → Bool
  | _, [] | [], _ => true
  | r :: rest, c :: cs => (match c with | none => true | some e => r == .IR e) &&
      satisfiesConstraints rest cs

def supportedInline (name : String) (args : List (builtin_arg preg)) (res : builtin_res preg) :
    Bool :=
  match name, args, res with
  | "__builtin_bswap", [.BA (.IR _)], .BR (.IR _) | "__builtin_bswap16", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_bswap32", [.BA (.IR _)], .BR (.IR _) | "__builtin_bswap64", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_clz", [.BA (.IR _)], .BR (.IR _) | "__builtin_clzl", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_clzll", [.BA (.IR _)], .BR (.IR _) | "__builtin_ctz", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_ctzl", [.BA (.IR _)], .BR (.IR _) | "__builtin_ctzll", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_read16_reversed", [.BA (.IR _)], .BR (.IR _)
  | "__builtin_read32_reversed", [.BA (.IR _)], .BR (.IR _) => true
  | "__builtin_clzll", [.BA_splitlong (.BA (.IR _)) (.BA (.IR _))], .BR (.IR _)
  | "__builtin_ctzll", [.BA_splitlong (.BA (.IR _)) (.BA (.IR _))], .BR (.IR _) => true
  | "__builtin_bswap64", [.BA_splitlong (.BA (.IR .RAX)) (.BA (.IR .RDX))],
      .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
  | "__builtin_fsqrt", [.BA (.FR _)], .BR (.FR _) | "__builtin_sqrt", [.BA (.FR _)], .BR (.FR _) => true
  | "__builtin_fmadd", [.BA (.FR _), .BA (.FR _), .BA (.FR _)], .BR (.FR _)
  | "__builtin_fmsub", [.BA (.FR _), .BA (.FR _), .BA (.FR _)], .BR (.FR _)
  | "__builtin_fnmadd", [.BA (.FR _), .BA (.FR _), .BA (.FR _)], .BR (.FR _)
  | "__builtin_fnmsub", [.BA (.FR _), .BA (.FR _), .BA (.FR _)], .BR (.FR _) => true
  | "__builtin_negl", [.BA_splitlong (.BA (.IR .RDX)) (.BA (.IR .RAX))],
      .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) => true
  | "__builtin_addl", [.BA_splitlong (.BA (.IR .RDX)) (.BA (.IR .RAX)),
      .BA_splitlong (.BA (.IR .RCX)) (.BA (.IR .RBX))], .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX))
  | "__builtin_subl", [.BA_splitlong (.BA (.IR .RDX)) (.BA (.IR .RAX)),
      .BA_splitlong (.BA (.IR .RCX)) (.BA (.IR .RBX))], .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) =>
      true
  | "__builtin_mull", [.BA (.IR .RAX), .BA (.IR .RDX)], .BR_splitlong (.BR (.IR .RDX)) (.BR (.IR .RAX)) =>
      true
  | "__builtin_write16_reversed", [.BA (.IR _), .BA (.IR _)], _
  | "__builtin_write32_reversed", [.BA (.IR _), .BA (.IR _)], _ => true
  | "__builtin_va_start", [.BA (.IR .RDX)], _ => true
  | "__builtin_membar", [], _ | "__builtin_nop", [], _ | "__builtin_unreachable", [], _ => true
  | _, _, _ => false

def checkBuiltin (isVariadic : Bool) (ef : external_function) (args : List (builtin_arg preg))
    (res : builtin_res preg) : Except String Unit := do
  let require (c : Bool) (msg : String) : Except String Unit := unless c do throw msg
  let results := resultRegisters res
  require (results.eraseDups.length == results.length) "builtin results overlap"
  let (ac, rc) := registersForBuiltin ef
  require (satisfiesConstraints (args.flatMap argumentRegisters) ac &&
    satisfiesConstraints results rc) "builtin operands violate pinned x86 fixed-register placement"
  match ef with
  | .EF_memcpy size _ =>
      let size := zi size
      require (size ≥ 0) "memcpy has a negative size"
      match args, res with
      | [dst, src], .BR_none =>
          require (supportedAddressArg dst && supportedAddressArg src)
            "memcpy requires two address operands"
          if size ≤ 32 then
            require (!(addressMentions .RCX dst || addressMentions .RCX src))
              "small memcpy address overlaps RCX scratch"
          else
            require (addressIsExact .RSI src || !(addressMentions .RSI dst))
              "large memcpy source setup overwrites the destination address"
      | _, _ => throw "memcpy must have two operands and no result"
  | .EF_vload chunk =>
      match args with
      | [a] =>
          require (supportedAddressArg a) "vload requires an address operand"
          require (supportedVloadResult chunk res) "vload has an incompatible result"
      | _ => throw "vload must have one operand"
  | .EF_vstore chunk =>
      match args, res with
      | [a, v], .BR_none =>
          require (supportedAddressArg a) "vstore requires an address operand"
          match v with
          | .BA (.IR _) =>
              require (intChunk chunk) "vstore integer value has an unsupported chunk"
          | .BA (.FR _) =>
              require (floatChunk chunk) "vstore floating-point value has an integer chunk"
          | .BA_splitlong (.BA (.IR _)) (.BA (.IR _)) =>
              require (chunk == .Mint64) "split vstore requires Mint64"
          | _ => throw "vstore value must be a register"
      | _, _ => throw "vstore must have an address and register value"
  | .EF_builtin name _ =>
      let name := rocqText name
      if name == "__builtin_va_start" then
        require isVariadic "va_start appears in a non-variadic function"
        match args, res with
        | [.BA (.IR r)], .BR_none => require (r == .RDX) "va_start requires RDX and clobbers RAX"
        | _, _ => throw "va_start requires one integer address and no result"
      else require (supportedInline name args res) s!"unsupported operands for {name}"
  | .EF_annot _ _ _ | .EF_debug _ _ _ =>
      require (args.all supportedAnnotationArg) "annotation/debug operand is not printable"
  | .EF_annot_val _ _ _ =>
      require (match args, res with
        | [.BA (.IR _)], .BR (.IR _) | [.BA (.FR _)], .BR (.FR _) => true
        | _, _ => false) "annotation value requires matching register classes"
  | .EF_inline_asm _ _ _ =>
      let regClass : preg → Bool := fun | .IR _ | .FR _ => true | _ => false
      require (args.all supportedAnnotationArg && results.all regClass)
        "unsupported inline assembly operand"
  | _ => throw "external call is not an expandable builtin"

/-! ## Programs -/

def expandFunction (vaSaveregs : ident) (f : function) : Except String function := do
  let isVariadic := f.fn_sig.sig_cc.cc_vararg.isSome
  for (i, k) in f.fn_code.zipIdx do
    if let .Pbuiltin ef args res := i then
      match checkBuiltin isVariadic ef args res with
      | .ok () => pure ()
      | .error e => throw s!"instruction {k + 1}: {e}"
  let ((), s) ← (expandCode f.fn_code).run { sig := f.fn_sig, vaSaveregs } |>.run
    { nextLabel := firstFreeLabel f.fn_code }
  return { f with fn_code := s.code.toList }

/-- `expand_program`. `vaSaveregs` is the identifier the expanded frames of variadic functions
call; `nameOf` names functions in errors. -/
def expandProgram (vaSaveregs : ident) (nameOf : ident → String) (p : program) :
    Except String program := do
  let defs ← p.prog_defs.mapM fun (id, d) => do
    match d with
    | .Gfun (.Internal f) =>
        match expandFunction vaSaveregs f with
        | .ok f => pure (id, .Gfun (.Internal f))
        | .error e => throw s!"function {nameOf id}: {e}"
    | d => pure (id, d)
  return { p with prog_defs := defs }

end CompCert4LeanAsm.Expand
