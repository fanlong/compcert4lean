import CompCert4Lean.Import.Expr

/-!
# Extended inline assembly (`ExtendedAsm`)

CompCert's partial emulation of GCC's extended `asm` (`cparser/ExtendedAsm.ml`), which
`C2C.convertAsm` applies to an `asm` statement before making it an `EF_inline_asm` builtin:

* at most one output, of a kind containing `r` (a register: the builtin's result, assigned to
  the output) or `m` (memory: the output's address becomes the first input);
* inputs of a kind containing `r` (a register), `m` (memory: the operand's address in a
  register) or `i`/`n` (a constant, evaluated and substituted in the template);
* clobbers that are register names of `Machregs.register_names` (any case), `memory` or `cc`;
* in the template, `%N`, `%[name]`, `%QN` and `%RN` renamed to the builtin's operand numbers
  (`%M`, or `0(%M)` for a memory operand, or the constant's decimal value); a reference that
  designates no operand is an error.

A kind is the constraint as written: `AsmOutput.written`/`AsmInput.written` where the
frontend resolved or dropped a place (`"=ri"` is `"=r"`), and otherwise the rendering of the
places, which the frontend keeps in order (`LeanCFrontend.AsmConstraint.renderOutput`/
`renderInput`); CompCert's tests apply to that text, so `"Nr"` and `"rd"` are registers and
`"N"`, `"Nd"` and `"q"` are rejected, as for CompCert (`tests/inline-asm/rejected.c`). A clobber's spelling is `AsmInfo.clobbers` with the `%` that
`AsmInfo.percentClobbers` records put back, so `"%rax"`, which GCC accepts, is rejected as
CompCert rejects it.
-/

namespace CompCert4Lean.Import

open LeanCFrontend.Ast (AsmInfo AsmOutput AsmInput)

/-- An operand of the builtin: an expression (in a register), or the address of an lvalue (a
memory operand). -/
inductive AsmArg where
  | value (e : AExpr)
  | address (lv : AExpr)

/-- `Str.string_match (Str.regexp "[a-zA-Z]+$") s 0`, for a constraint (which has no
newline). -/
def asmLetters (s : String) : Bool := !s.isEmpty && s.all fun c => c.isAlpha

/-- `ExtendedAsm.name_of_label`. -/
def asmLabelName (modifier : String) (lbl : Option String) (pos : Nat) : String :=
  match lbl with
  | none => s!"%{modifier}{pos}"
  | some l => s!"%{modifier}[{l}]"

/-- The renaming of the template's placeholders, most recent binding first (`StringMap.add`). -/
abbrev AsmSubst := List (String × String)

/-- `CBuiltins.asm_mem_argument` on x86. -/
def asmMemArgument (arg : String) : String := s!"0({arg})"

/-- The signed 64-bit value of a constant, as `Ceval.integer_expr` gives it (`%Ld`). -/
def asmConstText (v : Int) : String :=
  let u := v % 2 ^ 64
  toString (if u ≥ 2 ^ 63 then u - 2 ^ 64 else u)

/-- `ExtendedAsm.transf_outputs`: the register output, the inputs it adds (the address of a
memory output), the renaming, and the next operand position before and after. -/
def asmTransfOutputs (info : AsmInfo) (outs : Array AExpr) :
    M (Option AExpr × List AsmArg × AsmSubst × Nat) := do
  match info.outputs.toList, outs.toList with
  | [], _ => return (none, [], [], 0)
  | [o], [e] =>
      let cstr := o.written.getD (LeanCFrontend.AsmConstraint.renderOutput o.mode o.constraint)
      let valid := cstr.startsWith "=" && asmLetters (cstr.drop 1).toString
      if valid && cstr.contains 'r' then
        return (some e, [], [(asmLabelName "" o.name 0, "%0")], 1)
      else if valid && cstr.contains 'm' then
        return (none, [.address e], [(asmLabelName "" o.name 0, asmMemArgument "%0")], 1)
      else fail s!"unsupported feature: asm result of kind '{cstr}'"
  | [_], _ => fail "internal error: asm output operand"
  | _, _ => fail "unsupported feature: asm statement with 2 or more outputs"

/-- `ExtendedAsm.transf_inputs`. `pos` numbers the operands as written, `pos'` those of the
builtin (constants are not operands of the builtin). -/
def asmTransfInputs (info : AsmInfo) (ins : Array AExpr) (start : Nat) (subst : AsmSubst) :
    M (List AsmArg × AsmSubst) := do
  let mut pos := start
  let mut pos' := start
  let mut subst := subst
  let mut args : Array AsmArg := #[]
  for (i, e) in info.inputs.toList.zip ins.toList do
    let cstr := i.written.getD i.constraint.renderInput
    let valid := asmLetters cstr
    let key := asmLabelName "" i.name pos
    if valid && cstr.contains 'r' then
      -- `is_reg_pair` is false on x86-64: no integer type is wider than a register.
      subst := (key, s!"%{pos'}") :: subst
      args := args.push (.value e)
      pos := pos + 1; pos' := pos' + 1
    else if valid && cstr.contains 'm' then
      subst := (key, asmMemArgument s!"%{pos'}") :: subst
      args := args.push (.address e)
      pos := pos + 1; pos' := pos' + 1
    else if valid && (cstr.contains 'i' || cstr.contains 'n') then
      -- The frontend has folded an immediate-only operand to its value.
      let v ← match e.node with
        | .intConst v => pure v
        | _ => fail s!"asm argument of kind '{cstr}' is not a constant"
      subst := (key, asmConstText v) :: subst
      pos := pos + 1
    else fail s!"unsupported feature: asm argument of kind '{cstr}'"
  return (args.toList, subst)

/-- The names of `Machregs.register_names`, which `Machregsnames.register_by_name` looks up
after upper-casing. -/
def asmRegisterNames : List String :=
  ["RAX", "RBX", "RCX", "RDX", "RSI", "RDI", "RBP", "EAX", "EBX", "ECX", "EDX", "ESI", "EDI",
   "EBP", "R8", "R9", "R10", "R11", "R12", "R13", "R14", "R15"] ++
  (List.range 16).map (s!"XMM{·}") ++ ["ST0"]

/-- The clobbers as written: `%` before those `percentClobbers` lists. -/
def asmClobberSpellings (info : AsmInfo) : List String :=
  (info.clobbers.toList.zipIdx).map fun (c, i) =>
    if info.percentClobbers.contains i then "%" ++ c else c

/-- `ExtendedAsm.check_clobbers` (x86 has no scratch registers). -/
def asmCheckClobbers (clobbers : List String) : M Unit := do
  for c in clobbers do
    unless asmRegisterNames.contains c.toUpper || c == "memory" || c == "cc" do
      fail s!"unrecognized asm register clobber '{c}'"

/-- The placeholder at the start of `cs` (`ExtendedAsm.re_asm_placeholder`,
`%[QR]?([0-9]+|\[[a-zA-Z_][a-zA-Z_0-9]*\])|%%`), as its length. -/
def asmPlaceholder (cs : List Char) : Option Nat :=
  match cs with
  | '%' :: '%' :: _ => some 2
  | '%' :: rest =>
      let body (r : List Char) : Option Nat :=
        match r with
        | '[' :: c :: r' =>
            if c.isAlpha || c == '_' then
              let n := (r'.takeWhile fun d => d.isAlphanum || d == '_').length
              if (r'.drop n).head? == some ']' then some (n + 3) else none
            else none
        | _ =>
            let n := (r.takeWhile Char.isDigit).length
            if n > 0 then some n else none
      let withModifier := match rest with
        | m :: r => if m == 'Q' || m == 'R' then (body r).map (· + 1) else none
        | [] => none
      (withModifier <|> body rest).map (· + 1)
  | _ => none

/-- `ExtendedAsm.rename_placeholders`. -/
def asmRename (template : String) (subst : AsmSubst) : M String := do
  let mut out : String := ""
  let mut rest := template.toList
  while !rest.isEmpty do
    match asmPlaceholder rest with
    | some n =>
        let p := String.ofList (rest.take n)
        rest := rest.drop n
        if p == "%%" then out := out ++ p
        else match subst.lookup p with
          | some r => out := out ++ r
          | none => fail s!"'{p}' in asm text does not designate any operand"
    | none =>
        out := out.push rest.head!
        rest := rest.tail
  return out

/-- `ExtendedAsm.transf_asm`: the template, the register output and the builtin's operands. -/
def asmTransf (info : AsmInfo) (outs ins : Array AExpr) :
    M (String × Option AExpr × List AsmArg) := do
  let (output, inputs1, subst1, pos) ← asmTransfOutputs info outs
  let (inputs, subst) ← asmTransfInputs info ins pos subst1
  asmCheckClobbers (asmClobberSpellings info)
  return (← asmRename info.template subst, output, inputs1 ++ inputs)

end CompCert4Lean.Import
