import CompCert4Lean.Prototype.Services

/-! Constprop does not preserve RTL well-typedness function-locally.

On x86-64 the 32-bit `Olea (Aglobal g ofs)` has RTL type `([], Tint)`, but its
abstract value is `Ptr (Gl g ofs)`. Constprop then replaces it with a
pointer-sized constant (`Oindirectsymbol` or `Oleal`), whose result type is
`Tlong`, leaving an int-typed register defined by a long-typed operation.
Selection never emits 32-bit `Olea` with `Aglobal`/`Ainstack` on
x86-64, so the C frontend cannot reach this; pipeline well-typedness needs that
invariant. Run with `lake env lean tests/typing/ConstpropLea32.lean`. -/

namespace ConstpropLea32

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Backend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.X86.Op

def p (n : Nat) : positive := PArith.BinPos.Pos.of_nat n
def sg (args : List xtype) (res : xtype) : signature :=
  { sig_args := args, sig_res := res, sig_cc := cc_default }

def fn : RTL.function :=
  { fn_sig := sg [] .Xint
    fn_params := []
    fn_stacksize := ZArith.BinInt.Z.of_nat 0
    fn_entrypoint := p 1
    fn_code :=
      PTree.set (p 1) (.Iop (.Olea (.Aglobal (p 10) Lib.Integers.Ptrofs.zero)) [] (p 1) (p 2)) <|
      PTree.set (p 2) (.Ireturn (some (p 1))) (PTree.empty _) }

def prog : RTL.program :=
  { prog_defs :=
      [ (p 10, .Gvar { gvar_info := (), gvar_init := [.Init_int32 Lib.Integers.Int.zero],
                       gvar_readonly := false, gvar_volatile := false })
      , (p 20, .Gfun (.Internal fn)) ]
    prog_public := [p 20]
    prog_main := p 20 }

def typed (f : RTL.function) : String :=
  match RTLtyping.type_function Prototype.cfg f with
  | .OK _ => "well-typed"
  | .Error e => "ill-typed: " ++ Prototype.errorText e

def result : String :=
  let q := Constprop.transf_program Prototype.cfg prog
  match q.prog_defs.find? (·.1 == p 20) with
  | some (_, .Gfun (.Internal f)) => "before: " ++ typed fn ++ "; after Constprop: " ++ typed f
  | _ => "missing function"

#eval result

/- Expected-failure regression: if Constprop stops breaking typing here (for
example after a result-type guard is added), update this check and the plan. -/
#guard result == "before: well-typed; after Constprop: ill-typed: At PC  position:1 :  bad definition/use of variable  position:1"

end ConstpropLea32
