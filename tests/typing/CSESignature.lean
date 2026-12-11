import CompCert4Lean.Prototype.Services

/-! CSE does not preserve RTL well-typedness function-locally.

Two calls to the same `EF_runtime` helper with the same argument but
different call-site signatures share a `Builtin` value number, keyed by the
helper's declared signature. CSE turns the second call into a move from the
first call's long-typed result into an int-typed register. The C frontend
cannot produce this (helpers are not user-callable; Selection always calls
them at their declared signature), so pipeline well-typedness needs that
invariant. Run with `lake env lean tests/typing/CSESignature.lean` (also run in CI). -/

namespace CSESignature

open CompCert4Lean CompCert4Lean.Common.AST CompCert4Lean.Backend
open CompCert4Lean.Foundation.Numbers.Rocq.Coq CompCert4Lean.Lib.Maps CompCert4Lean.X86.Op

def p (n : Nat) : positive := PArith.BinPos.Pos.of_nat n
def sg (args : List xtype) (res : xtype) : signature :=
  { sig_args := args, sig_res := res, sig_cc := cc_default }

def text (s : String) : Foundation.RocqString.Rocq.Coq.Strings.String.string :=
  s.toUTF8.toList.foldr .String .EmptyString

def helperSig := sg [.Xfloat] .Xlong

def caller : RTL.function :=
  { fn_sig := helperSig
    fn_params := [p 1]
    fn_stacksize := ZArith.BinInt.Z.of_nat 0
    fn_entrypoint := p 1
    fn_code :=
      PTree.set (p 1) (.Icall helperSig (.inr (p 10)) [p 1] (p 2) (p 2)) <|
      PTree.set (p 2) (.Icall (sg [.Xfloat] .Xint) (.inr (p 10)) [p 1] (p 3) (p 3)) <|
      PTree.set (p 3) (.Iop .Osub [p 3, p 3] (p 4) (p 4)) <|
      PTree.set (p 4) (.Ireturn (some (p 2))) (PTree.empty _) }

def prog : RTL.program :=
  { prog_defs :=
      [ (p 10, .Gfun (.External (.EF_runtime (text "__compcert_i64_dtos") helperSig)))
      , (p 20, .Gfun (.Internal caller)) ]
    prog_public := [p 20]
    prog_main := p 20 }

def typed (f : RTL.function) : String :=
  match RTLtyping.type_function Prototype.cfg f with
  | .OK _ => "well-typed"
  | .Error e => "ill-typed: " ++ Prototype.errorText e

def result : String :=
  match CSE.transf_program Prototype.cfg prog with
  | .Error e => "CSE failed: " ++ Prototype.errorText e
  | .OK q =>
      match q.prog_defs.find? (·.1 == p 20) with
      | some (_, .Gfun (.Internal f)) => "before: " ++ typed caller ++ "; after CSE: " ++ typed f
      | _ => "missing function"

#eval result

/- Expected-failure regression: if CSE stops breaking typing here (for
example after a guard is added), update this check and the plan. -/
#guard result == "before: well-typed; after CSE: ill-typed: At PC  position:3 :  bad definition/use of variable  position:3"

end CSESignature
