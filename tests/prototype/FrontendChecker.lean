import CompCert4Lean.Prototype.Main
import CompCert4Lean.Cfrontend.CsyntaxOk

/-!
Runs `CsyntaxOk.programOk` on CompCert C interchange files (`csyntax.json`).
For each rejected function it prints the innermost subexpressions that are
neither a well-typed rvalue nor a well-typed lvalue. The exit code is the
number of rejected files.
-/

open Lean CompCert4Lean CompCert4Lean.Prototype CompCert4Lean.Cfrontend

def lst : Csyntax.exprlist → List Csyntax.expr
  | .Enil => []
  | .Econs a r => a :: lst r

def kids : Csyntax.expr → List Csyntax.expr
  | .Efield l _ _ | .Evalof l _ | .Ederef l _ | .Eaddrof l _ | .Eunop _ l _ | .Ecast l _
  | .Epostincr _ l _ | .Eparen l _ _ => [l]
  | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _ | .Eassignop _ a b _ _
  | .Ecomma a b _ => [a, b]
  | .Econdition a b c _ => [a, b, c]
  | .Ecall a l _ => a :: lst l
  | .Ebuiltin _ _ l _ => lst l
  | _ => []

def tag : Csyntax.expr → String
  | .Eval .. => "Eval" | .Evar .. => "Evar" | .Efield .. => "Efield" | .Evalof .. => "Evalof"
  | .Ederef .. => "Ederef" | .Eaddrof .. => "Eaddrof" | .Eunop .. => "Eunop"
  | .Ebinop .. => "Ebinop" | .Ecast .. => "Ecast" | .Eseqand .. => "Eseqand"
  | .Eseqor .. => "Eseqor" | .Econdition .. => "Econdition" | .Esizeof .. => "Esizeof"
  | .Ealignof .. => "Ealignof" | .Eassign .. => "Eassign" | .Eassignop .. => "Eassignop"
  | .Epostincr .. => "Epostincr" | .Ecomma .. => "Ecomma" | .Ecall .. => "Ecall"
  | .Ebuiltin .. => "Ebuiltin" | .Eloc .. => "Eloc" | .Eparen .. => "Eparen"

partial def bad (ce : Ctypes.composite_env) (e : Csyntax.expr) : Option String :=
  match (kids e).findSome? (bad ce) with
  | some s => some s
  | none => if CsyntaxOk.rOk ce e || CsyntaxOk.lOk ce e then none else some (tag e)

partial def stmtExprs : Csyntax.statement → List Csyntax.expr
  | .Sdo e | .Sreturn (some e) => [e]
  | .Ssequence a b => stmtExprs a ++ stmtExprs b
  | .Sifthenelse e a b => e :: stmtExprs a ++ stmtExprs b
  | .Swhile e s | .Sdowhile e s => e :: stmtExprs s
  | .Sfor a e b c => e :: stmtExprs a ++ stmtExprs b ++ stmtExprs c
  | .Sswitch e ls => e :: cases ls
  | .Slabel _ s => stmtExprs s
  | _ => []
where cases : Csyntax.labeled_statements → List Csyntax.expr
  | .LSnil => []
  | .LScons _ s r => stmtExprs s ++ cases r

def main (args : List String) : IO UInt32 := do
  let mut rejected : UInt32 := 0
  for path in args do
    let value ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let (p, _) ← IO.ofExcept (decodeSource value)
    let ce := p.prog_comp_env
    if CsyntaxOk.programOk p then
      IO.println s!"accepted {path}"
    else
      rejected := rejected + 1
      IO.println s!"rejected {path}"
      for (i, d) in p.prog_defs do
        let name := Foundation.Numbers.Rocq.Coq.posToNat i
        match d with
        | .Gfun (.Internal f) =>
            unless CsyntaxOk.functionOk ce f do
              let found := (stmtExprs f.fn_body).filterMap (bad ce)
              IO.println s!"  function {name}: body {CsyntaxOk.sOk ce f.fn_return f.fn_body}, \
                variables {f.fn_vars.all (fun v => Ctypes.complete_type ce v.2)}, \
                parameters {f.fn_params.all (ClightOk.paramOk ce)}, {found.eraseDups.take 5}"
        | .Gfun (.External ef a r c) =>
            unless CsyntaxOk.fundefOk ce (.External ef a r c) do
              IO.println s!"  external {name}: signature mismatch"
        | .Gvar _ => pure ()
  return rejected
