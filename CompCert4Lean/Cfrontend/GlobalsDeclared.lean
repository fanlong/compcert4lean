import CompCert4Lean.Cfrontend.Csyntax

/-!
# Every referenced global is declared

`globalsDeclaredB` is an executable check on CompCert C programs. A variable
that is neither a parameter nor a local of its function, a symbol whose
address a global initialiser takes, and a public name must each be defined or
declared in the program (or be `main`). Unusedglob fails with "reference to
undefined global" on exactly such references.
-/

namespace CompCert4Lean.Cfrontend.GlobalsDeclared

open CompCert4Lean.Common.AST

mutual
  /-- The variables an expression mentions. -/
  def exprVars : Csyntax.expr → List ident
    | .Evar x _ => [x]
    | .Efield a _ _ | .Evalof a _ | .Ederef a _ | .Eaddrof a _ | .Eunop _ a _ | .Ecast a _
    | .Epostincr _ a _ | .Eparen a _ _ => exprVars a
    | .Ebinop _ a b _ | .Eseqand a b _ | .Eseqor a b _ | .Eassign a b _
    | .Eassignop _ a b _ _ | .Ecomma a b _ => exprVars a ++ exprVars b
    | .Econdition a b c _ => exprVars a ++ exprVars b ++ exprVars c
    | .Ecall a al _ => exprVars a ++ exprlistVars al
    | .Ebuiltin _ _ al _ => exprlistVars al
    | .Eval .. | .Esizeof .. | .Ealignof .. | .Eloc .. => []

  def exprlistVars : Csyntax.exprlist → List ident
    | .Enil => []
    | .Econs a al => exprVars a ++ exprlistVars al
end

mutual
  /-- The variables a statement mentions. -/
  def stmtVars : Csyntax.statement → List ident
    | .Sskip | .Sbreak | .Scontinue | .Sgoto _ | .Sreturn none => []
    | .Sdo e | .Sreturn (some e) => exprVars e
    | .Ssequence s1 s2 => stmtVars s1 ++ stmtVars s2
    | .Sifthenelse e s1 s2 => exprVars e ++ stmtVars s1 ++ stmtVars s2
    | .Swhile e s | .Sdowhile e s => exprVars e ++ stmtVars s
    | .Sfor s1 e s3 s4 => stmtVars s1 ++ exprVars e ++ stmtVars s3 ++ stmtVars s4
    | .Sswitch e ls => exprVars e ++ lsVars ls
    | .Slabel _ s => stmtVars s

  def lsVars : Csyntax.labeled_statements → List ident
    | .LSnil => []
    | .LScons _ s ls => stmtVars s ++ lsVars ls
end

/-- `x` is defined or declared in `p`, or is its `main`. -/
def defined (p : Csyntax.program) (x : ident) : Bool :=
  decide (x ∈ p.prog_defs.map Prod.fst) || decide (x = p.prog_main)

def funOk (p : Csyntax.program) (f : Csyntax.function) : Bool :=
  (stmtVars f.fn_body).all fun x =>
    decide (x ∈ (f.fn_params ++ f.fn_vars).map Prod.fst) || defined p x

def initOk (p : Csyntax.program) : init_data → Bool
  | .Init_addrof x _ => defined p x
  | _ => true

/-- The check. -/
def globalsDeclaredB (p : Csyntax.program) : Bool :=
  (p.prog_defs.all fun d =>
    match d.2 with
    | .Gfun (.Internal f) => funOk p f
    | .Gfun _ => true
    | .Gvar gv => gv.gvar_init.all (initOk p)) &&
  p.prog_public.all (defined p)

end CompCert4Lean.Cfrontend.GlobalsDeclared
