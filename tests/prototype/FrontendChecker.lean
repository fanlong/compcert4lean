import CompCert4Lean.Prototype.Main
import CompCert4Lean.Cfrontend.CsyntaxOk
import CompCert4Lean.Cfrontend.CsyntaxTy
import CompCert4Lean.Cfrontend.FrontendFresh
import CompCert4Lean.Cfrontend.FrontendForms
import CompCert4Lean.Cfrontend.FrontendHelpers
import CompCert4Lean.Backend.SelectionReady
import CompCert4Lean.Allocator.Complete.BuiltinShapesSimplExpr
import CompCert4Lean.Cfrontend.SimplExprReady
import CompCert4Lean.Cfrontend.GlobalsDeclared

/-!
Runs `CsyntaxOk.programOk` and `CsyntaxTy.programTy` on CompCert C
interchange files (`csyntax.json`). For each rejected function it prints the
innermost subexpressions that are neither a well-typed rvalue nor a well-typed
lvalue. On accepted files it checks `FrontendFresh.FreshIdents`,
`FrontendForms.SourceForm`, `FrontendForms.StackFits`,
`FrontendHelpers.HelpersDeclared`, `FrontendHelpers.HelperUnique`,
`FrontendHelpers.NoHelperRefs` and the builtin premise
`BuiltinShapesSimplExpr.CsyntaxReadyProgram` and the control check
`SimplExprReady.cxProgramReady` and `GlobalsDeclared.globalsDeclaredB` (the
Unusedglob hypothesis, stated on the source), runs SimplExpr and checks
`SimplLocalsTy.functionPre` and the freshness hypothesis
`CsyntaxTy.TempsFreshE` on its output, then SimplLocals and checks `ClightTy.programTy` on the result,
then Cshmgen and Cminorgen and checks `SelectionReady.CmFunReady` on every Cminor function,
printing the statements it rejects. The exit code is the number of rejected
files.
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

partial def tyBad (ce : Ctypes.composite_env) (vty : Common.AST.ident → Ctypes.type → Bool)
    (v : Bool) (e : Csyntax.expr) : Option String :=
  match (kids e).findSome? (tyBad ce vty true) with
  | some s => some s
  | none => if CsyntaxTy.rTy ce vty v e || CsyntaxTy.lTy ce vty e then none else some (tag e)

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

partial def clKids : Clight.expr → List Clight.expr
  | .Ederef b _ | .Eaddrof b _ | .Eunop _ b _ | .Ecast b _ | .Efield b _ _ => [b]
  | .Ebinop _ a b _ => [a, b]
  | _ => []

partial def clTag : Clight.expr → String
  | .Econst_int .. => "Econst_int" | .Econst_float .. => "Econst_float"
  | .Econst_single .. => "Econst_single" | .Econst_long .. => "Econst_long"
  | .Evar .. => "Evar" | .Etempvar .. => "Etempvar" | .Ederef .. => "Ederef"
  | .Eaddrof .. => "Eaddrof" | .Eunop .. => "Eunop" | .Ebinop .. => "Ebinop"
  | .Ecast .. => "Ecast" | .Efield .. => "Efield" | .Esizeof .. => "Esizeof"
  | .Ealignof .. => "Ealignof"

partial def clBad (ce : Ctypes.composite_env) (te : Common.AST.ident → Common.AST.typ)
    (e : Clight.expr) : Option String :=
  match (clKids e).findSome? (clBad ce te) with
  | some s => some s
  | none => if ClightTy.exprTy ce te e then none else some (clTag e)

partial def clStmts (ce : Ctypes.composite_env) (te : Common.AST.ident → Common.AST.typ)
    (tyret : Ctypes.type) : Clight.statement → List String
  | .Ssequence a b | .Sloop a b => clStmts ce te tyret a ++ clStmts ce te tyret b
  | .Sifthenelse e a b =>
      (if ClightTy.stmtTy ce te tyret (.Sifthenelse e .Sskip .Sskip) then [] else
        ["if " ++ ((clBad ce te e).getD "cond")]) ++
        clStmts ce te tyret a ++ clStmts ce te tyret b
  | .Sswitch e ls => (if ClightTy.exprTy ce te e then [] else ["switch"]) ++
      (if ClightTy.lblKeys (ClightTy.modOf (ClightTy.swLong (Clight.typeof e))) ls then [] else
        ["switch labels"]) ++ cases ls
  | .Slabel _ s => clStmts ce te tyret s
  | s => if ClightTy.stmtTy ce te tyret s then [] else
      [match s with
       | .Sassign a b => "assign " ++ ((clBad ce te a).getD "") ++ "/" ++ ((clBad ce te b).getD "cast")
       | .Sset _ b => "set " ++ ((clBad ce te b).getD "temp")
       | .Scall _ b _ => "call " ++ ((clBad ce te b).getD "args/result")
       | .Sbuiltin .. => "builtin"
       | .Sreturn _ => "return"
       | _ => "other"]
where cases : Clight.labeled_statements → List String
  | .LSnil => []
  | .LScons _ s r => clStmts ce te tyret s ++ cases r

def main (args : List String) : IO UInt32 := do
  let mut rejected : UInt32 := 0
  for path in args do
    let value ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let (p, _) ← IO.ofExcept (decodeSource value)
    let ce := p.prog_comp_env
    if CsyntaxOk.programOk p then
      IO.println s!"accepted {path}"
      unless CsyntaxTy.programTy p do
        rejected := rejected + 1
        IO.println "  CompCert C typing rejected"
        for (i, d) in p.prog_defs do
          match d with
          | .Gfun (.Internal f) =>
              unless CsyntaxTy.functionTy ce f do
                let vty := CsyntaxTy.localTyC f
                let found := (stmtExprs f.fn_body).filter (fun e => !CsyntaxTy.rTy ce vty true e)
                IO.println s!"  function {Foundation.Numbers.Rocq.Coq.posToNat i}: \
                  body {CsyntaxTy.sTy ce vty f.fn_return f.fn_body} \
                  {(found.filterMap (tyBad ce vty true)).eraseDups.take 6}"
          | _ => pure ()
      let configuration ← IO.ofExcept (decodeConfiguration value)
      let (_, fresh) ← IO.ofExcept (decodeSource value)
      unless FrontendFresh.freshIdentsB fresh p do
        rejected := rejected + 1
        IO.println "  FreshIdents rejected"
      unless FrontendForms.sourceFormB p do
        rejected := rejected + 1
        IO.println "  SourceForm rejected"
      unless FrontendForms.stackFitsB p do
        rejected := rejected + 1
        IO.println "  StackFits rejected"
      unless FrontendHelpers.helpersDeclaredB p do
        rejected := rejected + 1
        IO.println "  HelpersDeclared rejected"
      unless FrontendHelpers.helperUniqueB p do
        rejected := rejected + 1
        IO.println "  HelperUnique rejected"
      unless FrontendHelpers.noHelperRefsB p do
        rejected := rejected + 1
        IO.println "  NoHelperRefs rejected"
      unless Allocator.Complete.BuiltinShapesSimplExpr.csyntaxReadyB p do
        rejected := rejected + 1
        IO.println "  CsyntaxReadyProgram rejected"
      unless Cfrontend.SimplExprReady.cxProgramReady p do
        rejected := rejected + 1
        IO.println "  cxProgramReady rejected"
      unless Cfrontend.GlobalsDeclared.globalsDeclaredB p do
        rejected := rejected + 1
        IO.println "  globalsDeclared rejected"
      match SimplExpr.transl_program fresh p with
      | .Error _ =>
        rejected := rejected + 1
        IO.println "  SimplExpr failed"
      | .OK p1 =>
        for (i, d) in p1.prog_defs do
          match d with
          | .Gfun (.Internal f) =>
              let tn := f.fn_temps.map Prod.fst
              let fresh := tn.Nodup && tn.all fun t =>
                !((f.fn_params ++ f.fn_vars).map Prod.fst).contains t
              unless SimplLocalsTy.functionPre p1.prog_comp_env f && fresh do
                rejected := rejected + 1
                IO.println s!"  SimplLocals input check rejected function \
                  {Foundation.Numbers.Rocq.Coq.posToNat i}: fresh {fresh}"
          | _ => pure ()
        match SimplLocals.transf_program configuration p1 with
        | .Error _ => IO.println "  SimplLocals failed"
        | .OK p2 =>
          match Cshmgen.transl_program p2 with
          | .Error _ => IO.println "  Cshmgen failed"
          | .OK p3 =>
            match Cminorgen.transl_program p3 with
            | .Error _ => IO.println "  Cminorgen failed"
            | .OK p4 =>
              for (i, d) in p4.prog_defs do
                match d with
                | .Gfun (.Internal f) =>
                    unless Backend.SelectionReady.cmFunReadyB f do
                      rejected := rejected + 1
                      let V := fun x => decide (x ∈ f.fn_params ++ f.fn_vars)
                      let lb := Backend.SelectionReady.cmLabels f.fn_body
                      let rv := decide (f.fn_sig.sig_res ≠ .Xvoid)
                      let vars := Backend.SelectionReady.cmReadyB V true 100000 f.fn_body
                      let body := Backend.SelectionReady.cmReadyB V rv 0 f.fn_body
                      let gotos := (Backend.SelectionReady.cmGotos f.fn_body).all (· ∈ lb)
                      IO.println s!"  CmFunReady rejected function \
                        {Foundation.Numbers.Rocq.Coq.posToNat i}: vars {vars}, body {body}, \
                        labels {decide lb.Nodup}, gotos {gotos}"
                | _ => pure ()
          unless ClightTy.programTy p2 do
            rejected := rejected + 1
            IO.println s!"  Clight typing rejected"
            for (i, d) in p2.prog_defs do
              match d with
              | .Gfun (.Internal f) =>
                  unless ClightTy.functionTy p2.prog_comp_env f do
                    let te := ClightTy.tenv f
                    let params := f.fn_params.all (fun q => ClightTy.tEq (te q.1) (ClightTy.T q.2))
                    IO.println s!"  function {Foundation.Numbers.Rocq.Coq.posToNat i}: params {params} \
                      {(clStmts p2.prog_comp_env te f.fn_return f.fn_body).eraseDups.take 6}"
              | _ => pure ()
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
