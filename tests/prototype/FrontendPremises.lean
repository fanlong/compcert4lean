import CompCert4Lean.Prototype.Main
import CompCert4Lean.Cfrontend.FrontendHelpers

/-!
Runs the executable checks of the §7 Csyntax premises on CompCert C
interchange files (`csyntax.json`): fresh identifiers (`freshIdentsB`), source
form, external signatures and stack sizes (`FrontendForms`), and the
runtime-helper predicates (`FrontendHelpers`). It prints each failing check
with its file, and exits with 1 if any check fails.
-/

open Lean CompCert4Lean CompCert4Lean.Prototype CompCert4Lean.Cfrontend

def main (args : List String) : IO UInt32 := do
  let mut failures : UInt32 := 0
  for path in args do
    let value ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let (p, ctx) ← IO.ofExcept (decodeSource value)
    let checks := [("FreshIdents", FrontendFresh.freshIdentsB ctx p),
      ("SourceForm", FrontendForms.sourceFormB p), ("ExtSigs", FrontendForms.extSigsB p),
      ("StackFits", FrontendForms.stackFitsB p),
      ("NoHelperRefs", FrontendHelpers.noHelperRefsB p),
      ("HelperUnique", FrontendHelpers.helperUniqueB p),
      ("HelpersDeclared", FrontendHelpers.helpersDeclaredB p)]
    for (name, ok) in checks do
      unless ok do
        failures := failures + 1
        IO.println s!"{name} fails on {path}"
  IO.println s!"checked {args.length} files, {failures} failures"
  return if failures = 0 then 0 else 1
