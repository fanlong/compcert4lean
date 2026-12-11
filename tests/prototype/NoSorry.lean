import Lean

open Lean

/--
Check all declarations owned by the supplied modules, including private proofs.
The selected-root axiom audit remains a separate transitive check.
-/
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "NoSorry: no modules supplied")
  Lean.initSearchPath (← Lean.findSysroot)
  let modules := args.toArray.map String.toName
  let env ← Lean.importModules (modules.map fun m => { module := m }) {} (level := .private)
  let mut checked : Std.HashSet ModuleIdx := {}
  for m in modules do
    let some idx := env.getModuleIdx? m
      | throw (IO.userError s!"NoSorry: module not loaded: {m}")
    checked := checked.insert idx
  let (count, bad) := env.constants.fold (init := (0, #[])) fun (count, bad) decl info =>
    match env.getModuleIdxFor? decl with
    | some idx =>
      if checked.contains idx then
        let admitted := info.type.hasSorry || (info.value? (allowOpaque := true)).any Expr.hasSorry
        (count + 1, if admitted then bad.push s!"{env.allImportedModuleNames[idx.toNat]!}: {decl}" else bad)
      else (count, bad)
    | none => (count, bad)
  if count == 0 then
    throw (IO.userError "NoSorry: no declarations checked")
  if !bad.isEmpty then
    for entry in bad.qsort (· < ·) do
      IO.eprintln s!"NoSorry: {entry} contains sorryAx"
    throw (IO.userError s!"NoSorry: {bad.size} admitted declaration(s)")
  IO.println s!"NoSorry: checked {count} declarations across {checked.size} project modules"
