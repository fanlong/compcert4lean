import CompCert4Lean.Import.Main

/-! The `leanFrontend` executable. Its entry point lives outside
`CompCert4Lean/` so that importing every library module (as
`tests/prototype/NoSorry.lean` does) meets only one `main`. -/

def main (args : List String) : IO UInt32 := CompCert4Lean.Import.run args
