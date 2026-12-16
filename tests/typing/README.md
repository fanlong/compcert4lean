# RTL typing regressions

Counterexamples to "every RTL pass before Allocation preserves
`wt_function`", recorded while working on allocator completeness
(`CompCert4Lean/Allocator/Complete/COMPLETENESS-PLAN.md`, §3).

- `CSESignature.lean`: CSE merges two calls to one `EF_runtime` helper made
  at different call-site signatures, producing an ill-typed move. Checked in
  CI as an expected failure. Not reachable from C source.
- `ConstpropLea32.lean`: Constprop used to fold a 32-bit `Olea (Aglobal ..)`
  (RTL type `Tint`) to a pointer constant of type `Tlong`. In the completeness
  pipeline (`Constprop.transf_program true`) Constprop keeps a rewrite only if
  it type-checks, and CI checks the result is well typed.
  Not reachable from C source: x86-64 Selection never emits 32-bit `Olea` with
  `Aglobal` or `Ainstack`.
- `inline_signature_mismatch.c`: at `-O2`, Inlining expands a direct call
  through a cast to a different signature. Pinned upstream `ccomp -O2` and the
  Lean compiler both reject it with "bad definition/use of variable". Not run
  automatically, because it needs the CompCert frontend:
  `COMPCERT4LEAN_COMPCERT_ROOT=... python3 scripts/compile_c.py -O2 -S tests/typing/inline_signature_mismatch.c`
  should fail.
