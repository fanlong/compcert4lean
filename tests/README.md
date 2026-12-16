# Tests

Run these commands from the repository root after the setup in
[PROTOTYPE.md](../PROTOTYPE.md):

```sh
lake build allocatorTests allocatorTestsComplete coreDiagnostics floatDiff
.lake/build/bin/allocatorTests
.lake/build/bin/allocatorTestsComplete
.lake/build/bin/coreDiagnostics
.lake/build/bin/floatDiff
python3 tests/allocator/test_interchange.py
python3 tests/prototype/test_framework.py
python3 tests/prototype/test_batch.py
python3 tests/prototype/test_c_standard.py
python3 tests/prototype/test_extern_address.py
python3 tests/prototype/test_print_named.py
python3 tests/prototype/test_optimization.py
python3 tests/prototype/test_frontend_premises.py
python3 tests/prototype/test_builtin_cast.py
python3 tests/prototype/test_benchmarks.py
python3 scripts/smoke_test.py
python3 scripts/smoke_test.py --frontend=ocaml --printer=ocaml
python3 scripts/small_tests.py --optimization O0
python3 scripts/small_tests.py --optimization O2
python3 scripts/small_tests.py --optimization O0 --frontend=ocaml --printer=ocaml
python3 scripts/small_tests.py --optimization O2 --frontend=ocaml --printer=ocaml
python3 scripts/small_tests.py --optimization O0 --allocator complete
python3 scripts/small_tests.py --optimization O2 --allocator complete
python3 tests/inline-asm/run.py
python3 tests/inline-asm/run.py --frontend=lean
python3 tests/inline-asm/frontends.py
python3 tests/long-double/run.py
python3 tests/permissive/run.py
python3 tests/source-facts/run.py
python3 tests/reject-classes/run.py
python3 tests/gcc-extensions/run.py
python3 tests/alignment/run.py
python3 scripts/benchmarks.py
```

`COMPCERT4LEAN_ALLOCATOR=complete` runs any of the Python checks against the
completeness pipeline (`leanCompiler --allocator=complete`).

The drivers and runners compile through the default configuration, the Lean
C frontend and the Lean printer, unless `--frontend=ocaml` or `--printer=ocaml`
(or `COMPCERT4LEAN_FRONTEND` and `COMPCERT4LEAN_PRINTER`) select CompCert's
OCaml ones. The checks of the OCaml bridge itself (`test_interchange.py`,
`test_framework.py`, `test_batch.py`, `test_bridge_server.py`,
`test_c_standard.py`, `test_print_named.py`, `test_frontend_premises.py` and
`test_frontend_checker.py`) always select the OCaml configuration. The small
tests' expected failures for each configuration, with their reasons, are in
[small-tests/expected-failures.json](small-tests/expected-failures.json) and
[SUITE.md](small-tests/SUITE.md#expected-failures).

[small-tests/SUITE.md](small-tests/SUITE.md) describes the imported correctness
corpus, expected outputs, exclusions, stage deadlines and reporting.
[optimization/README.md](optimization/README.md) describes the compiler runtime
regressions. `floatDiff` ([floats/Main.lean](floats/Main.lean)) compares
`Lib/Floats` with lean-hardware-float's `X86Float` on raw bits; `floatDiff N` runs N‰ of the full 48M-case sample (CI uses 100) and `floatDiff 0`
runs only the edge values. `python3 tests/prototype/verify_o2.py` combines the focused O2,
allocator, smoke, codec, build and transitive axiom checks.

Generated artifacts stay under the ignored `.lake/` directory. Historical run
reports, agent logs and archive tooling are maintained in `compcert-lean-meta`
under `investigations/compiler-validation/` and `scripts/`.
