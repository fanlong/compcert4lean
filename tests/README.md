# Tests

Run these commands from the repository root after the setup in
[PROTOTYPE.md](../PROTOTYPE.md):

```sh
lake build allocatorTests coreDiagnostics floatDiff
.lake/build/bin/allocatorTests
.lake/build/bin/coreDiagnostics
.lake/build/bin/floatDiff
python3 tests/allocator/test_interchange.py
python3 tests/prototype/test_framework.py
python3 tests/prototype/test_batch.py
python3 tests/prototype/test_c_standard.py
python3 tests/prototype/test_print_named.py
python3 tests/prototype/test_optimization.py
python3 tests/prototype/test_benchmarks.py
python3 scripts/smoke_test.py
python3 scripts/small_tests.py --optimization O0
python3 scripts/small_tests.py --optimization O2
python3 tests/inline-asm/run.py
python3 tests/inline-asm/run.py --frontend=lean
python3 scripts/compare_frontends.py tests/inline-asm/operands.c --flag=-finline-asm
python3 tests/long-double/run.py
python3 tests/permissive/run.py
python3 tests/source-facts/run.py
python3 tests/reject-classes/run.py
python3 tests/gcc-extensions/run.py
python3 scripts/benchmarks.py
```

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
