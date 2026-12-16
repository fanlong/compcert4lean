# Imported correctness suite

The 438 upstream files retain their bytes and paths from
`https://github.com/AbsInt/CompCert-small-tests`, revision
`081175df374260304a5cd78dd3dfaded93dceb41`. `provenance.json` records every
upstream path and SHA-256. `README.md`, `LICENSE`, per-file notices, Makefiles,
scripts, headers, data, generators, and expected outputs are unchanged.
`scripts/import_small_tests.py CHECKOUT` reproduces the import and manifest
from a checkout of that revision using committed Git blobs.

`manifest.json` specifies 139 applicable cases and nine exclusion entries.
Every upstream C file is a case input or explicitly excluded. Exclusions cover
four other-architecture builtin files, `funct1` (a frontend-only negative
argument-count test), the Rocq export group, the two mixed struct ABI modes
that upstream `abi/Runtest` excludes on x86-64, and `regression/alias`, whose
O0 expectation depends on non-portable wild pointer arithmetic. Upstream
condition scripts are preserved: the compiled `funptr2` runs here, and
`packedstruct1` only excludes ARM. Supplemental regressions include omitted
runnable sources with supplied expected results and standalone initializer
fragments compiled to assembly.
`stringlit` and `charlit` retain their upstream “temporarily removed” annotation;
their actual outcomes are reported, with no automatic success allowance.

## Run

Run from the repository root with the prerequisites in `PROTOTYPE.md`:

```sh
python3 scripts/small_tests.py --list
python3 scripts/small_tests.py
python3 scripts/small_tests.py --frontend=ocaml --printer=ocaml
python3 scripts/small_tests.py --suite abi --suite pic
python3 scripts/small_tests.py --test 'regression/volatile*'
python3 scripts/small_tests.py --reference=none --exclude 'abi/*' --exclude regression/NaNs
```

The Lean pipeline uses the driver's default configuration, the Lean C frontend
and the Lean printer, unless `--frontend` or `--printer` selects CompCert's
OCaml one. The reference pipeline is always the pinned `ccomp`, so a run needs
the built CompCert checkout and, for the ABI fixtures, the opam switch's
`ocamlopt`. `--reference=none` runs only the Lean pipeline against the upstream
expected outputs, with no OCaml at all: the ABI cases (whose fixtures the OCaml
generators write) and `regression/NaNs` (whose oracle is `ccomp -interp`) are
then unavailable, so leave them out with `--exclude`, as CI does.

The target is Linux System V x86-64, O0, with the iterated register coalescing allocator and all
existing Lean compiler validators. Defaults are one case at a time and 300
seconds per source compilation, assembly/link, and execution. Use `--jobs`
(1–32), `--compile-timeout`, `--link-timeout`, and `--run-timeout` to override.
`--artifacts` selects a fresh output directory. `--compcert-root` selects
the prepared CompCert 3.17 checkout at the compiler pin documented in
`PROTOTYPE.md`. The executables, and the bridge for an OCaml configuration, are prepared once
per suite.

The existing `scripts/smoke_test.py` command retains its three programs,
integration checks, 120-second compile limit and 10-second run limit.

## Checks

| Group | Oracle |
| --- | --- |
| regression | Upstream stdout, assembly-only extras, or successful exit where upstream has no expected file. `NaNs` compares against the pinned CompCert interpreter. |
| supplemental | Existing upstream stdout or assembly-only standalone fragments. |
| c | Upstream stdout, with `Results/knucleotide-input.txt` and other relative data copied into the working directory. |
| compression | Compress then decompress the exact upstream `LICENSE` bytes; compare the recovered bytes and record the input hash. This fixes upstream's host-dependent choice of dictionary or executable. |
| raytracer | Feed `kal.gml` on stdin and compare generated `kal.ppm` with upstream `Results/kal.ppm`. |
| spass | Run `small_problem.dfg`; require exit zero and `Proof found` in stdout. |
| abi | Generate once with seed 20260922, upstream 500 random functions for fixed/vararg, upstream struct enumeration, and 1000 four-field layouts. Share identical files between Lean, CompCert and GCC; require upstream exit success or exact GCC layout stdout. |
| pic | Build both shared dependencies and `dylib.so`; run the executable with its local library search path and compare `main.reference`. The program exercises `dlopen` and `dlsym`. |

ABI `gcc_to_native` means a GCC caller and Lean/CompCert callee;
`native_to_gcc` reverses them. GCC compilation also uses O0. `--seed` overrides
the recorded ABI seed. No expected output is generated from Lean execution.
Each pipeline runs in a private copy of its group's inputs; the imported corpus
is hash-checked and never used as a generation or execution directory.

## Results

Every selected case runs independently through Lean and pinned CompCert.
`results.json` and `report.md` retain each pipeline's verdict, flags, commands,
timings, versions, source/fixture hashes, stdout/stderr paths and artifacts.
Compilation, assembly, linking, execution and comparison records are distinct.
The Lean compiler's records further distinguish frontend, Lean and assembly
printer rejection. Failures retain the interchange, assembly and diagnostics.

Test verdicts are pass, expected_fail, unexpected_pass, fail, timeout or
unavailable; justified exclusions are listed separately. Frontend/Lean rejection, assembly/link errors, failed
execution and wrong output remain failures. Missing reference/harness results
are unavailable, and never provide a fallback implementation. Any selected
applicable failure, timeout, unavailable result or unexpected pass returns
nonzero. A failure baseline can guide subsequent compiler repair.

## Expected failures

`expected-failures.json` is the one list of the cases the Lean pipeline is
expected to fail. Each entry names the configurations it applies to (the
frontend, the printer, and whether `--flag=-fpic` is given), the category the
Lean failure must have, and the reason. A listed case whose Lean pipeline
fails with that category, while the reference passes, is `expected_fail` and
does not fail the run. Any other failure of a listed case stays a failure, and
a pass is `unexpected_pass`, which fails the run until the entry is removed.
`report.md` lists the applicable entries with their reasons.

With the default Lean frontend and printer, without `-fpic`, the list gives
131 of 139 passes at O0 and at O2. The eight expected failures are:

| Case | Configurations | Category | Reason |
| --- | --- | --- | --- |
| `regression/packedstruct1`, `regression/packedstruct2` | Lean frontend | frontend rejection | `struct __packed__(N)` is CompCert-only syntax, which GCC rejects too. |
| `regression/alignas` | Lean frontend | frontend rejection | `struct _Alignas(N) tag` is CompCert-only syntax, which GCC rejects too. |
| `regression/aligned` | Lean frontend | incorrect output | CompCert puts a member's `aligned` into its type and lets `aligned(1)` lower a member's alignment; GCC and the Lean frontend do neither. |
| `supplemental/charlit` | Lean frontend | incorrect output | For multi-byte UTF-8 in a character constant, CompCert takes the code point, GCC and the Lean frontend the bytes. |
| `regression/extasm` | Lean printer; Lean frontend with the OCaml printer | assembly failure | The inline-assembly templates are placeholders (`"TEST0 out:%0 in:%1"`), which the Lean printer refuses; the bridge's named printer prints no inline assembly. |
| `regression/extern2` | Lean printer, non-PIC | assembly failure | `preemptibleDirect`: the address of libc's `ungetc` is taken with a lone `leaq ungetc(%rip)`, which lean-verified-asm refuses under non-PIC. |
| `spass/small_problem` | Lean printer, non-PIC | assembly failure | `preemptibleDirect`, as for `extern2`, in 15 of SPASS's files. |

The last two are marked `"until": "extern-fn-address"`: the fix that stops
the compiler from emitting a lone `leaq f(%rip)` for a possibly-external
function removes them. `--frontend=ocaml --printer=ocaml` has no expected
failures and passes 139 of 139.

Historical run reports and archived failure investigations live in the separate
`compcert-lean-meta` repository under `investigations/compiler-validation/`.
New runs write their artifacts under `.lake/prototype/small-tests-*` by default.
