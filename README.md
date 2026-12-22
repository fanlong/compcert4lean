# CompCert4Lean

CompCert4Lean is a Lean 4 port of the selected compiler core and proof
development of [CompCert](https://compcert.org/) 3.17. It includes intermediate
languages, operational semantics, compiler passes, and correctness proofs for
the path from typed CompCert C to x86-64 assembly. The project aims to check
that path's semantic-preservation proofs in Lean's kernel; proof completion is
still in progress.

The repository also provides a working C compiler driver for **Linux x86-64
(System V ABI)**. By default every compiler stage is Lean, and no OCaml is
built or run:

```text
C source
  → Lean C frontend (lean-c-frontend, then CompCert4Lean/Import) → typed Csyntax
  → Lean compiler passes and allocation validator → assembly AST
  → Lean assembly expansion and printer, checked by lean-verified-asm → assembly text
  → GCC assembler/linker → executable
```

CompCert's OCaml frontend and printer, run through the OCaml bridge, are still
available with `--frontend=ocaml` and `--printer=ocaml` for one release; see
[Changes when switching to the Lean frontend and printer](#changes-when-switching-to-the-lean-frontend-and-printer).

The executable pipeline supports assembly, object, executable, and shared-library
output. Passing compiler tests demonstrates behavior on the exercised programs;
it does not establish a completed end-to-end verification of the driver,
frontend, serialization, native runtime, or linker. See
[PROTOTYPE.md](PROTOTYPE.md) for the implementation and trust boundary.

## License

We want anyone to be able to study, share and build on as much of CompCert4Lean
as possible. We use MIT for our tools, documentation and other work we can
license independently. CompCert 3.17 requires us to distribute adaptations of
its noncommercial compiler passes under the same INRIA terms. Ported libraries
and imported tests retain their own licenses. The [license guide](LICENSE)
identifies the terms for each part of the repository.

## Quick start: compile one C file

With the [prerequisites](#prerequisites-and-build) installed, run these commands
from the `compcert4lean` repository root to compile an existing `hello.c` and
execute it:

```bash
python3 scripts/compile_c.py hello.c -o hello
./hello
```

Replace `hello.c` with your source file and `hello` with the desired executable
name. To emit assembly or an object file instead:

```bash
python3 scripts/compile_c.py hello.c -S -o hello.s
python3 scripts/compile_c.py hello.c -c -o hello.o
```

For a complete example including the C source, see
[Compile and run one C file](#compile-and-run-one-c-file).

## Prerequisites and build

Commands below run from the `compcert4lean` repository root using Bash.

To build the Lean library and the native executables, install Lean/Lake
through [elan](https://github.com/leanprover/elan) and use the checked-in
[lean-toolchain](lean-toolchain), which pins **Lean 4.38.0-rc2**:

```bash
lake build
```

The default targets are the `CompCert4Lean` library and the three executables
of the driver: `leanFrontend` (C to Csyntax), `leanCompiler` (Csyntax to the
assembly AST) and `leanPrinter` (assembly text), all in `.lake/build/bin/`. For
the C command-line interface, use `scripts/compile_c.py`, which runs them and
the external tools.

Compiling C with the default Lean frontend and printer additionally requires:

- Linux x86-64, Python **3.10+**, GCC and binutils (`gcc`, `as`, `ld`, `ar`),
  and Git.
- A **source checkout** of CompCert at `../CompCert` (or wherever
  `COMPCERT4LEAN_COMPCERT_ROOT` or `--compcert-root` points), pinned to
  **`7b1f02b09954b9b916eb2a91d283c9b5355bf172`** (tag `v3.17`). It must be a Git
  checkout, since the driver checks its revision, but it does not need to be
  configured or built:

  ```bash
  git clone --depth 1 --branch v3.17 https://github.com/AbsInt/CompCert.git ../CompCert
  ```

  Two things are needed from it. Its `runtime/include` headers
  (`stdarg.h`, `stddef.h`, `float.h` and the other freestanding headers) come
  first on the include path, as CompCert's `-stdlib` puts them. Its four x86-64
  runtime sources, `runtime/x86_64/*.S` (`vararg.S` and the unsigned
  int↔float helpers), are assembled with `gcc` into
  `.lake/prototype/runtime/libcompcert.a`, which every executable is linked
  with. The libc headers and libraries are the host's. If the checkout has a
  `compcert.ini`, its `prepro` gives the preprocessor whose system include
  directories are used; otherwise `gcc`'s are.

The OCaml paths (`--frontend=ocaml` or `--printer=ocaml`) and the test suites
that compare with CompCert additionally require:

- opam, with a switch named **`compcert-3.17`**, using **OCaml 4.14.2**, with
  `ocamlfind`, `zarith`, `menhirLib`, and **`yojson.2.2.2`** installed:

  ```bash
  opam install --switch=compcert-3.17 yojson.2.2.2
  ```

- the CompCert checkout above, **built** for Linux x86-64: `ccomp`, the native
  OCaml objects, `.depend.extr`, `tools/modorder`, `compcert.ini` and
  `runtime/libcompcert.a`.

The driver checks tool versions and incrementally builds what the selected
configuration needs: the Lean executables always, and the OCaml bridge only
when `--frontend=ocaml` or `--printer=ocaml` asks for it. It never modifies or
rebuilds the CompCert checkout. See [the setup details](PROTOTYPE.md#setup)
before a first run.

## Compile and run one C file

Create a small program, compile it, and run the resulting executable:

```bash
mkdir -p .lake/examples
cat > .lake/examples/hello.c <<'EOF'
#include <stdio.h>

int main(void) {
    puts("Hello from CompCert4Lean!");
    return 0;
}
EOF
python3 scripts/compile_c.py .lake/examples/hello.c -o .lake/examples/hello
.lake/examples/hello
```

To compile your own file, substitute its path for `.lake/examples/hello.c`.
Common alternatives are:

```bash
python3 scripts/compile_c.py hello.c -O2 -o hello
python3 scripts/compile_c.py hello.c -S -o hello.s
python3 scripts/compile_c.py hello.c -c -o hello.o
python3 scripts/compile_c.py hello.c -std=c11 -Iinclude -DVALUE=7 -lm -o hello
python3 scripts/compile_c.py --help
```

The defaults are **C99**, **O0**, non-PIC/non-PIE, and `-fno-common`.
`-O`, `-O1`, `-O2`, and `-O3` all select the same O2 profile. C11 and C18 are
also supported. Add `--keep-temps` to retain successful compilation artifacts;
failed compilations retain diagnostics and preserve any previous output file.

For multiple inputs, batch manifests, shared libraries, supported flags, and
timeouts, see [compiler commands](PROTOTYPE.md#commands).

To compile with CompCert's OCaml frontend and printer instead, as before this
release, add both options, or set the environment variables to make them the
defaults of every driver and test runner:

```bash
python3 scripts/compile_c.py --frontend=ocaml --printer=ocaml hello.c -o hello
export COMPCERT4LEAN_FRONTEND=ocaml COMPCERT4LEAN_PRINTER=ocaml
```

## Changes when switching to the Lean frontend and printer

The driver's defaults are now `--frontend=lean --printer=lean`. On the
small-test corpus the Lean frontend gives the same Csyntax as CompCert's for
204 of 205 compared units, and the Lean printer gives byte-identical objects
for every program it accepts. What users can notice:

- **Requirements.** No OCaml, opam or CompCert build is needed to compile: only
  a Git checkout of CompCert v3.17, for its `runtime/include` headers and its
  `runtime/x86_64` sources (see [prerequisites](#prerequisites-and-build)).
- **Programs the Lean frontend rejects that CompCert accepts:**
  - CompCert-only syntax: `struct __packed__(N)` and `struct _Alignas(N) tag`,
    which GCC rejects too;
  - `long double` without `-flongdouble` wherever it is written outside the
    system headers, where CompCert rejects it only where C2C meets the type;
  - the pragmas `pack`, `scalar_storage_order`, `weak`, `redefine_extname`,
    `GCC visibility`, a non-default `FENV_ROUND`, and a misplaced or malformed
    `STDC FENV_ACCESS`, which CompCert ignores with a warning;
  - `asm` constraint letters outside the frontend's subset, such as `g` in
    `"rg"`;
  - `mode` attributes that change a declaration's type, which CompCert ignores;
  - `sizeof`, `_Alignof`, `typeof`, `__auto_type` or `_Generic` of a bit-field
    value whose GCC type is not its declared type;
  - an `aligned` on a structure or union member below the member's natural
    alignment, such as `aligned(1)` on a `double`, which CompCert obeys and
    GCC ignores;
  - declarations that GCC 14 also rejects: a block-scope `extern` hidden by a
    block-scope `static`, a call `(g)(1)` of an undeclared `g`, the address of
    `alloca`, and attributes with the wrong number of arguments;
  - two identical qualified declarations of a function, and an implicit
    declaration after a prototype in an ended block, which the translator
    cannot tell apart from invalid programs.
- **Programs the Lean frontend accepts, as GCC does, that CompCert rejects:**
  pragmas where CompCert's parser has none (before a sub-statement, after a
  label, among members, inside a declaration), `__FUNCTION__` and
  `__PRETTY_FUNCTION__`, out-of-range escapes, and `__builtin_bswap*`, `clz*`,
  `ctz*` and `popcount*` of a constant where an integer constant expression is
  required, and more GNU extensions, such as designator ranges, empty braces,
  `__builtin_types_compatible_p` and `sizeof` of `void`.
- **Programs both reject, with the frontend's diagnostic instead of
  CompCert's:** `asm` labels, explicit register variables, casts to a
  structure or union, and calls of libc or checking builtins.
- **Programs compiled differently:**
  - an `aligned` attribute on a declaration belongs to the declaration, as in
    GCC, and does not enter its type, so a `sizeof` operand that names the
    object has the plain type;
  - a multi-byte UTF-8 character constant takes its bytes, as in GCC, not its
    code point;
  - `__builtin_constant_p(&f)` is 0, as in GCC, not 1;
  - the `<math.h>` classification macros are the frontend's own `_Generic`
    selections, and the `long double` macros (`__SIZEOF_LONG_DOUBLE__`,
    `__LDBL_*__`) describe binary64;
  - CompCert's warnings are not printed.
- **Programs the Lean printer refuses**, because lean-verified-asm checks every
  instruction, relocation and symbol before printing:
  - inline-assembly templates that are not x86 instructions it knows, and the
    other unsupported forms listed in [tests/inline-asm](tests/inline-asm/).

The small tests' expected failures under the defaults, with their reasons, are
listed in [tests/small-tests/SUITE.md](tests/small-tests/SUITE.md#expected-failures).

**To get the old behaviour back,** pass `--frontend=ocaml --printer=ocaml` to
`compile_c.py`, `compile_batch.py` jobs, `small_tests.py` or `smoke_test.py`, or
set `COMPCERT4LEAN_FRONTEND=ocaml COMPCERT4LEAN_PRINTER=ocaml`. These run CompCert's
OCaml frontend and printer through the OCaml bridge exactly as before, and need
the opam switch and the built CompCert. Either option can also be given alone.

**The OCaml bridge will be removed in a later release,** together with
`--frontend=ocaml`, `--printer=ocaml`, the interchange codecs and the OCaml build
requirements. A CompCert checkout will then be needed only for its runtime
sources and headers, and for the test suites that compare with `ccomp`.

## Run tests

The test runners compare the Lean compiler with CompCert's own `ccomp`, so
they need the built CompCert checkout and the opam switch even though the
driver's default configuration does not. They compile through the defaults,
the Lean frontend and printer, and accept `--frontend=ocaml --printer=ocaml` for
the OCaml configuration. Start with the smoke suite:

```bash
python3 scripts/smoke_test.py
python3 scripts/smoke_test.py --frontend=ocaml --printer=ocaml
```

It compiles and runs three upstream programs independently through Lean and
CompCert, compares their output with the upstream expected bytes, and exercises
driver error handling, output modes, serialization, and allocation validation.
A failed check makes the command exit nonzero.

List or select cases from the imported correctness suite:

```bash
python3 scripts/small_tests.py --list
python3 scripts/small_tests.py --suite regression
python3 scripts/small_tests.py --test 'regression/volatile*'
```

Run the full applicable corpus under each optimization profile:

```bash
python3 scripts/small_tests.py --optimization O0
python3 scripts/small_tests.py --optimization O2
```

For focused allocator checks and the broader runtime/trust checks:

```bash
lake build allocatorTests
.lake/build/bin/allocatorTests
python3 tests/allocator/test_interchange.py
python3 tests/prototype/verify_o2.py
```

Runners print their artifact directories under `.lake/prototype/`, containing
results, commands, diagnostics, and generated outputs. The full corpus takes
longer than the smoke suite; its selection rules, exclusions, and deadlines
are documented in [SUITE.md](tests/small-tests/SUITE.md). See
[tests/README.md](tests/README.md) for the complete test command index.

## Source map

| Path | Contents |
| --- | --- |
| [CompCert4Lean.lean](CompCert4Lean.lean) | Top-level library imports |
| [CompCert4Lean/Driver/](CompCert4Lean/Driver/) | Compiler pass composition and correctness statements/proofs |
| [CompCert4Lean/Cfrontend/](CompCert4Lean/Cfrontend/), [Backend/](CompCert4Lean/Backend/) | Source/intermediate languages, semantics, transformations, and proofs |
| [CompCert4Lean/X86/](CompCert4Lean/X86/), [X86_64/](CompCert4Lean/X86_64/) | Target-specific definitions and proofs |
| [CompCert4Lean/Foundation/](CompCert4Lean/Foundation/), [Lib/](CompCert4Lean/Lib/), [Common/](CompCert4Lean/Common/) | Shared infrastructure, arithmetic, and floating-point (on lean-hardware-float) |
| [CompCert4Lean/Allocator/](CompCert4Lean/Allocator/) | Lean-native register allocation |
| [CompCert4Lean/Import/](CompCert4Lean/Import/), [LeanFrontend.lean](LeanFrontend.lean) | The Lean C frontend's translation to Csyntax (`leanFrontend`) |
| [CompCert4LeanAsm/](CompCert4LeanAsm/) | Lean assembly expansion and printer on lean-verified-asm (`leanPrinter`) |
| [CompCert4Lean/Prototype/](CompCert4Lean/Prototype/), [bridge/](bridge/) | Native Lean entry point, interchange codecs, and the OCaml bridge (`--frontend=ocaml`, `--printer=ocaml`) |
| [scripts/](scripts/), [tests/](tests/) | Compiler drivers, reusable test runners, fixtures, and trust checks |

## Contributors and coding agents

Start with the source map and the documentation for the component you intend
to change. [tests/README.md](tests/README.md) lists focused checks, while
[PROTOTYPE.md](PROTOTYPE.md) explains how executable integration connects to
the formal compiler. Build and test artifacts belong under `.lake/`.

## Further reading

| Document | Use it for |
| --- | --- |
| [PROTOTYPE.md](PROTOTYPE.md) | Toolchain setup, compiler options, adapters, trust boundary, and benchmarks |
| [tests/README.md](tests/README.md) | Focused and full regression commands |
| [tests/smoke/README.md](tests/smoke/README.md) | Smoke fixtures, provenance, and expected output |
| [tests/small-tests/SUITE.md](tests/small-tests/SUITE.md) | Correctness corpus, selection, exclusions, and reporting |
| [CompCert4Lean/Allocator/README.md](CompCert4Lean/Allocator/README.md) | Allocation algorithm, validation, target limits, and focused tests |
| [tests/optimization/README.md](tests/optimization/README.md) | Runtime optimization proofs, trust audits, and recorded performance |

The OCaml bridge, used only by `--frontend=ocaml` and `--printer=ocaml`, links
upstream CompCert components, whose licensing terms remain those of the pinned
CompCert checkout. The imported small-test corpus
retains its own [license](tests/small-tests/LICENSE) and
[upstream README](tests/small-tests/README.md).
