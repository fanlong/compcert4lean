#!/usr/bin/env python3
"""Inline assembly through `--printer=lean` (`-finline-asm`).

* templates.c: compiled at O0 and O2, with and without `-fpic` and `-fcommon`, through the
  OCaml and the Lean printer (`printer_equality.run_unit`); every object must be byte-identical.
* refused.c: each CASE must be refused by the Lean printer with the expected diagnostic, and
  compiled by the OCaml printer.

With `--frontend=lean`, the Lean side is the all-Lean configuration (`--frontend=lean
--printer=lean`), as in `printer_equality.py --frontend=lean`.

Usage: python3 tests/inline-asm/run.py [--frontend=lean] [--jobs N] [--artifacts DIR]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compile_c import parse_args as compiler_options  # noqa: E402
from printer_equality import run_unit  # noqa: E402
from prototype import BUILD, REPO, CompileError, compile_source, prepare  # noqa: E402

VARIANTS = [(o, v) for o in ("O0", "O2") for v in ([], ["-fpic"], ["-fcommon"], ["-fpic", "-fcommon"])]

# CASE of refused.c: the function and a part of the library's diagnostic.
REFUSED = {
    1: ("cache_flush", "unknown or unsupported instruction `clflush`"),
    2: ("timestamp_p", "needs CPU feature rdtscp"),
    3: ("carry_in", "reads CF without setting it first on every path"),
    4: ("after_undefined", "reads ZF without setting it first on every path"),
    5: ("add_to", 'without the "memory" clobber'),
    6: ("swap_in_place", "writes %rdi, which is neither an output nor a clobber"),
    7: ("loop", "label definition `1:`"),
    8: ("raw_byte", "directive `.byte`"),
    9: ("push_pop", "writes %rsp"),
}


def refused(case, folder, root, timeout, frontend):
    function, expected = REFUSED[case]
    work = folder / f"refused-{case}"
    work.mkdir(parents=True, exist_ok=True)
    common = [str(HERE / "refused.c"), "-finline-asm", f"-DCASE={case}", "-O2", "-S",
              "--compcert-root", str(root)]
    try:
        compile_source(compiler_options([*common, "--frontend=ocaml", "--printer=ocaml", "-o", str(work / "ocaml.s")]),
                       prepared=True, artifact_dir=work / "ocaml", timeout=timeout)
    except CompileError as error:
        return f"refused.c CASE={case}: the OCaml printer fails: {str(error).splitlines()[0]}"
    try:
        compile_source(compiler_options([*common, "--printer=lean", f"--frontend={frontend}",
                                         "-o", str(work / "lean.s")]),
                       prepared=True, artifact_dir=work / "lean", timeout=timeout)
    except CompileError as error:
        message = str(error)
        if f"inline assembly in function `{function}` is refused" in message and expected in message:
            return None
        return f"refused.c CASE={case}: unexpected diagnostic: {message[:400]}"
    return f"refused.c CASE={case}: accepted by the Lean printer"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compile-timeout", type=float, default=300)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--frontend", choices=["ocaml", "lean"], default="ocaml")
    options = parser.parse_args()
    if not 1 <= options.jobs <= 32:
        parser.error("--jobs must be between 1 and 32")
    root = options.compcert_root.resolve()
    BUILD.mkdir(parents=True, exist_ok=True)
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="inline-asm-", dir=BUILD))).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    print(f"Artifacts: {folder}", flush=True)
    prepare(root, configurations=[("ocaml", "ocaml"), (options.frontend, "lean")])
    unit = ("inline-asm:templates.c", HERE / "templates.c", ["-finline-asm"])
    unit_options = SimpleNamespace(compcert_root=root, compile_timeout=options.compile_timeout,
                                   frontend=options.frontend)
    failures = []
    with ThreadPoolExecutor(max_workers=options.jobs) as executor:
        results = list(executor.map(lambda v: run_unit(unit, v, folder, unit_options), VARIANTS))
        problems = list(executor.map(
            lambda c: refused(c, folder, root, options.compile_timeout, options.frontend), sorted(REFUSED)))
    for result in results:
        label = f"templates.c {result['optimization']} {' '.join(result['flags'])}".strip()
        print(f"{label}: {result['status']}")
        if result["status"] != "identical":
            failures.append(f"{label}: {result['status']} {result.get('error') or result.get('differences', '')}")
    for case, problem in zip(sorted(REFUSED), problems):
        print(f"refused.c CASE={case}: {'refused as expected' if problem is None else problem}")
        if problem is not None:
            failures.append(problem)
    print(f"{len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (CompileError, OSError) as error:
        print(f"inline-asm: {error}", file=sys.stderr)
        sys.exit(1)
