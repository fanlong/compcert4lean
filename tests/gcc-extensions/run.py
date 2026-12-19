#!/usr/bin/env python3
"""GCC extensions the Lean C frontend supports since lean-c-frontend 348c8ca (the libc string
builtins, `common` and `mode`) and 6708c53 (the overflow, object-size, va_arg_pack and checking
builtins), through both frontends, with the profile's `libc-builtin` and `mode` classes
(lean-c-frontend #114).

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, `both rejected`, `lean rejected`, `ocaml rejected` or `different` (a
known difference, listed in `compare_frontends.py`). A rejection by the Lean frontend must
also carry the expected diagnostic.

Usage: python3 tests/gcc-extensions/run.py [--jobs N] [--artifacts DIR]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compare_frontends import REPO, SCRATCH, compare_unit  # noqa: E402

E, B, L, O, D = "equal", "both rejected", "lean rejected", "ocaml rejected", "different"

# Case: (expected verdict, extra flags).
EXPECTED = {n: (E, []) for n in range(1, 34)}
# CompCert's Elab has no libc builtins, nor the frontend with `--reject=libc-builtin`.
EXPECTED.update({n: (B, []) for n in (1, 2, 3)})
EXPECTED[6] = (E, ["-fcommon"])
# A mode that changes the declared type, which CompCert ignores, or that GCC rejects.
EXPECTED.update({n: (L, []) for n in (9, 10, 11, 12, 15, 16, 17, 18, 20)})
# `__has_builtin` of a libc builtin: 1 for GCC's preprocessor, 0 with `--reject=libc-builtin`.
EXPECTED[22] = (O, [])
# An attribute after a parameter's declarator, which the frontend parses since lean-c-frontend #136.
EXPECTED[23] = (E, [])
# GCC's overflow, object-size and va_arg_pack builtins, unknown to CompCert, and a checking
# builtin, which `libc-builtin` rejects.
EXPECTED.update({n: (B, []) for n in (24, 25, 26, 27, 28, 29)})
# Bit builtins of a constant, which the frontend folds as integer constant expressions.
EXPECTED.update({n: (O, []) for n in (30, 31, 32)})
EXPECTED[33] = (E, ["-D_FORTIFY_SOURCE=2", "-D__OPTIMIZE__"])
# The diagnostic of each Lean rejection.
DIAGNOSTIC = {**{n: "profile.libc-builtin" for n in (1, 2, 3, 28)},
              **{n: "profile.mode" for n in (10, 11, 12, 15, 16, 17, 18, 20)},
              9: "attr.mode-type"}
# The translator's rejections, with Elab's message.
MESSAGE = {n: "use of unknown builtin" for n in (24, 25, 26, 27, 29)}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="gcc-extensions-", dir=SCRATCH))).resolve()
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda case: compare_unit(
            root, folder, case, f"CASE={case}", HERE / "cases.c", [f"-DCASE={case}", *EXPECTED[case][1]],
            "c99"), EXPECTED))
    failures = 0
    for case, record in zip(EXPECTED, records):
        if record["verdict"] != EXPECTED[case][0]:
            failures += 1
            print(f"CASE={case}: {record['verdict']}, expected {EXPECTED[case][0]}")
        elif case in DIAGNOSTIC and f"[{DIAGNOSTIC[case]}]" not in (record.get("lean_error") or ""):
            failures += 1
            print(f"CASE={case}: rejected without [{DIAGNOSTIC[case]}]")
        elif case in MESSAGE and MESSAGE[case] not in (record.get("lean_error") or ""):
            failures += 1
            print(f"CASE={case}: rejected without '{MESSAGE[case]}'")
    print(f"{len(EXPECTED)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
