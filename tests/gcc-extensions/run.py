#!/usr/bin/env python3
"""GCC extensions the Lean C frontend supports since lean-c-frontend 348c8ca (the libc string
builtins, `common`, `mode(SF)` and `mode(DF)`), through both frontends.

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, `both rejected`, `lean rejected`, `ocaml rejected` or `different` (a
known difference, listed in `compare_frontends.py`).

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
EXPECTED = {n: (E, []) for n in range(1, 13)}
# CompCert's Elab has no libc builtins.
EXPECTED.update({n: (B, []) for n in (1, 2, 3)})
EXPECTED[6] = (E, ["-fcommon"])
# A floating mode on an integer type: GCC's error. CompCert ignores `mode`.
EXPECTED[9] = (L, [])
# A mode that changes the declared type: CompCert ignores it.
EXPECTED.update({n: (D, []) for n in (10, 11, 12)})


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
        elif case in (1, 2, 3) and "use of unknown builtin" not in (record.get("lean_error") or ""):
            failures += 1
            print(f"CASE={case}: rejected without Elab's diagnostic")
    print(f"{len(EXPECTED)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
