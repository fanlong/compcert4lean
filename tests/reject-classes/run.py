#!/usr/bin/env python3
"""The GNU C that the Lean C frontend's profile classes asm-label, register-variable,
nonscalar-cast and bit-field-type reject (lean-c-frontend #102), through both frontends.

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, `both rejected`, `lean rejected`, `ocaml rejected` or `different` (a
known difference, listed in `compare_frontends.py`).

A rejection by the Lean frontend must also carry the diagnostic of the case's class.

Usage: python3 tests/reject-classes/run.py [--jobs N] [--artifacts DIR] [--verbose]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compare_frontends import REPO, SCRATCH, compare_unit  # noqa: E402

E, B, L, O = "equal", "both rejected", "lean rejected", "ocaml rejected"

EXPECTED = {n: E for n in range(1, 22)}
# CompCert's parser has no asm labels on declarations, and Elab no cast to a structure or union.
EXPECTED.update({n: B for n in range(1, 7)})
# GCC's type of a bit-field value, which CompCert reads with the declared type: CompCert has no
# `__typeof__`, `__alignof__ (expression)` or `__auto_type` (9, 10, 13), and accepts the others.
EXPECTED.update({7: L, 8: L, 9: B, 10: B, 11: L, 12: L, 13: B})
# The diagnostic of each Lean rejection.
DIAGNOSTIC = {1: "profile.register-variable", 2: "profile.asm-label",
              **{n: "profile.nonscalar-cast" for n in range(3, 7)},
              **{n: "profile.bit-field-type" for n in range(7, 14)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--verbose", action="store_true", help="print each case's diagnostics")
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="reject-classes-", dir=SCRATCH))).resolve()
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda case: compare_unit(
            root, folder, case, f"CASE={case}", HERE / "cases.c", [f"-DCASE={case}"], "c99"), EXPECTED))
    failures = 0
    for case, record in zip(EXPECTED, records):
        if options.verbose:
            print(f"CASE={case}: {record['verdict']}")
            for side in ("ocaml_error", "lean_error"):
                if record.get(side):
                    print(f"  {side.split('_')[0]}: {record[side].splitlines()[-1][-200:]}")
        if record["verdict"] != EXPECTED[case]:
            failures += 1
            print(f"CASE={case}: {record['verdict']}, expected {EXPECTED[case]}")
        elif case in DIAGNOSTIC and f"[{DIAGNOSTIC[case]}]" not in (record.get("lean_error") or ""):
            failures += 1
            print(f"CASE={case}: rejected without [{DIAGNOSTIC[case]}]")
    print(f"{len(EXPECTED)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
