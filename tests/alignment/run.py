#!/usr/bin/env python3
"""Alignment specifiers on declarations of objects (`_Alignas`, `aligned`), through both
frontends (lean-c-frontend #111).

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, or `lean rejected` with the translator's diagnostic where the scope of a
block-scope declaration would decide a reference's alignment.

Usage: python3 tests/alignment/run.py [--jobs N] [--artifacts DIR]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compare_frontends import REPO, SCRATCH, compare_unit  # noqa: E402

E, L = "equal", "lean rejected"

EXPECTED = {n: E for n in range(1, 30)}
EXPECTED.update({n: L for n in (26, 28, 29)})
DIAGNOSTIC = "depends on which of its block-scope declarations is in scope"


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="alignment-", dir=SCRATCH))).resolve()
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda case: compare_unit(
            root, folder, case, f"CASE={case}", HERE / "cases.c", [f"-DCASE={case}"], "c11"), EXPECTED))
    failures = 0
    for case, record in zip(EXPECTED, records):
        if record["verdict"] != EXPECTED[case]:
            failures += 1
            print(f"CASE={case}: {record['verdict']}, expected {EXPECTED[case]}")
        elif EXPECTED[case] == L and DIAGNOSTIC not in (record.get("lean_error") or ""):
            failures += 1
            print(f"CASE={case}: rejected without the translator's diagnostic")
    print(f"{len(EXPECTED)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
