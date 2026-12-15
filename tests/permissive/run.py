#!/usr/bin/env python3
"""What the Lean C frontend accepts only under -fpermissive, through both frontends.

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, `lean rejected`, `ocaml rejected` or `different` (a known difference,
listed in `compare_frontends.py`).

Usage: python3 tests/permissive/run.py [--jobs N] [--artifacts DIR]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compare_frontends import REPO, SCRATCH, compare_unit  # noqa: E402

E, L, O, D = "equal", "lean rejected", "ocaml rejected", "different"

EXPECTED = {n: E for n in range(1, 22)}
# An integer += a pointer: a constraint violation (C11 6.5.16.2p1) the frontend rejects.
EXPECTED[11] = L
# Out-of-range escapes in strings and multi-character constants: CompCert rejects them.
EXPECTED.update({18: O, 19: O, 20: O})
# UTF-8 characters in narrow character constants: CompCert takes the code point.
EXPECTED[21] = D


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="permissive-", dir=SCRATCH))).resolve()
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda case: compare_unit(
            root, folder, case, f"CASE={case}", HERE / "cases.c", [f"-DCASE={case}"], "c99"), EXPECTED))
    failures = 0
    for case, record in zip(EXPECTED, records):
        if record["verdict"] != EXPECTED[case]:
            failures += 1
            print(f"CASE={case}: {record['verdict']}, expected {EXPECTED[case]}")
    print(f"{len(EXPECTED)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
