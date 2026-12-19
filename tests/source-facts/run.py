#!/usr/bin/env python3
"""The source facts of the Lean C frontend's AST (pragmas, `__func__`, `for` clause 1, the
`FENV_ACCESS` flags), through both frontends.

Each CASE of cases.c is compared (`compare_frontends.compare_unit`), and the verdict must be the
expected one: `equal`, `both rejected`, `lean rejected`, `ocaml rejected` or `different` (a
known difference, listed in `compare_frontends.py`).

Usage: python3 tests/source-facts/run.py [--jobs N] [--artifacts DIR]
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

EXPECTED = {n: E for n in range(1, 50)}
# An ill-formed `section` pragma, an unknown section name.
EXPECTED.update({7: B, 8: B})
# `scalar_storage_order` and `pack`: CompCert ignores them, the frontend rejects them.
EXPECTED.update({9: L, 10: L})
# `__FUNCTION__`: CompCert does not declare it.
EXPECTED[14] = O
# Pragmas where CompCert's parser does not accept them.
EXPECTED.update({23: O, 24: O, 25: O, 26: O})
# `FENV_ACCESS` where C11 7.6.1 does not allow it, malformed, and `FENV_ROUND`: CompCert ignores
# them, the frontend rejects them.
EXPECTED.update({32: L, 33: L, 34: L})
# A `_Bool` initialised from an address in static data: an undefined cast for CompCert.
EXPECTED.update({40: B, 41: B, 42: B})
# Another name of a symbol through an `__asm__` label in a system header.
EXPECTED[48] = B


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="source-facts-", dir=SCRATCH))).resolve()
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
