#!/usr/bin/env python3
"""`long double` through both frontends, with and without `-flongdouble`.

Each CASE of cases.c is compared (`compare_frontends.compare_unit`) under both settings, and
the verdict must be the expected one: `equal`, `both rejected`, `lean rejected` (CompCert
accepts what the frontend's profile rejects), `ocaml rejected` or `different` (a known
difference, listed in `compare_frontends.py`).

Usage: python3 tests/long-double/run.py [--jobs N] [--artifacts DIR]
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

# CASE: (without -flongdouble, with -flongdouble).
EXPECTED = {
    1: (B, E), 2: (L, E), 3: (L, E), 4: (L, E), 5: (B, E), 6: (B, E), 7: (L, E), 8: (L, E),
    9: (B, E), 10: (B, E), 11: (B, E), 12: (B, E), 13: (B, E),
    # The frontend's own <math.h> classification macros; CompCert's (glibc's) call __isnanl.
    14: (O, D), 15: (B, D),
    16: (E, E), 17: (B, E), 18: (B, E),
    # __SIZEOF_LONG_DOUBLE__: 16 from CompCert's preprocessor, 8 on x86_64-linux-ldbl64.
    19: (D, D),
    # `__builtin_fabsl`: Elab has no such builtin (lean-c-frontend #230 gives the frontend one).
    20: (B, B),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="long-double-", dir=SCRATCH))).resolve()
    units = [(case, setting) for case in EXPECTED for setting in (0, 1)]
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda u: compare_unit(
            root, folder / ("flongdouble" if u[1] else "default"), u[0], f"CASE={u[0]}", HERE / "cases.c",
            [f"-DCASE={u[0]}"] + (["-flongdouble"] if u[1] else []), "c99"), units))
    failures = 0
    for (case, setting), record in zip(units, records):
        expected = EXPECTED[case][setting]
        if record["verdict"] != expected:
            failures += 1
            print(f"CASE={case}{' -flongdouble' if setting else ''}: {record['verdict']}, expected {expected}")
    print(f"{len(units)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
