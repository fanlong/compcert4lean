#!/usr/bin/env python3
"""Extended inline assembly (`-finline-asm`) through both frontends: `operands.c`, which must be
equal, and each CASE of `rejected.c`, whose verdict must be the expected one: `equal`, `both
rejected`, `lean rejected`, `ocaml rejected` or `different` (`compare_frontends.compare_unit`).

A constraint with one of the machine letters that the profile's `machine-constraint` class
rejects (lean-c-frontend #114) must also be rejected by the Lean frontend with its diagnostic.

Usage: python3 tests/inline-asm/frontends.py [--jobs N] [--artifacts DIR] [--verbose]
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "scripts"))

from compare_frontends import REPO, SCRATCH, compare_unit  # noqa: E402

E, B, L = "equal", "both rejected", "lean rejected"

# CASE of rejected.c: expected verdict.
EXPECTED = {n: B for n in range(1, 42)}
EXPECTED.update({n: E for n in (11, 12, 35, 36, 37, 38)})
# A machine letter with one CompCert reads: rejected by the class only.
EXPECTED.update({n: L for n in (26, 27, 29, 30, 31, 32)})
# `g`, outside the frontend's subset.
EXPECTED[41] = L
MACHINE = {3, 5, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--verbose", action="store_true", help="print each case's diagnostics")
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="inline-asm-", dir=SCRATCH))).resolve()
    units = [(0, "operands", HERE / "operands.c", [], E)] + [
        (case, f"CASE={case}", HERE / "rejected.c", [f"-DCASE={case}"], verdict)
        for case, verdict in EXPECTED.items()]
    with ThreadPoolExecutor(options.jobs) as pool:
        records = list(pool.map(lambda u: compare_unit(
            root, folder, u[0], u[1], u[2], ["-finline-asm", *u[3]], "c99"), units))
    failures = 0
    for (case, name, _, _, verdict), record in zip(units, records):
        if options.verbose:
            print(f"{name}: {record['verdict']}")
            for side in ("ocaml_error", "lean_error"):
                if record.get(side):
                    print(f"  {side.split('_')[0]}: {record[side].splitlines()[-1][-200:]}")
        if record["verdict"] != verdict:
            failures += 1
            print(f"{name}: {record['verdict']}, expected {verdict}")
        elif case in MACHINE and "[profile.machine-constraint]" not in (record.get("lean_error") or ""):
            failures += 1
            print(f"{name}: rejected without [profile.machine-constraint]")
    print(f"{len(units)} comparisons, {failures} unexpected; artifacts: {folder}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
