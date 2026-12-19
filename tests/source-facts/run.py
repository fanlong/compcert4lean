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

EXPECTED = {n: E for n in range(1, 83)}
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
# Labels as values (`&&label`, `goto *`; lean-c-frontend #229): a syntax error for CompCert, the
# translator rejects them.
EXPECTED.update({50: B, 51: B})
# The static initialisation of a flexible array member (#214): Elab refuses it, and so does the
# translator; empty braces, which CompCert's parser does not accept, initialise nothing.
EXPECTED.update({52: B, 53: O})
# A static conditional on an address (#367): CompCert's condition is undefined in the empty memory.
EXPECTED.update({54: B, 75: B})
# Comparisons and the truth of addresses in static initialisers (#332), and integers computed
# from addresses (Elab.addrSum): folded by the frontend, as by GCC; undefined operations for
# CompCert.
EXPECTED.update({56: O, 57: O, 78: O, 79: O, 80: O})
# Builtins CompCert does not have (#230): `use of unknown builtin` from both.
EXPECTED.update({59: B, 60: B})
# A block-scope `extern` of an identifier whose hidden file-scope declaration is `static`
# (C17 6.2.2p4, p7): rejected by the frontend (`decl.linkage-conflict`), as by GCC; CompCert
# binds it to the `static` object.
EXPECTED[62] = L
# `static int x; extern int x;` in one block (6.7p3): `decl.linkage-conflict`, and CompCert's
# `redefinition of 'x'`.
EXPECTED[63] = B
# `return` of a void expression in a function returning `void` (#231): accepted in the GNU
# dialects, as by GCC; an error for CompCert.
EXPECTED[67] = O
# A tag declared in an earlier array dimension of the same type name (#347, C11 6.2.1p7):
# CompCert does not see it.
EXPECTED[70] = O
# `__builtin_types_compatible_p` and GNU designator ranges: syntax errors for CompCert.
EXPECTED.update({72: O, 73: O})
# Empty braces (GNU, C23): a syntax error for CompCert.
EXPECTED[82] = O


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
