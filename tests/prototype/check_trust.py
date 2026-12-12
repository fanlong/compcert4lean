"""Check the output of `lake env lean tests/prototype/Trust.lean`.

usage: python3 tests/prototype/check_trust.py TRUST_LOG [TRUST_LEAN]

Fails if Lean reported an error, if the number of axiom reports differs from
the number of `#print axioms` lines in Trust.lean, or if any reported
declaration depends on an axiom other than propext, Classical.choice and
Quot.sound.
"""

import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
# Names may contain primes (`budget_of_check_function'`), so the name runs up to
# the closing quote that precedes the verdict.
REPORT = re.compile(r"'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
ERROR = re.compile(r"(?m)(?:^|:\d+:\d+: )error\b")


def main(argv):
    log = argv[1]
    source = argv[2] if len(argv) > 2 else "tests/prototype/Trust.lean"
    text = open(log).read()
    errors = [line for line in text.splitlines() if ERROR.search(line)]
    if errors:
        print("\n".join(errors[:20]))
        return f"{len(errors)} error line(s) in {log}"
    expected = sum(1 for line in open(source) if line.lstrip().startswith("#print axioms"))
    reports = REPORT.findall(text)
    print(f"{len(reports)} axiom reports for {expected} #print axioms lines")
    if len(reports) != expected:
        return f"expected {expected} axiom reports, found {len(reports)}"
    bad = {name: sorted(set(a.strip() for a in axioms.split(",") if a.strip()) - ALLOWED)
           for name, axioms in reports}
    bad = {name: axioms for name, axioms in bad.items() if axioms}
    for name, axioms in bad.items():
        print(f"{name}: {', '.join(axioms)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
