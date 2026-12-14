#!/usr/bin/env python3
"""Compare the Csyntax of the OCaml frontend with that of the Lean frontend.

For every C source of the small-tests corpus (or the files given), run the
bridge's frontend (CompCert's cparser and C2C) and `leanFrontend` (the Lean C
frontend and CompCert4Lean.Import) with the case's flags, normalise both
Csyntax interchange files, and compare them.

Normalisation removes what differs by construction and nothing else:

1. Identifiers are replaced by their names, so that atom numbering is
   irrelevant. The `fresh` identifier and the identifier table, which only
   record the numbering, are not compared. Anonymous structs and unions,
   which both frontends name `_N` after a counter (CompCert's Elab counts
   every identifier it has seen, including those of the headers), are named
   by their position among the anonymous composites of `composites`.
2. String literals, which C2C numbers and orders by hash-table iteration,
   are named by their contents (type and initialiser) and compared as a set
   apart from the other definitions, whose order is compared.
3. Tables keyed by identifier (`configuration.functions`,
   `configuration.symbols`, `declarations`), which the bridge sorts by
   number, are compared as maps from names.

A source whose Csyntax is equal after this is `equal`. One known difference
is not normalised away but classified: C2C keeps `sizeof`/`_Alignof` in
expressions as `Esizeof`/`Ealignof`, whereas the Lean C frontend has folded
them to an integer constant of the same type. A source that differs only by
that is `equal except sizeof`, and for it the harness compiles both Csyntax
files with `leanCompiler` at O0 and at O2 and compares the Asm programs
(normalised as in 1 and 2): the verdict is `equal except sizeof (Asm equal)`
only if they are equal, so the folded constants have the right values and
no later pass tells the forms apart.

The census (`census.json`, `census.md` in the output folder) records each
source's verdict and, for a mismatch, the first differing path.

Known differences that the corpus does not show, or shows only as above
(each marked in the translator where it arises):

- sizeof/_Alignof folding (kim-em/lean-c-frontend#44): besides the
  `Esizeof` constants, a composite that only a `sizeof` operand names is
  missing from `composites` (regression/sizeof1.c, the one `different`
  source). No pass reads a composite that no expression or definition uses.
- `-std=c99` is elaborated with the frontend's C11 dialect (#45); the driver
  sets `__STDC_VERSION__` to `199901L` as CompCert does, so only programs
  that use C11-only syntax under `-std=c99` are treated differently
  (accepted instead of rejected).
- Elab's `nullconst` replaces only the literal `0` (`Cutil.is_literal_0`);
  the translator replaces any null pointer constant of type `int` that the
  frontend folded to `0` and did not cast, e.g. an enumeration constant
  `0`: the Csyntax then has `(void *) 0` where C2C has the constant, with
  the same value.
- `long double` outside system headers is rejected: without `-flongdouble`
  with C2C's message (CompCert rejects it too, but only where C2C meets
  it), with `-flongdouble` (which `-fall` sets) because CompCert then makes
  it `double` and the frontend cannot. The corpus has none.
- An `asm` clobber written with a leading `%` (`"%rax"`), which CompCert
  rejects, is taken as `"rax"`: the frontend's `AsmInfo.clobbers` drop the
  `%`.
- StructPassing temporaries for structure-returning calls inside the
  initialisers of compound literals are allocated in the translator's
  traversal order, which may number them differently from CompCert.
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import re
import subprocess
import threading
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prototype  # noqa: E402

REPO = prototype.REPO
CORPUS = REPO / "tests/small-tests"
LEAN_FRONTEND = REPO / ".lake/build/bin/leanFrontend"
SCRATCH = Path(tempfile.gettempdir())


def run_ocaml(root, source, flags, std, output, folder):
    language = [f for f in flags if f.startswith("-f") and f not in {"-fpic", "-fno-pic", "-fcommon", "-fno-common"}]
    pre = [f for f in flags if f[:2] in {"-D", "-U", "-I"}]
    config = {"pic": "-fpic" in flags, "pie": False, "common": "-fcommon" in flags, "optimization": "O0"}
    bridge = prototype.Bridge(root, folder, time.monotonic() + 300)
    try:
        bridge.request({"root": str(root), "source": str(source), "preprocessor": pre, "language": language,
                        "standard": std, "configuration": config,
                        "preprocessed": str(folder / "input.i"), "csyntax": str(output)})
    finally:
        bridge.close()


def run_lean(root, source, flags, std, output):
    command = [str(LEAN_FRONTEND), str(source), str(output), *prototype.lean_frontend_includes(root),
               *flags, "-std=" + std, "-O0"]
    result = subprocess.run(command, capture_output=True, text=True, timeout=300)
    if result.returncode != 0:
        raise RuntimeError((result.stderr or result.stdout).strip())


# -- Normalisation -----------------------------------------------------------

IDENT_FIELDS = {"Evar": [1], "Efield": [2], "Tstruct": [1], "Tunion": [1], "Member_plain": [1],
                "Member_bitfield": [1], "Composite": [1], "Slabel": [1], "Sgoto": [1],
                "Init_addrof": [1], "Vptr": [1], "Eloc": [1]}


class Normaliser:
    def __init__(self, data):
        self.names = {int(i): n for i, n in data["names"]}
        self.strings = {}
        for ident, g in data["definitions"]:
            name = self.names[int(ident)]
            if name.startswith("__stringlit_") and g[0] == "Gvar":
                key = json.dumps(g[1], sort_keys=True)
                self.strings[int(ident)] = "@str:" + hashlib.sha1(key.encode()).hexdigest()[:12]
        self.anonymous = {}
        for c in data["composites"]:
            ident = int(c[1])
            if re.fullmatch(r"_\d+", self.names.get(ident, "")):
                self.anonymous[ident] = f"@<anonymous {len(self.anonymous)}>"

    def name(self, ident):
        ident = int(ident)
        return self.strings.get(ident) or self.anonymous.get(ident) or "@" + self.names.get(ident, f"?{ident}")

    def walk(self, x):
        if isinstance(x, list):
            if x and isinstance(x[0], str) and x[0] in IDENT_FIELDS:
                fields = IDENT_FIELDS[x[0]]
                return [x[0]] + [self.name(v) if i in fields else self.walk(v)
                                 for i, v in enumerate(x[1:], 1)]
            if x and x[0] == "Csyntax_coq_function":
                ret, cc, params, vars_, body = x[1:]
                return [x[0], self.walk(ret), cc, [[self.name(a), self.walk(t)] for a, t in params],
                        [[self.name(a), self.walk(t)] for a, t in vars_], self.walk(body)]
            return [self.walk(v) for v in x]
        if isinstance(x, dict):
            return {k: self.walk(v) for k, v in x.items()}
        return x


def normalise(data):
    n = Normaliser(data)
    defs, strings = [], {}
    for ident, g in data["definitions"]:
        name = n.name(ident)
        if name.startswith("@str:"):
            strings[name] = n.walk(g)
        else:
            defs.append([name, n.walk(g)])
    keyed = lambda pairs: {n.name(i): v for i, v in pairs}
    config = data["configuration"]
    return {
        "configuration": {k: v for k, v in config.items() if k not in {"functions", "symbols"}},
        "allocationContext": data["allocationContext"],
        "functions": keyed(config["functions"]),
        "symbols": keyed(config["symbols"]),
        "definition order": [name for name, _ in defs],
        "definitions": dict(defs),
        "strings": strings,
        "public": [n.name(i) for i in data["public"]],
        "main": n.name(data["main"]),
        "composites": n.walk(data["composites"]),
        "declarations": keyed(data["declarations"]),
    }


class Compare:
    def __init__(self, sizeof=False):
        self.sizeof = sizeof
        self.folded = 0

    def equal(self, a, b):
        if not self.sizeof:
            return a == b
        if isinstance(a, list) and a and isinstance(a[0], str) and a[0] in {"Esizeof", "Ealignof"} and isinstance(b, list) and b and b[0] == "Eval":
            if b[2] != a[2] or b[1][0] not in {"Vint", "Vlong"}:
                return False
            self.folded += 1
            return True
        if type(a) is not type(b):
            return False
        if isinstance(a, list):
            return len(a) == len(b) and all(self.equal(x, y) for x, y in zip(a, b))
        if isinstance(a, dict):
            return a.keys() == b.keys() and all(self.equal(a[k], b[k]) for k in a)
        return a == b

    def first_difference(self, a, b, path=()):
        if self.equal(a, b):
            return None
        if isinstance(a, dict) and isinstance(b, dict):
            for k in sorted(a.keys() | b.keys()):
                if k not in a or k not in b:
                    return (path + (k,), a.get(k, "<absent>"), b.get(k, "<absent>"))
                found = self.first_difference(a[k], b[k], path + (k,))
                if found:
                    return found
        if isinstance(a, list) and isinstance(b, list) and len(a) == len(b) and (not a or a[0] == b[0]):
            for index, (x, y) in enumerate(zip(a, b)):
                found = self.first_difference(x, y, path + (index,))
                if found:
                    return found
        return (path, a, b)


def short(x, width=400):
    text = json.dumps(x)
    return text if len(text) <= width else text[:width] + "..."


def differences(a, b, comparison):
    found = []
    for section in a:
        first = comparison.first_difference(a[section], b[section], (section,))
        if first:
            path, x, y = first
            found.append({"path": "/".join(map(str, path)), "ocaml": short(x), "lean": short(y)})
    return found


def compare_files(ocaml, lean):
    a, b = normalise(json.loads(Path(ocaml).read_text())), normalise(json.loads(Path(lean).read_text()))
    strict = differences(a, b, Compare())
    if not strict:
        return "equal", []
    tolerant = Compare(sizeof=True)
    if not differences(a, b, tolerant):
        return "equal except sizeof", strict
    return "different", differences(a, b, Compare(sizeof=True)) or strict


# -- Asm -------------------------------------------------------------------------

ASM_IDENT_FIELDS = {"Pcall_s": [1], "Pjmp_s": [1], "Pmov_rs": [2], "BA_loadglobal": [2],
                    "BA_addrglobal": [1], "Init_addrof": [1]}


def normalise_asm(asm, csyntax):
    n = Normaliser(csyntax)

    def walk(x):
        if isinstance(x, list) and x and isinstance(x[0], str):
            if x[0] in ASM_IDENT_FIELDS:
                fields = ASM_IDENT_FIELDS[x[0]]
                return [x[0]] + [n.name(v) if i in fields else walk(v) for i, v in enumerate(x[1:], 1)]
            if x[0] == "Addrmode" and isinstance(x[3], list) and x[3][0] == "inr":
                return [x[0], walk(x[1]), walk(x[2]), ["inr", [n.name(x[3][1][0]), x[3][1][1]]]]
        if isinstance(x, list):
            return [walk(v) for v in x]
        return x

    _, defs, public, main = asm["program"]
    order, table, strings = [], {}, {}
    for ident, g in defs:
        name = n.name(ident)
        (strings if name.startswith("@str:") else table)[name] = walk(g)
        if not name.startswith("@str:"):
            order.append(name)
    return {"order": order, "definitions": table, "strings": strings,
            "public": [n.name(i) for i in public], "main": n.name(main)}


def compile_asm(csyntax, optimization, folder, tag):
    data = json.loads(Path(csyntax).read_text())
    data["target"] = "x86_64-linux-sysv-" + optimization
    data["configuration"]["optimization"] = optimization
    source = folder / f"{tag}-{optimization}.csyntax.json"
    source.write_text(json.dumps(data))
    output = folder / f"{tag}-{optimization}.asm.json"
    result = subprocess.run([str(prototype.LEAN), str(source), str(output)], capture_output=True, text=True,
                            timeout=600, cwd=REPO)
    if result.returncode != 0:
        raise RuntimeError(f"leanCompiler ({tag}, {optimization}): " + (result.stderr or result.stdout)[-2000:])
    return normalise_asm(json.loads(output.read_text()), data)


def compare_asm(folder):
    found = []
    for optimization in ["O0", "O2"]:
        a = compile_asm(folder / "ocaml.json", optimization, folder, "ocaml")
        b = compile_asm(folder / "lean.json", optimization, folder, "lean")
        for d in differences(a, b, Compare()):
            found.append({**d, "path": f"asm {optimization}/" + d["path"]})
    return found


# -- Corpus --------------------------------------------------------------------

def corpus_units(cases):
    manifest = json.loads((CORPUS / "manifest.json").read_text())
    for case in manifest["cases"]:
        if cases and not any(case["id"].startswith(c) for c in cases):
            continue
        group = "regression" if case["group"] == "supplemental" else case["group"]
        if group == "abi":
            yield case["id"], None, case["flags"], "generated ABI fixture (not compared)"
            continue
        for name in case["sources"]:
            yield case["id"], CORPUS / group / Path(name).name, case["flags"], None


def compare_unit(root, folder, index, case, source, flags, std):
    work = folder / f"{index:03d}-{source.stem}"
    work.mkdir(parents=True, exist_ok=True)
    record = {"case": case, "source": str(source.relative_to(REPO)) if source.is_relative_to(REPO) else str(source),
              "flags": flags}
    ocaml_error = lean_error = None
    try:
        run_ocaml(root, source, flags, std, work / "ocaml.json", work)
    except Exception as error:  # noqa: BLE001
        ocaml_error = str(error)[-2000:]
    try:
        run_lean(root, source, flags, std, work / "lean.json")
    except Exception as error:  # noqa: BLE001
        lean_error = str(error)[-2000:]
    if ocaml_error or lean_error:
        record.update(verdict="both rejected" if ocaml_error and lean_error else
                      "ocaml rejected" if ocaml_error else "lean rejected",
                      ocaml_error=ocaml_error, lean_error=lean_error)
        return record
    verdict, found = compare_files(work / "ocaml.json", work / "lean.json")
    record.update(verdict=verdict, differences=found)
    if verdict == "equal except sizeof":
        try:
            asm = compare_asm(work)
        except Exception as error:  # noqa: BLE001
            record.update(verdict="equal except sizeof (Asm not compared)", asm_error=str(error)[-2000:])
            return record
        record["verdict"] = "equal except sizeof (Asm equal)" if not asm else "equal except sizeof (Asm different)"
        record["asm_differences"] = asm
    return record


def main():
    # Statement sequences nest deeply.
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", type=Path, help="C files to compare instead of the corpus")
    parser.add_argument("--case", action="append", default=[], help="corpus case id prefix")
    parser.add_argument("--flag", action="append", default=[], help="flag for the given files")
    parser.add_argument("-std", default="c99")
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    root = options.compcert_root.resolve()
    folder = (options.output or Path(tempfile.mkdtemp(prefix="compare-", dir=SCRATCH))).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    if options.files:
        units = [("file", f.resolve(), options.flag, None) for f in options.files]
    else:
        units = list(corpus_units(options.case))
    records = []
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        futures = []
        for index, (case, source, flags, skip) in enumerate(units):
            if skip:
                records.append({"case": case, "verdict": "skipped", "reason": skip})
            else:
                futures.append(pool.submit(compare_unit, root, folder, index, case, source, flags, options.std))
        records.extend(f.result() for f in futures)
    census = collections.Counter(r["verdict"] for r in records)
    (folder / "census.json").write_text(json.dumps({"census": census, "units": records}, indent=2) + "\n")
    lines = ["# Csyntax equality census", "", *(f"- {k}: {v}" for k, v in sorted(census.items())), ""]
    for r in records:
        if r["verdict"] in {"equal", "skipped", "equal except sizeof (Asm equal)"}:
            continue
        lines.append(f"## {r['case']} {r.get('source', '')}: {r['verdict']}")
        for name in ["ocaml_error", "lean_error"]:
            if r.get(name):
                errors = [l for l in r[name].splitlines() if "error" in l] or r[name].splitlines()
                lines.append(f"- {name}: {errors[0] if errors else ''}")
        if r.get("asm_error"):
            lines.append(f"- asm_error: {r['asm_error'].splitlines()[-1]}")
        for d in r.get("differences", []) + r.get("asm_differences", []):
            lines.extend([f"- `{d['path']}`", f"  - ocaml: `{d['ocaml']}`", f"  - lean: `{d['lean']}`"])
        lines.append("")
    (folder / "census.md").write_text("\n".join(lines) + "\n")
    print("\n".join(f"{k}: {v}" for k, v in sorted(census.items())))
    print(f"census: {folder / 'census.md'}")
    accepted = {"equal", "skipped", "equal except sizeof (Asm equal)", "both rejected"}
    return 0 if all(r["verdict"] in accepted for r in records) else 1


if __name__ == "__main__":
    sys.exit(main())
