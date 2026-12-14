#!/usr/bin/env python3
"""Compare the Csyntax of the OCaml frontend with that of the Lean frontend.

For every C source of the small-tests corpus (or the files given), run the
bridge's frontend (CompCert's cparser and C2C) and `leanFrontend` (the Lean C
frontend and CompCert4Lean.Import) with the case's flags, normalise both
Csyntax interchange files, and compare them.

Normalisation removes what differs by construction and nothing else:

* identifiers are replaced by their names, so that atom numbering is
  irrelevant;
* string literals, which C2C numbers in hash-table order, are named by their
  contents and compared as a set;
* `sizeof` and `_Alignof`, which C2C keeps as `Esizeof`/`Ealignof` and the
  Lean C frontend folds, match an integer constant of the same type (the
  value is checked when the type is scalar, a pointer or an array of those);
* the `fresh` identifier and the identifier table are not compared.

The census (`census.json`, `census.md` in the output folder) records each
source's verdict and, for a mismatch, the first differing path.
"""

import argparse
import collections
import concurrent.futures
import hashlib
import json
import subprocess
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


def run_lean(source, flags, std, output):
    command = [str(LEAN_FRONTEND), str(source), str(output), *flags, "-std=" + std, "-O0"]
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

    def name(self, ident):
        ident = int(ident)
        return self.strings.get(ident) or "@" + self.names.get(ident, f"?{ident}")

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
        "functions": keyed(config["functions"]),
        "symbols": keyed(config["symbols"]),
        "definition order": [name for name, _ in defs],
        "definitions": dict(defs),
        "strings": strings,
        "public": [n.name(i) for i in data["public"]],
        "main": n.name(data["main"]),
        "composites": {c[1]: c for c in n.walk(data["composites"])},
        "declarations": keyed(data["declarations"]),
    }


SCALAR_SIZE = {"I8": 1, "I16": 2, "I32": 4, "IBool": 1, "F32": 4, "F64": 8}


def static_size(t):
    kind = t[0]
    if kind == "Tint":
        return SCALAR_SIZE[t[1][0]]
    if kind == "Tfloat":
        return SCALAR_SIZE[t[1][0]]
    if kind in {"Tlong", "Tpointer"}:
        return 8
    if kind == "Tarray":
        inner = static_size(t[1])
        return None if inner is None else inner * max(0, int(t[2]))
    return None


def static_align(t):
    kind = t[0]
    if kind == "Tarray":
        return static_align(t[1])
    if t[-1][2] is not None:
        return None
    return static_size(t)


class Compare:
    def __init__(self):
        self.folded = 0

    def equal(self, a, b):
        if isinstance(a, list) and a and isinstance(a[0], str) and a[0] in {"Esizeof", "Ealignof"} and isinstance(b, list) and b and b[0] == "Eval":
            if b[2] != a[2] or b[1][0] not in {"Vint", "Vlong"}:
                return False
            expected = (static_size if a[0] == "Esizeof" else static_align)(a[1])
            self.folded += 1
            return expected is None or int(b[1][1]) == expected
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


def compare_files(ocaml, lean):
    a, b = normalise(json.loads(Path(ocaml).read_text())), normalise(json.loads(Path(lean).read_text()))
    comparison = Compare()
    differences = []
    for section in a:
        found = comparison.first_difference(a[section], b[section], (section,))
        if found:
            path, x, y = found
            differences.append({"path": "/".join(map(str, path)), "ocaml": short(x), "lean": short(y)})
    return differences, comparison.folded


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
        run_lean(source, flags, std, work / "lean.json")
    except Exception as error:  # noqa: BLE001
        lean_error = str(error)[-2000:]
    if ocaml_error or lean_error:
        record.update(verdict="both rejected" if ocaml_error and lean_error else
                      "ocaml rejected" if ocaml_error else "lean rejected",
                      ocaml_error=ocaml_error, lean_error=lean_error)
        return record
    differences, folded = compare_files(work / "ocaml.json", work / "lean.json")
    record.update(verdict="equal" if not differences else "different", differences=differences, folded=folded)
    return record


def main():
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
        if r["verdict"] in {"equal", "skipped"}:
            continue
        lines.append(f"## {r['case']} {r.get('source', '')}: {r['verdict']}")
        for name in ["ocaml_error", "lean_error"]:
            if r.get(name):
                lines.append(f"- {name}: {r[name].splitlines()[-1] if r[name].splitlines() else ''}")
        for d in r.get("differences", []):
            lines.extend([f"- `{d['path']}`", f"  - ocaml: `{d['ocaml']}`", f"  - lean: `{d['lean']}`"])
        lines.append("")
    (folder / "census.md").write_text("\n".join(lines) + "\n")
    print("\n".join(f"{k}: {v}" for k, v in sorted(census.items())))
    print(f"census: {folder / 'census.md'}")
    return 0 if census.get("different", 0) == 0 and census.get("lean rejected", 0) == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
