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

A source whose Csyntax is equal after this is `equal`, and otherwise
`different`.

The census (`census.json`, `census.md` in the output folder) records each
source's verdict and, for a mismatch, the first differing path.

Known differences that the corpus does not show, or shows only as above
(each marked in the translator where it arises):

- Pragmas that the Lean C frontend rejects because they would change the
  program in a way it does not model: `pack`, `scalar_storage_order`, `weak`,
  `redefine_extname`, `GCC visibility`, and `STDC FENV_ROUND` other than to
  nearest; and `STDC FENV_ACCESS` where C11 7.6.1 does not allow it (after
  a block's first declaration or statement) or with a switch other than
  `ON`, `OFF` and `DEFAULT`. CompCert ignores each of them, with its
  "unknown pragma" warning, which is off by default
  (`tests/source-facts/cases.c`). A well-placed `STDC FENV_ACCESS` both
  accept: the translator ignores the AST's `fenvAccess` flags, as CompCert
  ignores the pragma.
- GCC's `mode` attribute, which CompCert ignores ("unknown attribute"), so
  that a declaration has its declared type: the profile's `mode` class
  rejects a mode that changes the type (`mode(DI)` on `int` or `long
  long`, `mode(SF)` on `double`, a vector mode), on declarations, members,
  parameters and typedefs; a mode that gives the declared type
  (`mode(SI)` on `int`) both read alike. A floating mode on an integer type
  is GCC's error for the frontend (`tests/gcc-extensions/cases.c`).
- Constraint letters of extended `asm`: the translator applies CompCert's
  ExtendedAsm rules (`r`, then `m`, then `i` or `n`; none of them is an
  error) to the constraint as written (`AsmInput.written`), so x86-64's `N`
  and register classes read as CompCert reads them: `"Nr"` and `"rd"` are
  registers, `"Ni"` and `"nN"` constants, `"N"`, `"Nd"` and `"q"` errors.
  The frontend rejects letters outside its subset (`"rg"`), which CompCert
  may read as `r` (`tests/inline-asm/rejected.c`).
- GCC's libc builtins (`__builtin_memset`, ...): the profile's
  `libc-builtin` class makes them unknown, as they are to CompCert's Elab,
  so a call is rejected by both; but `__has_builtin` is 0 for them, and 1
  for CompCert's preprocessor (GCC's), so code testing it takes another
  branch, which CompCert would not have accepted
  (`tests/gcc-extensions/cases.c`).
- `__builtin_bswap*`, `__builtin_clz*`, `__builtin_ctz*` and
  `__builtin_popcount*` of a constant are integer constant expressions for
  the frontend, as for GCC (lean-c-frontend #104), folded where one is
  required: an array bound, a `case` label, a static initialiser. The AST
  keeps only the value there, so the translator cannot see the call.
  CompCert does not fold calls (`Ceval`), and rejects the program; it has
  no `__builtin_popcount` at all (`tests/gcc-extensions/cases.c`). Every
  other call of a builtin CompCert does not declare (`__builtin_trap`,
  `__builtin_popcount`, `__builtin_memcpy`, the overflow, object-size and
  `va_arg_pack` builtins) is Elab's `use of unknown builtin` for both,
  wherever it is, also in a function that Cleanup would remove.
- A pragma where CompCert's parser does not accept one, only as a block
  item or an external declaration: before a sub-statement (`if (c)
  #pragma ...`), after a label, among the members of a structure, or inside
  a declaration. The frontend accepts it, as GCC does; CompCert rejects the
  program (`tests/source-facts/cases.c`).
- GCC's `__FUNCTION__` and `__PRETTY_FUNCTION__`, which the frontend takes
  as `__func__` and CompCert does not declare.
- CompCert puts an `aligned` attribute of a declaration into its type, so
  that a `sizeof` operand of that type has the attribute too; for the Lean
  C frontend, as for GCC, it belongs to the declaration, and the AST keeps
  only the operand's type (regression/aligned.c). A member's own
  `_Alignas` and `aligned` (lean-c-frontend #117) are its type's
  attributes, as in Elab (`tests/alignment/cases.c`). CompCert lets
  `aligned(1)` lower a member's alignment, GCC and the frontend do not, so
  such a structure's layout would differ: the translator rejects the
  member (regression/aligned.c, `struct t2`).
- A reference to a global object has the alignment of the declaration in
  scope, combined with the earlier ones (Elab), and its definition that of
  the declaration C2C keeps; the translator reads both from the frontend's
  per-declaration alignments (lean-c-frontend #111) and scopes (#117),
  `tests/alignment/cases.c`.
- Elab's `nullconst` replaces only the literal `0` (`Cutil.is_literal_0`);
  the translator replaces any null pointer constant of type `int` that the
  frontend folded to `0` and did not cast, e.g. an enumeration constant
  `0`: the Csyntax then has `(void *) 0` where C2C has the constant, with
  the same value.
- `long double` (`tests/long-double/cases.c`). The frontend's target is
  `x86_64-linux-ldbl64`, so `long double` has CompCert's size and alignment,
  8 and 8, and with `-flongdouble` (which `-fall` sets) it is `double`, as
  for CompCert. Without `-flongdouble` the profile rejects `long double`
  written anywhere outside the system headers, and its values; CompCert
  rejects it only where C2C meets the type, so it accepts a `sizeof
  (long double)` that Elab folds (an array bound, a `case` label, an
  enumerator) and an unused typedef or declaration, which the frontend
  rejects. The target's `__SIZEOF_LONG_DOUBLE__` is 8 where CompCert's
  preprocessor (GCC's, x87 `long double`) has 16, and its `__LDBL_*__`
  macros are binary64's; `<float.h>` is CompCert's in both.
- `<math.h>`'s classification and comparison macros (`isnan`, `signbit`,
  `isgreater`, ...) are the frontend's own, generic selections of inline
  functions, where CompCert has glibc's, a choice by `sizeof` among calls
  of `__isnanf`, `__isnan` and `__isnanl`: the Csyntax differs, and without
  `-flongdouble` CompCert rejects every use, since the call of the `long
  double` function reaches C2C, while the frontend accepts it.
- A UTF-8 character of more than one byte in a plain character constant
  (`'é'`, or `'éè'`), or outside the BMP in a `u` constant (`u'🍌'`), is
  its code point for CompCert, truncated to the constant's type; for the
  frontend, as for GCC, a plain constant is a multi-character constant of
  the character's bytes and a `u` constant its last UTF-16 unit
  (regression/charlit.c, `tests/permissive/cases.c`).
- `sizeof`, `_Alignof`, `typeof`, `__auto_type` and `_Generic` of the
  value of a bit-field whose GCC type is not its declared type
  (`sizeof ((0, s.f))` for an `int f : 5`) are rejected by the frontend's
  profile (`bit-field-type`): the frontend, as GCC, gives that value a type
  of the field's width (one byte here), and for CompCert it has the
  declared type (four bytes). A cast to a structure or union type, which GCC
  accepts for the operand's own type and CompCert rejects, is rejected by
  the profile too (`nonscalar-cast`); so is every `asm` label on a
  declaration (`asm-label`, `register-variable`: an explicit register
  variable, `register long r10 __asm__("r10")`, or a symbol name,
  `extern int x __asm__("y")`, at file or block scope), a syntax error for
  CompCert (`tests/inline-asm/rejected.c`, `tests/reject-classes/cases.c`).
  The profile does not reject the labels of declarations in system
  headers; glibc's are behind `__GNUC__`, which the driver undefines.
  Should a header's labels make several names share one symbol
  (`Program.sharedGlobals`, `sharedFunctions`, lean-c-frontend #184), the
  translator rejects the program (`tests/source-facts/cases.c`).
- A block-scope `extern` declaration of an identifier whose file-scope
  declaration is `static` and hidden by a local (`static int x; int f() {
  int x; { extern int x; } }`) has external linkage (C11 6.2.2p4), which
  the `static` one's internal linkage contradicts (6.2.2p7, undefined): the
  frontend rejects the unit (`decl.linkage-conflict`), as GCC does, and
  CompCert binds it to the `static` object. Where the hidden declaration
  has external linkage (regression/extern1.c), both read the file-scope
  object (lean-c-frontend #363), and `static int x; extern int x;` in one
  block is rejected by both (`tests/source-facts/cases.c`).
- GNU C that the frontend accepts, as GCC does, and CompCert rejects, which
  the AST does not show (`tests/source-facts/cases.c`): `return` of a void
  expression in a function returning `void` (lean-c-frontend #231);
  empty braces as an initialiser; `__builtin_types_compatible_p`; designator
  ranges `[a ... b]`; a tag declared in an earlier array dimension of the
  same type name (`char [sizeof (enum { N = 2 })][N]`, C11 6.2.1p7, #347),
  which CompCert does not see; and, in static initialisers, the truth of an
  address and comparisons of addresses (#332), and integers computed from
  addresses (`(long)&x + 3`, `(unsigned long)&a[3] - (unsigned long)a`),
  which the frontend folds, as GCC does, and CompCert's `constval` finds
  undefined in the empty memory. A conditional on an address in a static
  initialiser is kept (#367), and the translator rejects it, with
  CompCert's "condition is undefined".
- `__alignof__` of an expression (lean-c-frontend #356), a syntax error for
  CompCert, and `sizeof` and `_Alignof` of `void` and of function types
  (GNU: 1), which Elab rejects (`invalid application of 'sizeof' to an
  incomplete type`): the frontend accepts them, as GCC does, with GCC 14's
  values, and where it folds them the AST keeps only the value
  (`tests/gcc-extensions/cases.c`).
- `__builtin_constant_p` of an address constant (`&f`, `&x` for a static
  `x`): Elab's value is 1 (`Ceval.is_constant_expr`), the frontend's 0, as
  GCC's; the AST has only the value, so the translator cannot see it.
- Declarations GCC 14 reads where Elab reads them otherwise (lean-c-frontend
  #384, #389, #398), which the AST does not show: the translator rejects a
  function with a qualified function type (`const FT g;`) that is redeclared
  or defined, which Elab rejects unless every declaration has the
  qualifiers (the AST merges them), an implicit declaration after a
  prototype whose block has ended, to which Elab gives the prototype's type
  and the frontend `int ()`, and an old-style definition of a GCC built-in
  library function (`int abs() { ... }`) redeclared after it, whose type
  Elab makes `int (void)`. The frontend calls an object declared in an
  ended block through it (`{ extern int (*h)(int); } h(1)`), as GCC 14 does,
  where Elab's implicit declaration conflicts with the object; it rejects
  a parenthesised undeclared callee, `(g)(1)`, and a use of a builtin-typed
  `alloca` other than a call, which Elab accepts; and the translator rejects
  `void g(...)`, which the frontend accepts in the GNU dialects and
  CompCert's parser does not (`tests/gcc-extensions/cases.c`).
- A conversion as if by assignment between pointers to `char`, `signed
  char` and `unsigned char` (lean-c-frontend #418) is the cast's for the
  frontend (`fromCast`), so the Csyntax has an `Ecast` where Elab converts
  implicitly; a pointer-to-pointer cast does not change the value.
- GNU attributes with a wrong number of arguments (`unused(1)`,
  lean-c-frontend #376), which Elab ignores, are the frontend's errors, as
  GCC's.
- GNU C that both reject: labels as values (`&&label`, `goto *e`,
  lean-c-frontend #229), a syntax error for CompCert, and the static
  initialisation of a flexible array member (#214), which Elab refuses; the
  translator rejects both, in every function and initialiser.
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
    def first_difference(self, a, b, path=()):
        if a == b:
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
    found = differences(a, b, Compare())
    return ("different", found) if found else ("equal", [])


# -- Corpus --------------------------------------------------------------------

def corpus_units(cases, extra=()):
    manifest = json.loads((CORPUS / "manifest.json").read_text())
    for case in manifest["cases"]:
        if cases and not any(case["id"].startswith(c) for c in cases):
            continue
        group = "regression" if case["group"] == "supplemental" else case["group"]
        if group == "abi":
            yield case["id"], None, case["flags"] + list(extra), "generated ABI fixture (not compared)"
            continue
        for name in case["sources"]:
            yield case["id"], CORPUS / group / Path(name).name, case["flags"] + list(extra), None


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
    return record


def main():
    # Statement sequences nest deeply.
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", type=Path, help="C files to compare instead of the corpus")
    parser.add_argument("--case", action="append", default=[], help="corpus case id prefix")
    parser.add_argument("--flag", action="append", default=[], help="flag for the given files, or added to every corpus case's flags")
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
        units = list(corpus_units(options.case, options.flag))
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
                errors = [l for l in r[name].splitlines() if "error" in l] or r[name].splitlines()
                lines.append(f"- {name}: {errors[0] if errors else ''}")
        for d in r.get("differences", []):
            lines.extend([f"- `{d['path']}`", f"  - ocaml: `{d['ocaml']}`", f"  - lean: `{d['lean']}`"])
        lines.append("")
    (folder / "census.md").write_text("\n".join(lines) + "\n")
    print("\n".join(f"{k}: {v}" for k, v in sorted(census.items())))
    print(f"census: {folder / 'census.md'}")
    accepted = {"equal", "skipped", "both rejected"}
    return 0 if all(r["verdict"] in accepted for r in records) else 1


if __name__ == "__main__":
    sys.exit(main())
