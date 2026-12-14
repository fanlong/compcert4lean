#!/usr/bin/env python3
"""Compare the objects of the OCaml and Lean assembly printers over the small-tests corpus.

Each C source of the corpus is compiled once to `csyntax.json` and `asm.json` (OCaml printer
path, `-S`). The same `asm.json` is then printed by `leanPrinter`. Both `.s` files are assembled
with `gcc -m64 -c`. Byte-equal objects are `identical`. Otherwise the comparison is strict,
section by section (names and order, type, flags, size, alignment, entry size, info; contents;
relocations as offset, symbol name, type and addend; symbols as name, binding and type,
visibility, section, value and size), except for exactly two normalisations, which the status
names:

* `equal_modulo_padding`: in executable sections, bytes that no `STT_FUNC` symbol covers may
  differ (the section sizes and all function bytes may not). These are the alignment fills
  between functions: CompCert's `.align 16` lets `as` choose multi-byte nops, lean-verified-asm
  prints explicit `.p2align` fills.
* `equal_modulo_padding_and_symbol_order`: in addition, the symbol table may be a permutation
  that keeps the relative order of every symbol other than section symbols, local `STT_NOTYPE`
  symbols and `_GLOBAL_OFFSET_TABLE_`. `as` creates those at the first `.section`, first mention
  and first `@GOTPCREL` respectively, and lean-verified-asm prints every symbol declaration before
  the first section. The string table is then compared as a multiset of names, and the
  relocation sections by resolved symbol name rather than by symbol index.

Anything else is a `mismatch`.

With `--frontend=lean` the Lean side is instead the whole all-Lean configuration,
`compile_c.py --frontend=lean --printer=lean -S` (leanFrontend, leanCompiler, leanPrinter), and
the OCaml side stays the default configuration (CompCert's frontend, leanCompiler, CompCert's
printer). A Lean-side failure is then `lean_frontend_rejected` (the Lean frontend), `lean_rejected`
(leanCompiler) or `lean_refused` (leanPrinter). The two frontends agree on the numbering of the
string literals `__stringlit_N` but not on their order: C2C emits them in the iteration order of
an OCaml hash table, the Lean frontend in numbering order (compare_frontends.py, normalisation 2).
In this mode only, a third normalisation, named by the suffix `_and_string_order`, therefore
puts the string literals of each section, in both objects, in numbering order before the
comparison (`order_string_literals`: their bytes, symbols, and the addends of relocations against
the section symbol that point into them).

Writes `census.json` and `census.md` in the artifact directory and prints the counts.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from compile_c import parse_args as compiler_options
from prototype import BUILD, LEAN_PRINTER, REPO, CompileError, compile_source, prepare

CORPUS = REPO / "tests/small-tests"


def units(selected):
    """The (identifier, source, flags) to compile, one per C file of the selected cases."""
    manifest = json.loads((CORPUS / "manifest.json").read_text())
    seen = set()
    for case in manifest["cases"]:
        if case["group"] == "abi" or not any(fnmatch.fnmatchcase(case["id"], p) for p in selected):
            continue
        sources = (["pic/lib1.c", "pic/lib2.c", "pic/dylib.c", "pic/main.c"] if case["group"] == "pic"
                   else case["sources"])
        for source in sources:
            path = CORPUS / ("regression/" + Path(source).name if case["group"] == "supplemental"
                             and not (CORPUS / source).exists() else source)
            key = (str(path), tuple(case["flags"]))
            if key not in seen and path.suffix == ".c":
                seen.add(key)
                yield case["id"] + ":" + path.name, path, case["flags"]


# ELF64 little-endian reading, enough for relocatable x86-64 objects.

def elf(path):
    data = path.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01":
        raise ValueError("not an ELF64 little-endian file")
    shoff, = struct.unpack_from("<Q", data, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
    headers = []
    for index in range(shnum):
        name, kind, flags, _, offset, size, link, info, align, entsize = struct.unpack_from(
            "<IIQQQQIIQQ", data, shoff + index * shentsize)
        headers.append(dict(name=name, type=kind, flags=flags, offset=offset, size=size, link=link,
                            info=info, align=align, entsize=entsize))
    def string(table, offset):
        start = headers[table]["offset"] + offset
        return data[start:data.index(b"\0", start)].decode()
    for header in headers:
        header["name"] = string(shstrndx, header["name"])
        header["data"] = b"" if header["type"] == 8 else data[header["offset"]:header["offset"] + header["size"]]
    symbols = []
    for header in headers:
        if header["type"] == 2:
            for offset in range(0, header["size"], 24):
                name, info, other, shndx, value, size = struct.unpack_from("<IBBHQQ", header["data"], offset)
                section = headers[shndx]["name"] if 0 < shndx < len(headers) else shndx
                symbols.append(dict(name=string(header["link"], name) if name else
                                    (section if info & 0xF == 3 else ""),
                                    info=info, other=other, section=section, value=value, size=size))
    relocations = {}
    for header in headers:
        if header["type"] == 4:
            entries = []
            for offset in range(0, header["size"], 24):
                where, info, addend = struct.unpack_from("<QQq", header["data"], offset)
                entries.append((where, symbols[info >> 32]["name"] if info >> 32 else "", info & 0xFFFFFFFF, addend))
            relocations[header["name"]] = entries
    return headers, symbols, relocations


def function_bytes(headers, symbols, section):
    """For each offset of an executable section, whether a function symbol covers it."""
    covered = bytearray(section["size"])
    for symbol in symbols:
        if symbol["section"] == section["name"] and symbol["info"] & 0xF == 2:
            for offset in range(symbol["value"], min(section["size"], symbol["value"] + symbol["size"])):
                covered[offset] = 1
    return covered


STRING_LITERAL = re.compile(r"__stringlit_(\d+)$")


def order_string_literals(headers, symbols, relocations):
    """In every section, put the contiguous run of string literals that no other symbol
    interrupts in numbering order, in place: their bytes, their symbols' values and positions in
    the symbol table, and the addends of the relocations against the section's own symbol that
    point at the start of, or into, one of them. A run with any other relocation into it is left
    alone. Whether anything moved."""
    absolute, relative = {1, 10, 11}, {2, 4, 24}
    number = lambda s: int(STRING_LITERAL.match(s["name"])[1])
    moved = False
    for header in headers:
        literals = sorted((s for s in symbols if s["section"] == header["name"] and s["info"] == 1
                           and STRING_LITERAL.match(s["name"])), key=lambda s: s["value"])
        if not literals or header["type"] == 8:
            continue
        start, end = literals[0]["value"], literals[0]["value"]
        for literal in literals:
            if literal["value"] != end:
                break
            end += literal["size"]
        else:
            if any(start <= s["value"] < end for s in symbols if s["section"] == header["name"]
                   and s["info"] & 0xF != 3 and s not in literals):
                continue
            ordered = sorted(literals, key=number)
            if ordered == literals:
                continue
            position, offset = {}, start
            for literal in ordered:
                position[literal["name"]] = offset
                offset += literal["size"]
            updates = {}
            for name, entries in relocations.items():
                for index, (where, target, kind, addend) in enumerate(entries):
                    if target != header["name"]:
                        continue
                    bias = 0 if kind in absolute else 4 if kind in relative else None
                    if bias is None:
                        if start <= addend < end:
                            break
                        continue
                    into = [l for l in literals if l["value"] <= addend + bias < l["value"] + l["size"]]
                    if into:
                        updates[name, index] = (where, target, kind, position[into[0]["name"]]
                                                + addend + bias - into[0]["value"] - bias)
                else:
                    continue
                break
            else:
                moved = True
                for (name, index), entry in updates.items():
                    relocations[name][index] = entry
                header["data"] = (header["data"][:start]
                                  + b"".join(header["data"][l["value"]:l["value"] + l["size"]] for l in ordered)
                                  + header["data"][end:])
                for literal in ordered:
                    literal["value"] = position[literal["name"]]
    # The symbol table lists the literals of all sections in definition order.
    indices = [i for i, s in enumerate(symbols) if s["info"] == 1 and STRING_LITERAL.match(s["name"])]
    ordered = sorted((symbols[i] for i in indices), key=number)
    if [symbols[i] for i in indices] != ordered:
        moved = True
        for i, literal in zip(indices, ordered):
            symbols[i] = literal
    return moved


def compare_objects(reference, candidate, strings=False):
    """The differences between two objects, as short descriptions; empty if equal modulo padding
    (and, with `strings`, the order of the string literals). Also whether the symbol table was
    reordered and whether string literals were."""
    ref_headers, ref_symbols, ref_relocations = elf(reference)
    new_headers, new_symbols, new_relocations = elf(candidate)
    strings_moved = False
    if strings:
        strings_moved = order_string_literals(ref_headers, ref_symbols, ref_relocations)
        strings_moved = order_string_literals(new_headers, new_symbols, new_relocations) or strings_moved
    differences = []
    names = [h["name"] for h in ref_headers]
    if names != [h["name"] for h in new_headers]:
        differences.append(f"sections: {names} vs {[h['name'] for h in new_headers]}")
        return differences, False, strings_moved
    reordered = False
    if ref_symbols != new_symbols:
        ref_set = [(s["name"], s["info"], s["other"], s["section"], s["value"], s["size"]) for s in ref_symbols]
        new_set = [(s["name"], s["info"], s["other"], s["section"], s["value"], s["size"]) for s in new_symbols]
        if sorted(map(str, ref_set)) == sorted(map(str, new_set)):
            # `as` creates a section symbol when the section is first entered, a local symbol
            # without `.type` at its first mention and `_GLOBAL_OFFSET_TABLE_` at the first
            # `@GOTPCREL`; lean-verified-asm prints every declaration before the first section,
            # so only these may move.
            def placed(symbols):
                return [s for s in symbols if s[1] & 0xF != 3 and s[1] != 0
                        and s[0] != "_GLOBAL_OFFSET_TABLE_"]
            if placed(ref_set) == placed(new_set):
                reordered = True
            else:
                differences.append("symtab: order differs beyond section and untyped local symbols")
        else:
            missing = [s for s in ref_set if s not in new_set][:3]
            extra = [s for s in new_set if s not in ref_set][:3]
            differences.append(f"symtab: missing {missing} extra {extra}")
    for ref, new in zip(ref_headers, new_headers):
        for field in ("type", "flags", "size", "align", "entsize", "info"):
            if ref[field] != new[field]:
                differences.append(f"{ref['name']}: {field} {ref[field]} vs {new[field]}")
        if ref["type"] in (2, 4):
            # The symbol table and relocations are compared, by name, below.
            if ref["type"] == 4 and not reordered and not strings_moved and ref["data"] != new["data"]:
                differences.append(f"{ref['name']}: contents differ")
            continue
        if ref["name"] == ".strtab" and (reordered or strings_moved):
            if sorted(ref["data"].split(b"\0")) != sorted(new["data"].split(b"\0")):
                differences.append(".strtab: names differ")
            continue
        if ref["data"] != new["data"] and ref["size"] == new["size"]:
            mask = function_bytes(ref_headers, ref_symbols, ref) if ref["flags"] & 4 else bytearray(ref["size"])
            uncovered = [i for i in range(ref["size"]) if ref["data"][i] != new["data"][i]]
            if all(not mask[i] for i in uncovered) and ref["flags"] & 4:
                continue
            first = next(i for i in uncovered if mask[i] or not ref["flags"] & 4)
            differences.append(f"{ref['name']}: contents differ at {first:#x}")
    for name in sorted(set(ref_relocations) | set(new_relocations)):
        if ref_relocations.get(name) != new_relocations.get(name):
            ref, new = ref_relocations.get(name, []), new_relocations.get(name, [])
            first = next((i for i, (a, b) in enumerate(zip(ref, new)) if a != b), min(len(ref), len(new)))
            differences.append(f"{name}: relocation {first}: "
                               f"{ref[first] if first < len(ref) else None} vs {new[first] if first < len(new) else None}")
    return differences, reordered, strings_moved


def refusal_kinds(message):
    """The library's error constructors and our own failure messages, for the census."""
    if "refuses the program" in message:
        return sorted(set(re.findall(r"^\S+: (\w+)", message, re.MULTILINE)))
    return [message.strip().splitlines()[0][:160] if message.strip() else "unknown"]


def run_unit(unit, variant, folder, options):
    identifier, source, flags = unit
    optimization, extra = variant
    label = f"{identifier} {optimization} {' '.join(extra)}".strip()
    work = folder / re.sub(r"[^A-Za-z0-9_.-]+", "_", label)
    work.mkdir(parents=True, exist_ok=True)
    result = {"unit": identifier, "optimization": optimization, "flags": extra, "work": str(work)}
    arguments = [str(source), "-" + optimization, "-S", *flags, *extra, "-o", str(work / "ocaml.s"),
                 "--compcert-root", str(options.compcert_root)]
    try:
        compile_source(compiler_options(arguments), prepared=True, artifact_dir=work / "compile",
                       timeout=options.compile_timeout)
    except CompileError as error:
        result.update(status="not_compiled", error=str(error).splitlines()[0][:300])
        return result
    unit_dir = work / "compile"
    if options.frontend == "lean":
        arguments = [str(source), "-" + optimization, "-S", *flags, *extra, "-o", str(work / "lean.s"),
                     "--compcert-root", str(options.compcert_root), "--frontend", "lean", "--printer", "lean"]
        try:
            compile_source(compiler_options(arguments), prepared=True, artifact_dir=work / "compile-lean",
                           timeout=options.compile_timeout)
        except CompileError as error:
            if error.stage == "assembly_print":
                stderr = (work / "compile-lean" / "printer.stderr").read_text(errors="replace")
                result.update(status="lean_refused", error=stderr[-4000:],
                              kinds=refusal_kinds(stderr.removeprefix("leanPrinter: ")))
            else:
                result.update(status="lean_frontend_rejected" if error.stage == "frontend" else "lean_rejected",
                              stage=error.stage, error=str(error).splitlines()[0][:300])
            return result
    else:
        printer = subprocess.run([str(LEAN_PRINTER), unit_dir / "csyntax.json", unit_dir / "asm.json",
                                  work / "lean.s"], capture_output=True, text=True)
        if printer.returncode:
            result.update(status="lean_refused", error=printer.stderr[-4000:],
                          kinds=refusal_kinds(printer.stderr.removeprefix("leanPrinter: ")))
            return result
    for name in ("ocaml", "lean"):
        assembled = subprocess.run(["gcc", "-m64", "-c", work / f"{name}.s", "-o", work / f"{name}.o"],
                                   capture_output=True, text=True)
        if assembled.returncode:
            result.update(status=f"{name}_assembly_failed", error=assembled.stderr[-4000:])
            return result
    if (work / "ocaml.o").read_bytes() == (work / "lean.o").read_bytes():
        result["status"] = "identical"
        return result
    differences, reordered, strings_moved = compare_objects(work / "ocaml.o", work / "lean.o",
                                                            strings=options.frontend == "lean")
    if differences:
        result.update(status="mismatch", differences=differences)
        for name in ("ocaml", "lean"):
            dump = subprocess.run(["objdump", "-dr", work / f"{name}.o"], capture_output=True, text=True)
            (work / f"{name}.objdump").write_text(dump.stdout.split("\n", 2)[-1])
    else:
        result["status"] = (("equal_modulo_padding_and_symbol_order" if reordered else "equal_modulo_padding")
                            + ("_and_string_order" if strings_moved else ""))
    return result


def report(folder, results):
    counts = Counter(r["status"] for r in results)
    refusals = Counter(k for r in results if r["status"] == "lean_refused" for k in r["kinds"])
    differences = Counter(re.sub(r"\d+|0x[0-9a-f]+|\(.*", "#", d) for r in results
                          if r["status"] == "mismatch" for d in r["differences"])
    (folder / "census.json").write_text(json.dumps(
        {"counts": counts, "refusals": refusals, "differences": differences, "results": results},
        indent=2, sort_keys=True) + "\n")
    lines = ["# Printer equality census", "", "| status | count |", "|---|---|",
             *(f"| {k} | {v} |" for k, v in sorted(counts.items())), "",
             "## Refusals", "", *(f"* {v} x {k}" for k, v in refusals.most_common()), "",
             "## Differences", "", *(f"* {v} x {k}" for k, v in differences.most_common()), ""]
    for r in sorted(results, key=lambda r: (r["status"], r["unit"])):
        if not r["status"].startswith(("identical", "equal")):
            detail = r.get("differences") or r.get("kinds") or [r.get("error", "")]
            lines.append(f"* {r['status']}: {r['unit']} {r['optimization']} {' '.join(r['flags'])}: "
                         + "; ".join(map(str, detail))[:400])
    (folder / "census.md").write_text("\n".join(lines) + "\n")
    return counts, refusals


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--test", action="append", default=[], help="case ID glob (repeatable)")
    parser.add_argument("--optimization", action="append", choices=["O0", "O2"], default=[])
    parser.add_argument("--variant", action="append", default=[],
                        help="extra flags, space-separated, e.g. '-fpic -fcommon' (repeatable; '' for none)")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--compile-timeout", type=float, default=300)
    parser.add_argument("--compcert-root", type=Path, default=REPO.parent / "CompCert")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--frontend", choices=["ocaml", "lean"], default="ocaml",
                        help="frontend of the Lean side: 'lean' compares the all-Lean configuration")
    options = parser.parse_args()
    if not 1 <= options.jobs <= 32:
        parser.error("--jobs must be between 1 and 32")
    options.compcert_root = options.compcert_root.resolve()
    selected = options.test or ["*"]
    variants = [(o, v.split()) for o in (options.optimization or ["O0", "O2"])
                for v in (options.variant or ["", "-fpic", "-fcommon"])]
    BUILD.mkdir(parents=True, exist_ok=True)
    folder = (options.artifacts or Path(tempfile.mkdtemp(prefix="printer-equality-", dir=BUILD))).resolve()
    folder.mkdir(parents=True, exist_ok=True)
    print(f"Artifacts: {folder}", flush=True)
    prepare(options.compcert_root, configurations=[("ocaml", "ocaml"), (options.frontend, "lean")])
    work = [(unit, variant) for unit in units(selected) for variant in variants]
    with ThreadPoolExecutor(max_workers=options.jobs) as executor:
        results = list(executor.map(lambda item: run_unit(*item, folder, options), work))
    counts, refusals = report(folder, results)
    print(json.dumps({"counts": counts, "refusals": refusals}, sort_keys=True))
    return 0 if all(k.startswith(("identical", "equal", "not_compiled")) for k in counts) else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (CompileError, OSError) as error:
        print(f"printer_equality: {error}", file=sys.stderr)
        sys.exit(1)
