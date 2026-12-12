"""Diagnostic: check that allocated LTL satisfies AsmgenReady and that the
downstream passes (Tunneling, Linearize, CleanupLabels, Stacking, Asmgen)
accept it, over C sources. It also counts the `FunctionPremises` checks of
`Allocator/FunctionChecks.lean` (`enumerateOK`, `reachableConverges`, `frameFits`, `codeFits`, with the
largest `frameSize` and `codeSize`). Agreement between the two is also reported.

usage: python3 tests/allocator/asmgen_ready.py [--compcert-root DIR] [--jobs N] [-O 0|2 ...] SOURCES_OR_DIRS...
"""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
from prototype import BUILD, COMPCERT_ROOT, LEAN, REPO, compile_source, execute, prepare


def measure(source, level, root, folder):
    case = folder / f"O{level}" / (source.parent.name + "__" + source.stem)
    case.mkdir(parents=True, exist_ok=True)
    error = None
    try:
        compile_source(parse_args([str(source), "-S", f"-O{level}", "-fall", "-I", str(source.parent),
                                   "--compcert-root", str(root), "-o", str(case / "out.s")]),
                       prepared=True, artifact_dir=case / "lean", timeout=600)
    except Exception as exception:  # allocation failures are data here
        error = str(exception).splitlines()[-1][:300] if str(exception) else repr(exception)
    csyntax = case / "lean" / "csyntax.json"
    if not csyntax.exists():
        return {"source": str(source), "level": level, "frontend": error}
    try:
        execute([LEAN, "--allocator-report", csyntax, case / "report.json"], timeout=600)
        functions = json.loads((case / "report.json").read_text())
    except Exception as exception:
        return {"source": str(source), "level": level, "compile": error, "report": str(exception)[-300:]}
    return {"source": str(source), "level": level, "compile": error, "functions": functions}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--compcert-root", type=Path, default=COMPCERT_ROOT)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("-O", dest="levels", action="append", choices=["0", "2"])
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    prepare(options.compcert_root)
    sources = []
    for path in options.paths:
        sources += sorted(path.rglob("*.c")) if path.is_dir() else [path]
    folder = Path(tempfile.mkdtemp(prefix="asmgen-ready-", dir=BUILD))
    jobs = [(source.resolve(), int(level)) for level in (options.levels or ["0", "2"]) for source in sources]
    with ThreadPoolExecutor(max_workers=options.jobs) as executor:
        results = list(executor.map(lambda job: measure(job[0], job[1], options.compcert_root, folder), jobs))
    output = options.output or folder / "results.json"
    output.write_text(json.dumps(results) + "\n")
    print(f"results: {output}")
    summarize(results)


def summarize(results):
    counts = {"functions": 0, "rtl_supported": 0, "ready": 0, "downstream_ok": 0, "bridge_compatible": 0,
              "ltl_builtins_ok": 0, "rtl_builtins_ready": 0,
              "builtin_shapes_ready": 0, "builtin_bases_ok": 0,
              "enumerate_ok": 0, "reachable_converges": 0, "frame_fits": 0, "frame_size_max": 0, "code_fits": 0,
              "code_size_max": 0,
              "cminor_ready": 0, "cminor_ok": 0, "variadic_noinline": 0, "csyntax_ready": 0,
              "front_unmatched": 0}
    unready, rejected, disagreements, missing, unsupported, obligation, bridge_rejected = [], [], [], [], [], [], []
    builtins_rejected, builtins_disagree, rtl_unready = [], [], []
    shapes_unready, bases_bad = [], []
    premise_failed = []
    front_bad = []
    for result in results:
        if "functions" not in result:
            missing.append((result["source"], result["level"], result.get("frontend") or result.get("report")))
            continue
        for function in result["functions"]:
            counts["functions"] += 1
            where = (Path(result["source"]).name, result["level"], function["identifier"])
            ready = function["asmgenReady"]
            ok = function["downstream"] == "ok"
            supported = function["rtlSupported"]
            counts["rtl_supported"] += supported
            counts["ready"] += ready
            if not supported:
                unsupported.append(where)
            if supported and not ready:
                obligation.append(where + (function["firstUnready"],))
            counts["downstream_ok"] += ok
            if function.get("frameSize") is not None:
                counts["frame_size_max"] = max(counts["frame_size_max"], function["frameSize"])
            if function.get("codeSize") is not None:
                counts["code_size_max"] = max(counts["code_size_max"], function["codeSize"])
            for key, field in (("enumerate_ok", "enumerateOK"),
                               ("reachable_converges", "reachableConverges"),
                               ("frame_fits", "frameFits"),
                               ("code_fits", "codeFits")):
                if function.get(field):
                    counts[key] += 1
                else:
                    premise_failed.append(where + (field,))
            if function.get("bridgeCompatible"):
                counts["bridge_compatible"] += 1
            elif ok:
                bridge_rejected.append(where)
            builtins = function.get("ltlBuiltinsOK")
            if builtins:
                counts["ltl_builtins_ok"] += 1
            else:
                builtins_rejected.append(where)
            if function.get("builtinShapesReady"):
                counts["builtin_shapes_ready"] += 1
            else:
                shapes_unready.append(where)
            if function.get("builtinBasesOK"):
                counts["builtin_bases_ok"] += 1
            else:
                bases_bad.append(where)
            if function.get("cminorReady") is None:
                counts["front_unmatched"] += 1
            else:
                for key, field in (("cminor_ready", "cminorReady"), ("cminor_ok", "cminorOK"),
                                   ("variadic_noinline", "variadicNoinline"),
                                   ("csyntax_ready", "csyntaxReady")):
                    if function[field]:
                        counts[key] += 1
                    else:
                        front_bad.append(where + (field,))
            if function.get("rtlBuiltinsReady"):
                counts["rtl_builtins_ready"] += 1
            else:
                rtl_unready.append(where)
            if builtins and ok and not function.get("bridgeCompatible"):
                builtins_disagree.append(where)
            if not ready:
                unready.append(where + (function["firstUnready"],))
            if not ok:
                rejected.append(where + (function["downstream"],))
            if ready and not ok:
                disagreements.append(where + (function["downstream"],))
    print(json.dumps({"counts": counts, "unready": unready[:50], "downstream_rejected": rejected[:50],
                      "ready_but_rejected": disagreements,
                      "rtl_unsupported": unsupported[:50], "supported_but_unready": obligation[:50], "bridge_rejected": bridge_rejected[:50],
                      "ltl_builtins_rejected": builtins_rejected[:50],
                      "ltl_builtins_ok_but_bridge_rejected": builtins_disagree,
                      "rtl_builtins_unready": rtl_unready[:50],
                      "builtin_shapes_unready": shapes_unready[:50], "builtin_bases_bad": bases_bad[:50],
                      "front_premises_failed": front_bad[:50],
                      "function_premises_failed": premise_failed[:50], "not_measured": len(missing),
                      "not_measured_examples": missing[:10]}, indent=1, default=str))


if __name__ == "__main__":
    main()
