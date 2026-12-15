"""Diagnostic: measure unspillable register demand over C sources (no allocation change).

usage: python3 tests/allocator/demand.py [--compcert-root DIR] [--jobs N] [-O 0|2 ...] SOURCES_OR_DIRS...
"""

import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
from prototype import BUILD, COMPCERT_ROOT, LEAN, lean_prefix, REPO, compile_source, execute, prepare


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
        execute([*lean_prefix(), "--unspillable-demand", csyntax, case / "demand.json"], timeout=600)
        functions = json.loads((case / "demand.json").read_text())
    except Exception as exception:
        return {"source": str(source), "level": level, "compile": error, "demand": str(exception)[-300:]}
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
    folder = Path(tempfile.mkdtemp(prefix="demand-", dir=BUILD))
    jobs = [(source.resolve(), int(level)) for level in (options.levels or ["0", "2"]) for source in sources]
    with ThreadPoolExecutor(max_workers=options.jobs) as executor:
        results = list(executor.map(lambda job: measure(job[0], job[1], options.compcert_root, folder), jobs))
    output = options.output or folder / "results.json"
    output.write_text(json.dumps(results) + "\n")
    print(f"results: {output}")
    if not summarize(results):
        sys.exit(1)


# Inputs that violate `asmFits` (more "r" operands than free registers); every other input must
# never make the spill step pick an unspillable node.
EXPECTED_PICK_FAILURES = {"asm_r16.c", "asm_r20.c", "reserved_asm10.c"}


def summarize(results):
    worst = {0: {}, 1: {}}
    failures, frontend = [], 0
    bound_failures, fresh_failures, pick_failures, rounds_checked = [], [], [], 0
    for result in results:
        if "functions" not in result:
            frontend += 1
            continue
        for function in result["functions"]:
            rounds = function["rounds"]
            if isinstance(rounds, str):
                failures.append((result["source"], result["level"], function["identifier"], rounds))
                continue
            for round_ in rounds:
                if round_["outcome"].startswith("error") or round_["outcome"] == "fuel":
                    failures.append((result["source"], result["level"], function["identifier"], round_["outcome"]))
                if round_["classes"]:
                    rounds_checked += 1
                    where = (Path(result["source"]).name, result["level"], function["identifier"], round_["round"])
                    if not round_["classes"][0].get("selectBound", True):
                        bound_failures.append(where)
                    if not round_["classes"][0].get("freshUnspillable", True):
                        fresh_failures.append(where)
                    if not round_["classes"][0].get("spillPicksSpillable", True):
                        pick_failures.append(where + (round_["classes"][0].get("spillPickAt", ""),))
                for class_id, stat in enumerate(round_["classes"]):
                    where = (Path(result["source"]).name, result["level"], function["identifier"])
                    for key in ["pointwise", "maxMergedUnspillable", "unspillableWithSpillableMember", "core", "initialCore"]:
                        if stat[key] > worst[class_id].get(key, (-1,))[0]:
                            at = stat.get("pointwiseAt") if key == "pointwise" else stat.get("minSlackAt")
                            worst[class_id][key] = (stat[key], where, at, stat["capacity"])
                    if stat["minSlack"] is not None:
                        best = worst[class_id].get("minSlack")
                        if best is None or stat["minSlack"] < best[0]:
                            worst[class_id]["minSlack"] = (stat["minSlack"], where, stat["minSlackAt"], stat["capacity"])
                    rounds_seen = worst[class_id].get("rounds", (0,))[0]
                    if round_["round"] + 1 > rounds_seen:
                        worst[class_id]["rounds"] = (round_["round"] + 1, where, "", stat["capacity"])
    print(json.dumps({"skipped_frontend": frontend, "failures": failures,
                      "rounds_checked": rounds_checked, "selectBound_failures": bound_failures,
                      "freshUnspillable_failures": fresh_failures,
                      "spillPicksSpillable_failures": pick_failures,
                      "integer": worst[0], "float": worst[1]}, indent=1, default=str))
    unexpected = [where for where in pick_failures if where[0] not in EXPECTED_PICK_FAILURES]
    if unexpected:
        print("unexpected unspillable spill picks:", unexpected)
    return not unexpected


if __name__ == "__main__":
    main()
