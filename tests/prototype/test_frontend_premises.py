"""The §7 Csyntax premises hold on the small-tests corpus.

For every program in small-tests c/ and regression/ that the upstream frontend
accepts, the executable checks of `FreshIdents`, `SourceForm`, `ExtSigs`,
`StackFits`, `NoHelperRefs`, `HelperUnique` and `HelpersDeclared` must pass,
so the hypotheses of the frontend completeness results hold on real C
(including C2C's direct calls to the `__compcert_va_*` helpers in the varargs
tests). Only the frontend runs, not the Lean pipeline.
"""

import shutil
import tempfile
import time
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
from prototype import BUILD, COMPCERT_ROOT, REPO, Bridge, CompileError, execute, prepare
import prototype

# These checks exercise the OCaml bridge, so they select `--frontend=ocaml
# --printer=ocaml` as the defaults of this process.
prototype.select_ocaml_bridge()

CORPUS = REPO / "tests" / "small-tests"


class FrontendPremisesTests(unittest.TestCase):
    def test_corpus_satisfies_premises(self):
        root = COMPCERT_ROOT.resolve()
        prepare(root)
        folder = Path(tempfile.mkdtemp(prefix="frontend-premises-", dir=BUILD))
        print(f"Artifacts: {folder}", flush=True)
        sources = sorted((CORPUS / "c").glob("*.c")) + sorted((CORPUS / "regression").glob("*.c"))
        produced, refused = [], []
        for source in sources:
            options = parse_args([str(source), "-S", "-o", str(folder / "unused.s")])
            unit = folder / source.stem
            unit.mkdir()
            deadline = time.monotonic() + 120
            bridge = Bridge(root, unit, deadline)
            try:
                bridge.request({"root": str(root), "source": str(source),
                                "preprocessor": options.preprocessor, "language": options.language,
                                "standard": options.std,
                                "configuration": {"pic": options.pic, "pie": False,
                                                  "common": options.common,
                                                  "optimization": options.optimization},
                                "preprocessed": str(unit / "input.i"),
                                "csyntax": str(unit / "csyntax.json")})
                produced.append(unit / "csyntax.json")
            except CompileError:
                refused.append(source.name)
            finally:
                bridge.close()
        print(f"frontend accepted {len(produced)}, refused {len(refused)}: {refused}", flush=True)
        self.assertGreaterEqual(len(produced), 100)
        execute(["lake", "env", "lean", "--run", "tests/prototype/FrontendPremises.lean", *map(str, produced)],
                cwd=REPO, timeout=1200, log=folder / "premises")
        shutil.rmtree(folder)


if __name__ == "__main__":
    unittest.main()
