"""The CompCert C checker `CsyntaxOk.programOk` accepts the small-tests corpus.

Every program in small-tests c/ and regression/ that the upstream frontend
accepts must pass the checker, so the hypothesis of `FrontendOk.cshmgen_ok`
holds on real C. They must also pass the CompCert C typing check
`CsyntaxTy.programTy` and `FrontendFresh.FreshIdents` (and, as a cross-check,
`FrontendForms.SourceForm`, which `programOk` implies), and the Cminorgen
stack-size premise `FrontendForms.StackFits`, and Selection's helper premises
`FrontendHelpers.HelpersDeclared`, `HelperUnique` and `NoHelperRefs`, the builtin premise
`BuiltinShapesSimplExpr.CsyntaxReadyProgram`, the control check
`SimplExprReady.cxProgramReady` (`break`, `continue` and `return e` placement,
distinct and defined labels), `GlobalsDeclared.globalsDeclaredB` (every
referenced global is declared), the hypotheses of
`CsyntaxTy.cminor_type_function` and `CsyntaxTy.cminor_switch_keys` (which
includes switch labels in `[0, modulus)`), and SimplExpr's temporaries must be fresh. The SimplLocals output of each accepted program must also pass
the Clight typing check `ClightTy.programTy`, the hypothesis of
`ClightTy.cminor_type_function`, and every Cminor function after Cshmgen and
Cminorgen must pass `SelectionReady.cmFunReadyB` (the hypothesis of
`SelectionReady.rtlgen_succeeds`). Only the frontend runs, not the Lean pipeline.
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


class FrontendCheckerTests(unittest.TestCase):
    def test_corpus_is_accepted(self):
        root = COMPCERT_ROOT.resolve()
        prepare(root)
        folder = Path(tempfile.mkdtemp(prefix="frontend-checker-", dir=BUILD))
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
        execute(["lake", "env", "lean", "--run", "tests/prototype/FrontendChecker.lean", *map(str, produced)],
                cwd=REPO, timeout=1200, log=folder / "checker")
        shutil.rmtree(folder)


if __name__ == "__main__":
    unittest.main()
