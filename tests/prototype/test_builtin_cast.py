"""A builtin called through a cast to another signature.

In the completeness pipeline (`--allocator=complete`), Selection turns a
direct call of a builtin into the builtin only when the call's signature is
the builtin's (`SelectionOracle.builtinCastsAsCalls`), so a call through a
mismatched cast of a builtin's address stays a call (a tail call at O2) and
RTL stays well typed. The default pipeline selects the builtin, as CompCert
does, and the allocation stage rejects the ill-typed RTL.
The call is undefined behaviour in C, so the test only compiles to assembly.
"""

import re
import shutil
import tempfile
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
import os
from unittest.mock import patch

from prototype import BUILD, COMPCERT_ROOT, CompileError, compile_source, prepare

SOURCE = """\
unsigned direct(unsigned x) { return __builtin_bswap(x); }
long cast(int x) { return ((long (*)(int))__builtin_bswap)(x); }
"""


def function_body(assembly, name):
    match = re.search(rf"^{name}:\n(.*?)^\s*(?:ret|jmp\s+\S+)$", assembly, re.S | re.M)
    if match is None:
        raise AssertionError(f"no function {name} in assembly")
    return match.group(0)


class BuiltinCastTests(unittest.TestCase):
    def test_mismatched_builtin_call_stays_a_call(self):
        root = COMPCERT_ROOT.resolve()
        prepare(root)
        folder = Path(tempfile.mkdtemp(prefix="builtin-cast-", dir=BUILD))
        print(f"Artifacts: {folder}", flush=True)
        source = folder / "builtin_cast.c"
        source.write_text(SOURCE)
        for pipeline in ["complete", "default"]:
            for optimization in ["O0", "O2"]:
                with self.subTest(pipeline=pipeline, optimization=optimization), \
                        patch.dict(os.environ, {"COMPCERT4LEAN_ALLOCATOR": pipeline}):
                    output = folder / f"builtin_cast-{pipeline}-{optimization}.s"
                    options = parse_args([str(source), "-S", f"-{optimization}", "-o", str(output),
                                          "--compcert-root", str(root)])
                    artifacts = folder / pipeline / optimization
                    if pipeline == "default":
                        with self.assertRaisesRegex(CompileError, "ill-typed"):
                            compile_source(options, prepared=True, artifact_dir=artifacts)
                        continue
                    compile_source(options, prepared=True, artifact_dir=artifacts)
                    assembly = output.read_text()
                    direct = function_body(assembly, "direct")
                    self.assertIn("bswap", direct)
                    self.assertNotIn("call", direct)
                    self.assertRegex(function_body(assembly, "cast"), r"\b(?:call|jmp)\s+__builtin_bswap\b")
        shutil.rmtree(folder)


if __name__ == "__main__":
    unittest.main()
