"""A builtin called through a cast to another signature is an ordinary call.

Selection turns a direct call of a builtin into the builtin only when the
call's signature is the builtin's (`sel_stmt`'s guard), so a call through a
mismatched cast of a builtin's address stays a call (a tail call at O2) and
RTL stays well typed.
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
from prototype import BUILD, COMPCERT_ROOT, compile_source, prepare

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
        for optimization in ["O0", "O2"]:
            with self.subTest(optimization=optimization):
                output = folder / f"builtin_cast-{optimization}.s"
                options = parse_args([str(source), "-S", f"-{optimization}", "-o", str(output),
                                      "--compcert-root", str(root)])
                compile_source(options, prepared=True, artifact_dir=folder / optimization)
                assembly = output.read_text()
                direct = function_body(assembly, "direct")
                self.assertIn("bswap", direct)
                self.assertNotIn("call", direct)
                self.assertRegex(function_body(assembly, "cast"), r"\b(?:call|jmp)\s+__builtin_bswap\b")
        shutil.rmtree(folder)


if __name__ == "__main__":
    unittest.main()
