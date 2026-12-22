"""Optimization profiles, frontend metadata, and executable pass witnesses."""

import copy
import json
from pathlib import Path
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
from prototype import BUILD, COMPCERT_ROOT, LEAN, lean_prefix, REPO, Bridge, CompileError, compile_source, execute, prepare, reference_flags


class OptimizationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = COMPCERT_ROOT
        prepare(cls.root)
        cls.folder = Path(tempfile.mkdtemp(prefix="optimization-", dir=BUILD))
        print(f"Artifacts: {cls.folder}", flush=True)

    def test_aliases_and_order(self):
        for flags, expected in [([], "O0"), (["-O0"], "O0"), (["-O"], "O2"),
                                (["-O1"], "O2"), (["-O2"], "O2"), (["-O3"], "O2"),
                                (["-O3", "-O0"], "O0"), (["-O0", "-O"], "O2")]:
            self.assertEqual(parse_args(["test.c", *flags]).optimization, expected)
        for flag in ["-O4", "-Os", "-Og", "-Ofast", "-Obranchless", "-fno-inline", "-march=native"]:
            with self.assertRaises(SystemExit):
                parse_args(["test.c", flag])
        self.assertIn("-finline", reference_flags("O2"))
        self.assertIn("-fno-inline", reference_flags("O0"))

    def test_metadata_and_activation(self):
        source = self.folder / "inline.c"
        source.write_text("static inline int declared(int value){return value+1;}\n"
                          "static __attribute__((noinline)) int kept(int value){return value+2;}\n"
                          "static int once(int value){return declared(value)+3;}\n"
                          "int main(void){return once(4)+kept(5)-15;}\n")
        records = {}
        for flag in ["-O0", "-O", "-O1", "-O2", "-O3"]:
            folder = self.folder / flag[1:]
            executable = self.folder / (flag[1:] + ".exe")
            compile_source(parse_args([str(source), flag, "-o", str(executable)]), prepared=True, artifact_dir=folder)
            execute([executable], timeout=10)
            records[flag] = json.loads((folder / "csyntax.json").read_text())
            assembly = (folder / "output.s").read_text()
            self.assertIn("kept:", assembly)
            if flag == "-O0":
                self.assertIn("once:", assembly)
            else:
                self.assertNotIn("once:", assembly)
                self.assertNotIn("declared:", assembly)
                report = folder / "allocation.json"
                execute([*lean_prefix(), "--allocator-report", folder / "csyntax.json", report], timeout=30)
                self.assertTrue(json.loads(report.read_text()))
                with self.assertRaisesRegex(CompileError, "[Ii]nvalid register allocation"):
                    execute([*lean_prefix(), "--test-invalid-allocation", folder / "csyntax.json"], timeout=30)
        data = records["-O2"]
        self.assertEqual(data["format"], "compcert4lean-prototype-v3")
        self.assertEqual(data["configuration"]["optimization"], "O2")
        facts = [entry for _, entry in data["configuration"]["functions"]]
        self.assertIn({"inline": "inline", "static": True}, facts)
        self.assertIn({"inline": "noinline", "static": True}, facts)
        self.assertIn({"inline": "none", "static": True}, facts)
        mutations = [lambda value: value["configuration"].update(optimization="O3"),
                     lambda value: value["configuration"].update(optimization=True),
                     lambda value: value["configuration"].pop("optimization"),
                     lambda value: value.update(target="x86_64-linux-sysv-O0"),
                     lambda value: value["configuration"]["functions"].pop(),
                     lambda value: value["configuration"]["functions"].append(value["configuration"]["functions"][0]),
                     lambda value: value["configuration"]["functions"][0][1].update(inline="always"),
                     lambda value: value["configuration"]["functions"][0][1].update(static="true"),
                     lambda value: value["configuration"]["symbols"].append(value["configuration"]["symbols"][0]),
                     lambda value: value["configuration"]["symbols"][0].__setitem__(0, value["fresh"]),
                     lambda value: value["configuration"]["functions"][0].__setitem__(0, value["fresh"])]
        for mutate in mutations:
            modified = copy.deepcopy(data)
            mutate(modified)
            path = self.folder / "malformed.json"
            path.write_text(json.dumps(modified))
            with self.assertRaises(CompileError):
                execute([*lean_prefix(), path, self.folder / "target.json"], timeout=30)
        expected = json.loads((self.folder / "O2" / "asm.json").read_text())["program"]
        reordered = copy.deepcopy(data)
        for field in ["functions", "symbols"]:
            reordered["configuration"][field].reverse()
        path = self.folder / "reordered.json"
        path.write_text(json.dumps(reordered))
        target = self.folder / "reordered-target.json"
        execute([*lean_prefix(), path, target], timeout=30)
        self.assertEqual(json.loads(target.read_text())["program"], expected)

    def test_signature_mismatch_not_inlined(self):
        # A direct call through an incompatible function type (undefined behaviour
        # only if executed). Upstream CompCert inlines it at -O2 and then rejects the
        # ill-typed RTL at register allocation; it must compile like -O0 here.
        source = self.folder / "mismatch.c"
        source.write_text("static double g(double x) { return x * 2.0; }\n"
                          "int h(void) { return ((int (*)(int))g)(3); }\n"
                          "int main(void) { return 0; }\n")
        for flag in ["-O0", "-O2"]:
            folder = self.folder / ("mismatch-" + flag[1:])
            executable = self.folder / ("mismatch-" + flag[1:] + ".exe")
            compile_source(parse_args([str(source), flag, "-o", str(executable)]), prepared=True, artifact_dir=folder)
            execute([executable], timeout=10)
            self.assertRegex((folder / "output.s").read_text(), r"(call|jmp)[\t ]g\b")

    def test_cse_select_condition_swapped(self):
        # Upstream CompCert a3606608 (AbsInt/CompCert#619): CSE may combine an
        # Osel condition into one that Asmgen.mk_sel cannot emit; the combined
        # condition must be negated and the arms swapped, as Selection does.
        source = self.folder / "select.c"
        source.write_text("int f(double a, double b, int x, int y) { int c = a == b; return c == 0 ? x : y; }\n"
                          "int g(float x) { return (1 ^ (x == 0.0f)) ? 3 : 5; }\n"
                          "volatile double one = 1.0, two = 2.0;\n"
                          "volatile float zero = 0.0f, onef = 1.0f;\n"
                          "int main(void) {\n"
                          "  if (f(one, one, 7, 9) != 9 || f(one, two, 7, 9) != 7) return 1;\n"
                          "  if (g(zero) != 5 || g(onef) != 3) return 2;\n"
                          "  return 0;\n"
                          "}\n")
        for flag in ["-O0", "-O2"]:
            folder = self.folder / ("select-" + flag[1:])
            executable = self.folder / ("select-" + flag[1:] + ".exe")
            compile_source(parse_args([str(source), flag, "-o", str(executable)]), prepared=True, artifact_dir=folder)
            execute([executable], timeout=10)

    def test_structret_not_tailcalled(self):
        # Upstream CompCert db363e11 (AbsInt/CompCert#609): Tailcall must not turn a
        # call into a tail call when caller and callee differ in cc_structret.
        source = self.folder / "structret.c"
        source.write_text("int printf(const char *, ...);\n"
                          "struct S { int a, b, c; };\n"
                          "int n;\n"
                          "__attribute__((noinline)) void g(void) { n++; }\n"
                          "struct S f(void) { g(); }\n"
                          "int main(void) { int x = 5; f(); printf(\"%d %d\\n\", x, n); return 0; }\n")
        reference = self.folder / "structret-gcc.exe"
        execute(["gcc", "-O2", "-w", "-o", reference, source], timeout=60)
        expected = execute([reference], timeout=10)
        self.assertEqual(expected, b"5 1\n")
        for flag in ["-O0", "-O2"]:
            folder = self.folder / ("structret-" + flag[1:])
            executable = self.folder / ("structret-" + flag[1:] + ".exe")
            compile_source(parse_args([str(source), flag, "-fstruct-passing", "-o", str(executable)]),
                           prepared=True, artifact_dir=folder)
            self.assertEqual(execute([executable], timeout=10), expected)
            self.assertNotRegex((folder / "output.s").read_text(), r"jmp[\t ]g\b")

    def test_bool_result_normalized(self):
        # Upstream CompCert 2685140b (AbsInt/CompCert#612): a _Bool returned by a
        # GCC-compiled function only defines %al, so the caller must normalize it.
        library = self.folder / "boollib.c"
        library.write_text("#include <stdbool.h>\n"
                           "bool same(const int *p, const int *q) { return *p == *q; }\n")
        source = self.folder / "boolmain.c"
        source.write_text("#include <stdio.h>\n#include <stdbool.h>\n"
                          "bool same(const int *p, const int *q);\n"
                          "int main(void) {\n"
                          "  int a = 1000, b = 2000;\n"
                          "  printf(\"%d %d\\n\", same(&a, &b), same(&a, &a));\n"
                          "  return 0;\n"
                          "}\n")
        library_object = self.folder / "boollib.o"
        execute(["gcc", "-O2", "-c", "-o", library_object, library], timeout=60)
        reference = self.folder / "bool-gcc.exe"
        execute(["gcc", "-O2", "-o", reference, source, library_object], timeout=60)
        expected = execute([reference], timeout=10)
        self.assertEqual(expected, b"0 1\n")
        for flag in ["-O0", "-O2"]:
            folder = self.folder / ("bool-" + flag[1:])
            executable = self.folder / ("bool-" + flag[1:] + ".exe")
            compile_source(parse_args([str(source), str(library_object), flag, "-o", str(executable)]),
                           prepared=True, artifact_dir=folder)
            self.assertEqual(execute([executable], timeout=10), expected)

    def test_optimized_printer_snapshot(self):
        folder = self.folder / "printer-profile"
        folder.mkdir()
        source = folder / "source.c"
        source.write_text("int main(void){return 0;}\n")
        bridge = Bridge(self.root, folder, time.monotonic() + 30)
        try:
            bridge.request({"root": str(self.root), "source": str(source), "preprocessor": [],
                            "configuration": {"pic": False, "pie": False, "common": False, "optimization": "O2"},
                            "preprocessed": str(folder / "input.i"), "csyntax": str(folder / "source.json")})
            target = folder / "target.json"
            execute([*lean_prefix(), "--diagnose", folder / "source.json", target, folder / "passes"], timeout=30)
            for tag in range(9):
                self.assertTrue((folder / "passes" / f"rtl-{tag}.json").is_file())
            data = json.loads(target.read_text())
            data["configuration"]["optimization"] = "O0"
            target.write_text(json.dumps(data))
            with self.assertRaises(CompileError):
                bridge.request({"operation": "print", "input": str(target), "output": str(folder / "output.s")})
        finally:
            bridge.close()
        self.assertIn(b"inconsistent assembly relocation configuration", (folder / "bridge.stderr").read_bytes())


if __name__ == "__main__":
    unittest.main(verbosity=2)
