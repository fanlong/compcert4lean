"""The address of a symbol defined in a shared library is the one the library sees.

A function that a unit only declares is addressed through the GOT in every code
model. A lone `leaq f(%rip)` would make a non-PIE `ld` give `f` an ordinary PLT
entry, and the executable's `&f` would then differ from libc's (`&ungetc`, as in
`regression/extern2.c`). An undefined object keeps its direct reference, which
a copy relocation resolves to the one address that the libraries also use.
"""

import re
import tempfile
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_c import parse_args
from prototype import BUILD, COMPCERT_ROOT, compile_source, execute, prepare

SOURCE = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>

extern char **environ;

int main(void)
{
  int failures = 0;
  if ((void *) &ungetc != dlsym(RTLD_DEFAULT, "ungetc")) {
    printf("&ungetc differs from libc's ungetc\n");
    failures++;
  }
  if ((void *) &environ != dlsym(RTLD_DEFAULT, "environ")) {
    printf("&environ differs from libc's environ\n");
    failures++;
  }
  return failures;
}
"""

# A RIP-relative `lea` of a symbol, as either printer writes it: the OCaml
# printer's `leaq\tf(%rip)` or the Lean printer's `lea f(%rip)`.
def direct_lea(symbol):
    return re.compile(r"\blea[q]?\s+" + re.escape(symbol) + r"\(%rip\)")


class ExternAddressTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        prepare(COMPCERT_ROOT)
        cls.artifacts = Path(tempfile.mkdtemp(prefix="extern-address-", dir=BUILD))
        print(f"Artifacts: {cls.artifacts}", flush=True)

    def compile(self, folder, flags, output, *extra):
        source = folder / "address.c"
        source.write_text(SOURCE)
        options = parse_args([str(source), *flags, *extra, "-o", str(output), "-ldl",
                              "--compcert-root", str(COMPCERT_ROOT)])
        compile_source(options, prepared=True, artifact_dir=folder / ("artifacts-" + output.name))

    def test_addresses_match_the_shared_library(self):
        for flags in [["-O0"], ["-O2"], ["-O0", "-fpic"], ["-O2", "-fpic"]]:
            with self.subTest(flags=flags):
                folder = self.artifacts / "_".join(name.lstrip("-") for name in flags)
                folder.mkdir()
                self.compile(folder, flags, folder / "address.s", "-S")
                assembly = (folder / "address.s").read_text()
                self.assertIn("ungetc@GOTPCREL(%rip)", assembly)
                self.assertNotRegex(assembly, direct_lea("ungetc"))
                if "-fpic" not in flags:
                    self.assertRegex(assembly, direct_lea("environ"))
                self.compile(folder, flags, folder / "program")
                execute([folder / "program"], timeout=10, log=folder / "execute")


if __name__ == "__main__":
    unittest.main()
