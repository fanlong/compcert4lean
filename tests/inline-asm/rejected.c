/* Extended asm that CompCert's ExtendedAsm rejects (CASE 1-10) and the Lean frontend's
   translator rejects with the same diagnostic, two that both accept (11, 12), and an explicit
   register variable (13), a syntax error for CompCert's parser, which has no asm labels on
   declarations, and rejected by the translator:

     for n in $(seq 1 13); do
       python3 scripts/compare_frontends.py tests/inline-asm/rejected.c --flag=-finline-asm --flag=-DCASE=$n
     done

   (1) a read-write output, (2) two outputs, (3) a register class other than r, (4) a matching
   constraint, (5) an SSE class, (6, 7) clobbers GCC accepts and CompCert does not, (8) a
   register-pair modifier on x86-64, (9) an operand number out of range (the frontend's own
   diagnostic), (10) an early clobber; (11) "=rm" and "im" (CompCert's register and memory
   readings), (12) "%%0" and an unused constant. */
int x, y;
void f(int a) {
#if CASE == 1
  asm("op %0" : "+r"(x));
#elif CASE == 2
  asm("op %0 %1" : "=r"(x), "=r"(y));
#elif CASE == 3
  asm("op %0" : "=a"(x));
#elif CASE == 4
  asm("op %0" : "=r"(x) : "0"(a));
#elif CASE == 5
  asm("op %0" : : "x"(a));
#elif CASE == 6
  asm("op" : : : "ax");
#elif CASE == 7
  asm("op" : : : "flags");
#elif CASE == 8
  asm("op %Q0" : : "r"(a));
#elif CASE == 9
  asm("op %3" : : "r"(a));
#elif CASE == 10
  asm("op %0" : "=&r"(x));
#elif CASE == 11
  asm("op %0" : "=rm"(x) : "im"(a));
#elif CASE == 12
  asm("op %%0 %1" : : "r"(a), "i"(3));
#elif CASE == 13
  register int r10 asm("r10") = a;
  asm("op %0" : : "r"(r10));
#endif
}
