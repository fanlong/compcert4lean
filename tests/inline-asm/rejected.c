/* Extended asm that CompCert's ExtendedAsm rejects (CASE 1-10) and the Lean frontend's
   translator rejects with the same diagnostic, two that both accept (11, 12), and asm labels on
   declarations, a syntax error for CompCert's parser, which has none, and rejected by the
   frontend's profile (lean-c-frontend #102: `profile.register-variable` for 13,
   `profile.asm-label` for 14-22): (13) an explicit register variable; at file scope, (14) an
   extern object, (15) a defined object, (16) a static object, (17) a function declaration before
   its definition, (18) a label equal to the C name, (19) a second name for an existing symbol,
   (20) an unused declaration; at block scope, (21) an extern object, (22) an extern function
   declaration; clobbers written with the `%` GCC accepts, which CompCert rejects: (23) "%rax",
   (24) "%xmm1" after clobbers CompCert accepts. GCC's `N` (an unsigned 8-bit immediate) and
   x86-64's register classes other than `r`, which the frontend accepts and CompCert's
   ExtendedAsm, which reads only the letters `r`, `m`, `i` and `n`, rejects unless one of those
   is present; the translator applies its rules to the constraint as written
   (`AsmInput.written`): (25) "Nd" on a variable and (28) "N" on a qualifying constant, which
   both reject; (26) "Nr", (27) "Ni", (29) "rd", (30) "=ra", (31) "nN" and (32) "rx", which
   both read as `r`, `i`, `r`, `r`, `n` and `r`; (33) "q" and (34) "S", which both reject. The letters CompCert reads, alone and combined: (35) "rm" and
   "mr" (a register for CompCert, as for the frontend, which chooses among them), (36) "ri" and
   "ir" on constants (a register), (37) "=mr" (a register), (38) "=ri" (a register; the
   frontend drops the immediate), (39) "n" on a variable, which both reject, (40) "N" on 300,
   which both reject, and (41) "rg", which CompCert reads as `r` and the frontend rejects (the
   letter `g`). `frontends.py` checks the expected verdicts:

     python3 tests/inline-asm/frontends.py

   (1) a read-write output, (2) two outputs, (3) a register class other than r, (4) a matching
   constraint, (5) an SSE class, (6, 7) clobbers GCC accepts and CompCert does not, (8) a
   register-pair modifier on x86-64, (9) an operand number out of range (the frontend's own
   diagnostic), (10) an early clobber; (11) "=rm" and "im" (CompCert's register and memory
   readings), (12) "%%0" and an unused constant. */
#if CASE == 14
extern int lx __asm__("ly");
int use(void) { return lx; }
#elif CASE == 15
int lx __asm__("ly") = 1;
#elif CASE == 16
static int lx __asm__("ly");
int *use(void) { return &lx; }
#elif CASE == 17
int lf(int) __asm__("lg");
int lf(int v) { return v; }
#elif CASE == 18
int lx __asm__("lx");
int use(void) { return lx; }
#elif CASE == 19
int la;
extern int lb __asm__("la");
int use(void) { return lb; }
#elif CASE == 20
extern double lunused __asm__("lother");
#endif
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
#elif CASE == 21
  extern int lx __asm__("ly");
  x = lx;
#elif CASE == 22
  extern int lg(int) __asm__("lh");
  x = lg(a);
#elif CASE == 23
  asm("op" : : : "%rax");
#elif CASE == 24
  asm("op %0" : : "r"(a) : "rbx", "memory", "cc", "%xmm1");
#elif CASE == 25
  asm("outb %%al, %w0" : : "Nd"((unsigned short)a));
#elif CASE == 26
  asm("op %0" : : "Nr"(a));
#elif CASE == 27
  asm("op %0" : : "Ni"(5));
#elif CASE == 28
  asm("outb %%al, %0" : : "N"(0x80));
#elif CASE == 29
  asm("op %0" : : "rd"(a));
#elif CASE == 30
  asm("op %0" : "=ra"(x));
#elif CASE == 31
  asm("op %0" : : "nN"(5));
#elif CASE == 32
  asm("op %0" : : "rx"(a));
#elif CASE == 33
  asm("op %0" : : "q"(a));
#elif CASE == 34
  asm("op %0" : : "S"(a));
#elif CASE == 35
  asm("op %0 %1" : : "rm"(a), "mr"(y));
#elif CASE == 36
  asm("op %0 %1" : : "ri"(5), "ir"(7));
#elif CASE == 37
  asm("op %0" : "=mr"(x));
#elif CASE == 38
  asm("op %0" : "=ri"(x));
#elif CASE == 39
  asm("op %0" : : "n"(a));
#elif CASE == 40
  asm("op %0" : : "N"(300));
#elif CASE == 41
  asm("op %0" : : "rg"(a));
#endif
}
