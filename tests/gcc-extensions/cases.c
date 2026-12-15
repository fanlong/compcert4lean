/* GCC extensions the Lean C frontend supports since lean-c-frontend 348c8ca, against CompCert.
   `run.py` compares each CASE through both frontends against its expected verdict.

   GCC's libc string and memory builtins, which the frontend makes calls of the libc functions
   and CompCert's Elab rejects (`use of unknown builtin`), as the translator does
   (`Builtins.libcBuiltins`): (1) `__builtin_memset` and `__builtin_strlen` without
   <string.h>, (2) `__builtin_strcmp` with it, (3) `__builtin_strchr` and `__builtin_bzero`;
   (4) the libc functions themselves, which both accept.

   The `common` and `nocommon` attributes, which CompCert ignores (`unknown attribute`), as the
   translator ignores `GlobalVar.common`: (5) on tentative and initialised definitions, and (6)
   the same with `-fcommon` (run.py adds it).

   `mode(SF)` and `mode(DF)`, which CompCert ignores (`unknown attribute`): (7) `SF` on `float`
   and (8) `DF` on `double`, the declared types, which both read alike; (9) `SF` on `int`, which
   the frontend rejects, as GCC does (`attr.mode-type`); (10) `SF` on `double` and (11) `DF`
   on `float`, which give the frontend, as GCC, `float` and `double`, and CompCert the declared
   type; (12) `DI` on `int`, likewise (a known difference, compare_frontends.py). */
#if CASE == 1
char buf[16];
unsigned long f(const char *s) { __builtin_memset(buf, 0, sizeof buf); return __builtin_strlen(s); }
#elif CASE == 2
#include <string.h>
int f(const char *s) { return __builtin_strcmp(s, "a"); }
#elif CASE == 3
char *f(const char *s) { char *p = __builtin_strchr(s, 'a'); __builtin_bzero(p, 1); return p; }
#elif CASE == 4
#include <string.h>
char buf[16];
unsigned long f(const char *s) { memset(buf, 0, sizeof buf); return strlen(s) + strcmp(s, "a"); }
#elif CASE == 5 || CASE == 6
int c1 __attribute__((common));
int c2 __attribute__((nocommon));
int c3;
int c4 __attribute__((common)) = 1;
static int c5 __attribute__((common));
int use(void) { return c1 + c2 + c3 + c4 + c5; }
#elif CASE == 7
typedef float t __attribute__((mode(SF)));
t a;
int f(t x) { return sizeof a + (x < a); }
#elif CASE == 8
typedef double t __attribute__((__mode__(__DF__)));
t a;
int f(t x) { return sizeof a + (x < a); }
#elif CASE == 9
typedef int t __attribute__((mode(SF)));
t a;
#elif CASE == 10
typedef double t __attribute__((mode(SF)));
t a;
#elif CASE == 11
typedef float t __attribute__((mode(DF)));
t a;
#elif CASE == 12
typedef int t __attribute__((mode(DI)));
t a;
#endif
