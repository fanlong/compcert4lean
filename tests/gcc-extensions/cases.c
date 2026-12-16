/* GCC extensions the Lean C frontend supports since lean-c-frontend 348c8ca, against CompCert.
   `run.py` compares each CASE through both frontends against its expected verdict.

   GCC's libc string and memory builtins, which CompCert's Elab rejects (`use of unknown
   builtin`) and the profile's `libc-builtin` class makes unknown builtins for the frontend
   (lean-c-frontend #114): (1) `__builtin_memset` and `__builtin_strlen` without <string.h>,
   (2) `__builtin_strcmp` with it, (3) `__builtin_strchr` and `__builtin_bzero`; (4) the libc
   functions themselves, which both accept; (22) `__has_builtin(__builtin_memset)`, which is 1
   for CompCert's preprocessor (GCC's), whose Elab then rejects the call, and 0 for the frontend,
   which takes the other branch.

   The `common` and `nocommon` attributes, which CompCert ignores (`unknown attribute`), as the
   translator ignores `GlobalVar.common`: (5) on tentative and initialised definitions, and (6)
   the same with `-fcommon` (run.py adds it).

   GCC's `mode` attribute, which CompCert ignores (`unknown attribute`), so that a declaration
   has its declared type. The profile's `mode` class (lean-c-frontend #114) rejects a mode that
   changes the type, and the frontend gives a mode that does not the declared type, as CompCert.
   Equal: (7) `SF` on `float`, (8) `DF` on `double`, (13) `SI` on `int` and `unsigned`, (14)
   `DI` on `long`, (19) `QI` on `signed char` and `unsigned char`, (21) `word` and `pointer` on
   `long`. Rejected by the frontend: (9) `SF` on `int`, GCC's error (`attr.mode-type`); (10) `SF`
   on `double`, (11) `DF` on `float`, (12) `DI` on `int`, (15) `DI` on `long long` (the same
   Csyntax type, `Tlong`, for CompCert: rejected all the same, as the C types differ), (16) on a
   member, (17) on a parameter, (18) on a K&R parameter, (20) a vector mode, `V4SF`.

   (23) An attribute after a parameter's declarator (`int p __attribute__((unused))`), which GCC
   and CompCert accept and the frontend's parser does not (`parse.expected`). */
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
#elif CASE == 13
int a __attribute__((mode(SI)));
typedef unsigned u __attribute__((__mode__(__SI__)));
u f(u x) { return x + a; }
#elif CASE == 14
long a __attribute__((mode(DI)));
long f(void) { return a; }
#elif CASE == 15
long long a __attribute__((mode(DI)));
#elif CASE == 16
struct s { int m __attribute__((mode(DI))); } v;
#elif CASE == 17
int f(__attribute__((mode(DI))) int p) { return sizeof p; }
#elif CASE == 18
int f(p) int p __attribute__((mode(DI))); { return sizeof p; }
#elif CASE == 19
signed char a __attribute__((mode(QI)));
typedef unsigned char b __attribute__((mode(QI)));
b f(b x) { return x + a; }
#elif CASE == 20
typedef float v __attribute__((mode(V4SF)));
#elif CASE == 21
long a __attribute__((mode(word)));
long b __attribute__((mode(pointer)));
long f(void) { return a + b; }
#elif CASE == 22
char buf[16];
void f(void) {
#if __has_builtin(__builtin_memset)
  __builtin_memset(buf, 0, sizeof buf);
#else
  buf[0] = 0;
#endif
}
#elif CASE == 23
int f(int p __attribute__((unused))) { return 0; }
#endif
