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
   and CompCert accept, and the frontend too since lean-c-frontend #136: the Csyntax is equal.

   GCC's builtins for overflow and fortification (lean-c-frontend #100, #104, #110), none of
   which C2C's or x86's builtin tables declare, so that Elab rejects every call (`use of unknown
   builtin`), and the translator too, wherever the call is: (24) `__builtin_add_overflow_p`, (25)
   `__builtin_object_size` and `__builtin_dynamic_object_size`, (26) `__builtin_va_arg_pack` and
   `__builtin_va_arg_pack_len` in a `gnu_inline` definition, (27) a typed overflow builtin,
   `__builtin_sadd_overflow`, (29) `__builtin_trap` in an unused static function, which
   Cleanup would remove; (28) `__builtin___memcpy_chk`, a call of glibc's `__memcpy_chk` for
   the frontend, which `libc-builtin` rejects. (33) `<string.h>` with `-D_FORTIFY_SOURCE=2
   -D__OPTIMIZE__`: glibc's fortification wrappers need `__GNUC__`, which the driver undefines,
   as CompCert's preprocessor does, so neither frontend sees them.

   `bswap`, `clz`, `ctz` and `popcount` of a constant, which the frontend folds where an integer
   constant expression is required and CompCert does not (a known difference,
   compare_frontends.py): (30) `__builtin_popcount` in an array bound, (31) `__builtin_bswap32`
   in a `case` label, (32) `__builtin_clz` in a static initialiser. */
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
#elif CASE == 24
int f(int a, int b) { return __builtin_add_overflow_p(a, b, (short)0); }
#elif CASE == 25
unsigned long f(char *p) { return __builtin_object_size(p, 0) + __builtin_dynamic_object_size(p, 2); }
#elif CASE == 26
int printf(const char *, ...);
extern inline __attribute__((gnu_inline)) int logf_(const char *fmt, ...)
{ return __builtin_va_arg_pack_len() + printf(fmt, __builtin_va_arg_pack()); }
int g(void) { return logf_("%d", 1); }
#elif CASE == 27
int f(int a, int b, int *r) { return __builtin_sadd_overflow(a, b, r); }
#elif CASE == 28
#include <string.h>
char d[8];
void f(const char *s) { __builtin___memcpy_chk(d, s, 4, sizeof d); }
#elif CASE == 29
static void die(void) { __builtin_trap(); }
int f(void) { return 0; }
#elif CASE == 30
int a[__builtin_popcount(7)];
#elif CASE == 31
int f(unsigned n) { switch (n) { case __builtin_bswap32(1): return 1; } return 0; }
#elif CASE == 32
int x = __builtin_clz(1);
#elif CASE == 33
#include <string.h>
char d[8];
void f(const char *s) { memcpy(d, s, 4); strcpy(d, s); }
#endif
