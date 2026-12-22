/* long double under both CompCert settings, compared with the OCaml frontend by
   tests/long-double/run.py, which holds the expected verdict of each case, or one at a time:

     python3 scripts/compare_frontends.py tests/long-double/cases.c --flag=-DCASE=N [--flag=-flongdouble]

   With -flongdouble both frontends make long double double (8 bytes, aligned to 8) and the
   Csyntax is equal in every case but 14, 15 and 19 (below). Without it CompCert rejects long double where C2C meets the
   type, after Elab has folded the constant expressions and Cleanup has removed the unused
   declarations; the Lean frontend rejects long double written anywhere outside the system
   headers (the profile's long-double class), and the values of system-header declarations.
   The cases where they then differ (CompCert accepts, Lean rejects) are marked "differs".
   Cases 14 and 15 differ in both settings, as the frontend has its own <math.h> classification
   macros: without -flongdouble CompCert rejects them (glibc's isnan calls __isnanl), and the
   frontend accepts 14.

   (1) sizeof in an expression, (2) in an array bound (differs), (3) in a case label (differs),
   (4) in an enumerator (differs), (5) _Alignof in a static initialiser, (6) a long double
   constant in a static initialiser, (7) an unused typedef (differs), (8) an unused extern
   declaration (differs), (9) a long double object and arithmetic, (10) a structure member and
   its layout, (11) a cast, (12) a function taking and returning long double, (13) va_arg,
   (14) <math.h>: isnan, fabs and signbit of a double, (15) <math.h>: fabsl and isnan of a
   long double, (16) <stdlib.h>: strtod and atof, with strtold declared and unused, (17)
   <stdlib.h>: strtold, (18) <float.h>: LDBL_MAX and LDBL_MANT_DIG, (19) the predefined
   __SIZEOF_LONG_DOUBLE__ (differs: 16 from CompCert's preprocessor, 8 on the frontend's target). */
#if CASE == 14 || CASE == 15
#include <math.h>
#endif
#if CASE == 16 || CASE == 17
#include <stdlib.h>
#endif
#if CASE == 18
#include <float.h>
#endif
#if CASE == 13
#include <stdarg.h>
#endif

#if CASE == 1
unsigned long f(void) { return sizeof(long double); }
#elif CASE == 2
char a[sizeof(long double)];
char b[sizeof(long double) * 2 + _Alignof(long double)];
#elif CASE == 3
int f(int x) {
  switch (x) {
  case sizeof(long double): return 1;
  case 2 * sizeof(long double): return 2;
  default: return 0;
  }
}
#elif CASE == 4
enum e { A = sizeof(long double), B = _Alignof(long double) };
int f(void) { return A + B; }
#elif CASE == 5
int n = _Alignof(long double);
unsigned long m = sizeof(long double) + 1;
#elif CASE == 6
double d = 1.5L;
long double ld = 0.1L;
#elif CASE == 7
typedef long double ld;
int f(void) { return 0; }
#elif CASE == 8
extern long double g(long double);
int f(void) { return 0; }
#elif CASE == 9
long double x = 2.0L;
double f(double y) { long double z = x * y + 0.5L; return z; }
#elif CASE == 10
struct s { char c; long double d; int i; } s;
unsigned long sz = sizeof(struct s);
unsigned long off(void) { return (unsigned long) &((struct s *) 0)->i; }
#elif CASE == 11
double f(double y) { return (long double) y / 3; }
#elif CASE == 12
long double f(long double y) { return y + 1; }
double g(double y) { return f(y); }
#elif CASE == 13
double f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long double v = va_arg(ap, long double);
  va_end(ap);
  return v;
}
#elif CASE == 14
int f(double y) { return isnan(y) + signbit(y) + (fabs(y) > 1); }
#elif CASE == 15
int f(long double y) { return isnan(y) + (fabsl(y) > 1); }
#elif CASE == 16
double f(const char *s) { return strtod(s, 0) + atof(s); }
#elif CASE == 17
double f(const char *s) { return strtold(s, 0); }
#elif CASE == 18
double f(void) { return LDBL_MAX + LDBL_MANT_DIG; }
#elif CASE == 19
int n = __SIZEOF_LONG_DOUBLE__;
#elif CASE == 20
long double g(long double x) { return __builtin_fabsl(x); }
#endif

int main(void) { return 0; }
