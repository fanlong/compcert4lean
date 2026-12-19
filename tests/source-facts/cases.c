/* The source facts the translator reads from the Lean C frontend's AST (lean-c-frontend #105),
   compared with the OCaml frontend by tests/source-facts/run.py, which holds the expected
   verdict of each case, or one at a time:

     python3 scripts/compare_frontends.py tests/source-facts/cases.c --flag=-DCASE=N

   Pragmas (`Program.pragmas`, `Stmt.pragma`). CompCert's C2C carries out `section`,
   `use_section` and `reserve_register` at file scope, for the globals after them, and ignores
   every other pragma with a warning; Elab ignores every pragma in a function body with a
   warning. (1) `section` and `use_section` between globals, (2) an unknown pragma between
   globals, (3) a `use_section` in a function body, which does not apply to the global after the
   function, (4) unknown pragmas and a `_Pragma` in a body, (5) a `GCC diagnostic` pragma and
   an `STDC FP_CONTRACT` pragma, which CompCert ignores, (6) `reserve_register`, (7) an
   ill-formed `section` pragma and (8) an unknown section name, which both reject, (9)
   `scalar_storage_order` and (10) `pack`, which CompCert ignores and the frontend rejects
   (a known difference, compare_frontends.py).

   `__func__` (`StringData.func`): (11) in two functions, one using it twice, (12) beside a
   string literal with the same contents, which stays a string literal, (13) as an operand of
   `sizeof`, which does not use it, (14) GCC's `__FUNCTION__`, which CompCert does not declare,
   (22) in the initialiser of a block-scope static.

   Pragmas where CompCert's parser does not accept them, only as a block item or an external
   declaration (a known difference, compare_frontends.py): (23) before a sub-statement, (24)
   among the members of a structure, (25) after a label, (26) inside a declaration.

   `STDC FENV_ACCESS` (the AST's `fenvAccess` flags), which CompCert ignores, with a warning
   that is off by default (`Unknown_pragmas`), and the translator too: (27) `ON` at file scope,
   before floating-point arithmetic, comparisons, conversions, compound assignments and
   increments, (28) `ON` at the start of a block, `OFF` at the start of a nested one, (29)
   `DEFAULT`, (30) a K&R `float` parameter in the scope of `ON`, (31) constant operands in the
   scope, which the frontend does not fold; and what the frontend rejects (a known difference,
   compare_frontends.py): (32) `FENV_ACCESS` after a statement of a block, (33) a malformed
   switch, (34) `FENV_ROUND` other than to nearest.

   `for` clause 1 (`ForInit`). Elab keeps an expression clause in the loop and puts a
   declaration before it: (15) an expression clause, (16) a comma expression, (17) an
   expression statement before a `for` without a clause, which stays before it, (18) a
   declaration with an initialiser, (19) a declaration of two objects, one uninitialised, (20)
   a declaration whose initialiser is a compound literal, (21) nested loops of every kind.

   Declaration points (`Stmt.init` with no steps, lean-c-frontend #60), which Elab keeps as
   declarations without an initialiser and Unblock drops: (35) uninitialised scalars, an array
   and a structure among initialised ones, in nested blocks, (36) before the first `case` of a
   `switch` body, (37) jumped over by a `goto` and in a loop, (38) `for (int i; ...)`.

   `_Bool` initialised from a pointer constant in static data (`scalar (conv toBool p)`,
   lean-c-frontend #68), which `Initializers.transl_init` casts in the empty memory: (39) null
   and integer-valued pointers, 0 and 1, also as array elements, members and a block-scope
   static; (40) an address, an undefined cast for CompCert, (41) a string literal and an array,
   likewise, (42) an address in a `_Bool` bit-field, likewise, (43) an address in the dead arm
   of a constant conditional, which the frontend drops.

   Initialisers of automatic objects in initialiser-list order (lean-c-frontend #166), which
   Elab gives in layout order, each value evaluated at its own assignment
   (`Unblock.local_initializer`): (44) designators out of layout order, with values that name
   the object after the first step, which the frontend evaluates at their own steps
   (lean-c-frontend #233; before, into `__initv.N` temporaries that the translator put back),
   (45) such an initialiser in a `for` clause, (46)
   a volatile array initialised out of layout order. (47) String initialisers that a later
   designator expands (lean-c-frontend #187): Elab's elements are the raw code units as `int`
   constants, `255` for `"\xff"` in a `char`, where the frontend gives `-1`.

   (48) A name that shares a symbol with another through an `__asm__` label in a system header
   (`Program.sharedFunctions`, lean-c-frontend #184), which CompCert's parser rejects, and the
   translator too (`Program.checkSharedNames`). (49) Array parameters with constant bounds and
   `static` (`Param.outerBound`, lean-c-frontend #189), which Elab adjusts to pointers.

   The AST changes of lean-c-frontend f225a94: (50, 51) labels as values (#229) and (52) the
   static initialisation of a flexible array member (#214), which the translator rejects, and
   (53) empty braces for it; (54, 55, 75) static conditionals, whose condition the frontend
   keeps (#367); (56, 57) the truth and comparisons of addresses in static initialisers
   (#332) and (78 to 80) integers computed from addresses, which the frontend folds; (58 to
   60, 81) the `<math.h>` builtins with nodes (#230); (61 to 64) block-scope `extern`
   declarations of hidden identifiers and their linkage (#363); (65, 66) the types of
   references in a block-scope declaration's scope (#369); (67) `return` of a void expression
   (#231); (68) an `aligned` that lowers an object's alignment (#350); (69, 76) declarations
   in generic selections (#344) and (77) compound literals in `sizeof`, which are not
   evaluated; (70) a tag in an earlier array dimension (#347); (71) null pointer constants
   (#327); (72) `__builtin_types_compatible_p`; (73) a designator range; (74) initialiser
   values that read the object (#233); (82) empty braces. */

int g1;
int g2 = 2;

#if CASE == 1
#pragma section MYDATA ".mydata_i" ".mydata_u" far-data RW
#pragma use_section MYDATA x, y
int x;
int y = 3;
int z;
int f(void) { return x + y + z; }
#elif CASE == 2
#pragma lean_frontend_unknown with arguments
int x;
#pragma another_unknown
int f(void) { return x; }
#elif CASE == 3
#pragma section MYDATA ".mydata_i" ".mydata_u" far-data RW
int f(void)
{
#pragma use_section MYDATA x
  return g1;
}
int x = 1;
#elif CASE == 4
int f(int n)
{
  int s = 0;
#pragma unknown_in_body
  for (int i = 0; i < n; i++) s += i;
  _Pragma("another_unknown") s++;
#pragma GCC unroll 4
  while (n--) s += n;
  return s;
}
#elif CASE == 5
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-variable"
#pragma STDC FP_CONTRACT OFF
double f(double a, double b) { return a * b + 1.0; }
#pragma GCC diagnostic pop
#elif CASE == 6
#pragma reserve_register ebx
int f(int a) { return a + g1; }
#elif CASE == 7
#pragma section MYDATA ".mydata_i"
int x;
#elif CASE == 8
#pragma use_section NOSUCH x
int x;
#elif CASE == 9
#pragma scalar_storage_order big-endian
int x;
#elif CASE == 10
#pragma pack(1)
struct s { char c; int i; } x;
#elif CASE == 11
const char *f(void) { return __func__; }
int g(void) { return __func__[0] + __func__[1]; }
#elif CASE == 12
const char *f(void) { return __func__ + 0 == "f" ? "f" : __func__; }
const char *h(void) { return "h"; }
#elif CASE == 13
unsigned long f(void) { return sizeof __func__; }
#elif CASE == 14
const char *f(void) { return __FUNCTION__; }
#elif CASE == 15
int f(int n) { int s = 0, i; for (i = 0; i < n; i++) s += i; return s; }
#elif CASE == 16
int f(int n) { int s, i; for (s = 0, i = n; i > 0; i--) s += i; return s; }
#elif CASE == 17
int f(int n) { int s = 0, i; i = 0; for (; i < n; i++) s += i; return s; }
#elif CASE == 18
int f(int n) { int s = 0; for (int i = n; i > 0; i--) s += i; return s; }
#elif CASE == 19
int f(int n) { int s = 0; for (int i = 0, j; i < n; i++) { j = i * 2; s += j; } return s; }
#elif CASE == 20
struct pt { int x, y; };
int f(int n) { int s = 0; for (struct pt p = (struct pt){ 0, n }; p.x < p.y; p.x++) s += p.x; return s; }
#elif CASE == 21
int f(int n)
{
  int s = 0, i;
  for (i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      for (;;) { for (s++; s < 0;) ; break; }
  do for (i = 0; i < 2; i++) s--; while (s > 100);
  return s;
}
#elif CASE == 22
const char *f(void) { static const char *p = __func__; return p; }
const char *g(void) { static const char *q[2] = { "g", __func__ + 1 }; return q[1]; }
#elif CASE == 23
int f(int c)
{
  int s = 0;
  if (c)
#pragma unknown_before_substatement
    s = 1;
  return s;
}
#elif CASE == 24
struct s { int a;
#pragma unknown_among_members
  int b; };
struct s x;
#elif CASE == 25
int f(int c)
{
L:
#pragma unknown_after_label
  return c;
}
#elif CASE == 26
#pragma section MYDATA ".mydata_i" ".mydata_u" far-data RW
int a,
#pragma use_section MYDATA b
  b;
#elif CASE == 27
#pragma STDC FENV_ACCESS ON
double d1 = 0.1;
float f1;
int f(double x, int i)
{
  double y = x / 3.0 + i;
  f1 = y * x;
  y += f1;
  y++;
  return (y < x) + (int)y + (f1 != 0.5f);
}
#elif CASE == 28
double f(double x)
{
#pragma STDC FENV_ACCESS ON
  double y = x * x;
  {
#pragma STDC FENV_ACCESS OFF
    y = y + 1.0 / 3.0;
  }
  return y - x;
}
#elif CASE == 29
#pragma STDC FENV_ACCESS DEFAULT
double f(double x) { return x * 0.1; }
#elif CASE == 30
#pragma STDC FENV_ACCESS ON
double f(x) float x; { return x * 2; }
#elif CASE == 31
#pragma STDC FENV_ACCESS ON
double f(void) { double a = 1.0 / 3.0, b = 0.1 + 0.2; return a - b * (float)2.5; }
#elif CASE == 32
double f(double x)
{
  double y = x * 2;
#pragma STDC FENV_ACCESS ON
  return y / 3;
}
#elif CASE == 33
#pragma STDC FENV_ACCESS MAYBE
double f(double x) { return x / 3; }
#elif CASE == 34
#pragma STDC FENV_ROUND FE_UPWARD
double f(double x) { return x / 3; }
#elif CASE == 35
struct p { int x, y; };
int f(int n)
{
  int a; int b = n; struct p s; int arr[4];
  a = b;
  { double d; int e = a; d = e; s.x = (int)d; }
  s.y = 1; arr[0] = s.x + s.y;
  return arr[0] + a;
}
#elif CASE == 36
int f(int n)
{
  switch (n) {
    int w;
  case 1: w = 2; return w;
  default: return 0;
  }
}
#elif CASE == 37
int f(int n)
{
  int r = 0;
  goto L;
  {
    int x;
  L: x = n;
    r = x;
  }
  while (n-- > 0) { int t; t = n; r += t; }
  return r;
}
#elif CASE == 38
int f(int n) { int s = 0; for (int i; s < n; s++) { i = s; s += i; } return s; }
#elif CASE == 39
_Bool b0 = (int *)0, b1 = (char *)4, bs[3] = { (void *)0, (char *)8, 0 };
struct s { _Bool m; int k; } s = { (int *)12, 1 };
int f(void) { static _Bool c = (long *)16; return c + b0 + b1 + bs[1] + s.m; }
#elif CASE == 40
int a[10];
static _Bool b = &a[3];
_Bool *g(void) { return &b; }
#elif CASE == 41
int a[10];
_Bool b = "x", c = a;
#elif CASE == 42
int a[2];
struct s { _Bool f : 1; int g; } s = { &a[1], 1 };
#elif CASE == 43
int a[2];
_Bool b = 1 ? (int *)0 : &a[0];
#elif CASE == 44
int f(int);
int g(void)
{
  int a[2] = { [1] = (a[0] = 9, 2), [0] = 1 };
  int b[3] = { [1] = 1, [0] = (b[1] = 9, 2), [2] = f(b[0]) };
  struct { int x, y; } s = { .y = f(1), .x = (s.y, f(2)) };
  return a[0] + b[1] + s.x;
}
#elif CASE == 45
int g(void)
{
  int r = 0;
  for (int c[2] = { [1] = 3, [0] = c[1] }, i = 0; i < 2; i++) r += c[i];
  return r;
}
#elif CASE == 46
int g(void) { volatile int v[3] = { [2] = 1, [0] = 2 }; return v[0] + v[2]; }
#elif CASE == 47
struct S { char a[4]; };
struct T { signed char a[3]; };
struct U { unsigned char a[4]; };
struct W { int a[3]; };
int g(void)
{
  struct S s = { .a = "\xff" "BC", .a[2] = 'x' };
  struct T t = { .a = "\x80\x7f", .a[1] = 1 };
  struct U u = { .a = "\x80\xfe", .a[2] = 1 };
  struct W w = { .a = L"\xffffffff" L"A", .a[1] = L'B' };
  return s.a[0] + t.a[0] + u.a[0] + w.a[0];
}
#elif CASE == 48
# 1 "/usr/include/source-facts-48.h" 1 3 4
extern int h(void) __asm__("f");
# 1000 "cases.c" 2
int f(void) { return 1; }
int g(void) { return h(); }
#elif CASE == 49
int g(int a[static 3], const int b[4], int n, int c[const 2][3]) { return a[0] + b[1] + c[1][2] + n; }
#elif CASE == 50
int f(int i) { static void *t[] = { &&a, &&b }; goto *t[i]; a: return 1; b: return 2; }
#elif CASE == 51
void *g(void) { l: return &&l; }
#elif CASE == 52
struct s { int n; int a[]; };
struct s x = { 2, { 1, 2 } };
int g(void) { return x.a[1]; }
#elif CASE == 53
struct s { int n; int a[]; };
struct s x = { 2, {} };
int g(void) { return x.n; }
#elif CASE == 54
int x, y;
int *p = &x ? &y : 0;
#elif CASE == 55
int y;
int *p = 1 ? &y : 0, *q = 0 ? &y : 0;
#elif CASE == 56
int a;
int x = (&a == 0), z = (&a != 0);
#elif CASE == 57
int a[2];
int b = !a, c = a && 1, d = (_Bool)a + 1;
#elif CASE == 58
float g(float x) { return __builtin_fabsf(x); }
#elif CASE == 59
double g(double x) { return __builtin_floor(x) + __builtin_ceil(x); }
#elif CASE == 60
double g(double x, double y) { return __builtin_copysign(x, y); }
#elif CASE == 61
int x = 5;
int f(void) { int x = 3; { extern int x; return x; } }
#elif CASE == 62
static int x = 5;
int f(void) { int x = 3; { extern int x; return x; } }
#elif CASE == 63
int f(void) { static int x; extern int x; return x; }
#elif CASE == 64
static int x = 1;
extern int x;
int f(void) { return x; }
#elif CASE == 65
int g();
int f(void) { { extern int g(int); g(1); } return g(2); }
int g(int a) { return a; }
#elif CASE == 66
extern int a[];
int f(void) { { extern int a[4]; return sizeof a; } }
int a[4];
#elif CASE == 67
void g(void);
void f(void) { return g(); }
#elif CASE == 68
long a __attribute__((aligned(4)));
long *f(void) { return &a; }
#elif CASE == 69
enum { N = 1 };
int f(void) { (void)_Generic(0, int: 0, default: sizeof(enum { N = 2 })); return N; }
#elif CASE == 70
int f(void) { return sizeof(char[sizeof(enum { N = 2 })][N]); }
#elif CASE == 71
int f(int (*p)(void), int c) { int (*q)(void) = c ? p : 0; return ((void *)0 == p) + (p == 0) + (q != (void *)0); }
#elif CASE == 72
int f(void) { return __builtin_types_compatible_p(const int[3], int[3]); }
#elif CASE == 73
int f(int x) { int a[4] = { [0 ... 3] = x }; return a[2]; }
#elif CASE == 74
int f(void) { int a[2] = { 1, a[0] }; int b[3] = { [0] = 1, [2] = (b[1] = 9, 2) }; return a[1] + b[1]; }
#elif CASE == 75
int f(void);
int (*p)(void) = &f ? f : 0;
#elif CASE == 76
int f(void) { return _Generic(0, int: 1, default: ((int[2]){1, 2})[0]); }
#elif CASE == 77
int f(void) { return sizeof((int[3]){1, 2, 3}); }
#elif CASE == 78
int x;
long a = (long)&x + 3;
#elif CASE == 79
int a[4];
long d = (unsigned long)&a[3] - (unsigned long)a;
#elif CASE == 80
int x;
int *p = (int *)((unsigned long)&x + 4);
#elif CASE == 81
float g(float x) { return __builtin_fabsf(x) + __builtin_fabs(x); }
#elif CASE == 82
int a[2] = {};
#endif
