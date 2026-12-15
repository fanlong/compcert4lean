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
   a declaration whose initialiser is a compound literal, (21) nested loops of every kind. */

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
#endif
