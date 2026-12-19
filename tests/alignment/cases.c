/* Alignment specifiers on declarations of objects (`_Alignas` and GCC's `aligned`), through
   both frontends. CompCert's Elab makes each an `_Alignas` attribute of the declared type and
   combines a declaration's type with the earlier declarations', so that a reference has the
   alignment of the declaration in scope, and C2C gives the definition the type of the
   declaration it keeps (`cleanupGlobals`). The translator reads both from the frontend's
   declarations (lean-c-frontend #111, `DeclLoc.alignas`, `DeclLoc.gnuAligned`) and their
   scopes (#117, `DeclLoc.scopeStart`, `DeclLoc.scopeEnd`): the declaration in scope is the
   innermost block-scope one whose scope contains the reference, else the last file-scope one,
   and its alignment the largest that it or an earlier declaration, at any scope, gives.
   A member's own specifiers (#117, `Member.alignas`, `Member.gnuAligned`) are likewise
   attributes of its type in Elab. `run.py` checks the expected verdicts.

   (1) a use before the declaration that gives the alignment, and one after; (2) `_Alignas` on
   an `extern` declaration, then the definition without; (3) `aligned` on an `extern`
   declaration, uses before and after the definition; (4) `_Alignas(8)` on one declaration,
   `_Alignas(8) _Alignas(16)` on the next; (5) `aligned` on a function, which C2C does not
   record; (6) block-scope objects: automatic, `static` and `extern`; (7) a block-scope
   `extern` before the aligned definition, a use after it; (8) `_Alignas(0)`, and
   `_Alignas(type)`; (9) an aligned typedef, and `aligned` on a redeclaration; (10) an aligned
   block-scope `extern`, then the file-scope definition and a use; (11) an aligned definition,
   then a block-scope `extern` without; (12) block-scope `extern`s before and after the
   aligned definition; (13) `aligned` on the definition, a use before it; (14) `_Alignas(8)`
   and `aligned(16)` on the definition, a use before it; (15) a `static` object, `aligned` on
   its second tentative definition; (16) an aligned block-scope `extern` in one function, a
   plain one in the next; (17) `aligned(1)`, below the natural alignment; (18) a definition,
   then an `extern` declaration with a larger `aligned`: the definition keeps its own; (19)
   `aligned(1)` on an automatic object; (20) `aligned(4)` on a `double`; (21) a plain
   tentative definition, then an aligned one; (22) two tentative definitions with different
   `aligned`; (23) an initialised definition, then an aligned `extern` declaration; (24) an
   aligned tentative definition, then a plain one; (25) an aligned tentative definition, a
   use, then the initialised definition with a larger alignment; (26) a file-scope definition,
   then an aligned block-scope `extern` and a use in its block; (27) a `static` object, then
   an aligned `extern` declaration, which is static; (28) a definition, an aligned block-scope
   `extern` in one function, a plain one in the next; (29) a definition, then an aligned
   block-scope `extern` in an inner block and a use after that block; (30) an aligned
   block-scope `extern`, then a plain file-scope redeclaration and a use; (31) uses in and
   after the branches and blocks of aligned and plain block-scope `extern`s, and a local that
   hides one. (32) `aligned(4)` on an `int` member, its natural alignment; (33) `_Alignas(8)`
   on a member; (34) `aligned(1)` on a `double` member, which CompCert lowers and GCC does
   not: rejected; (35) `aligned(16)` on a `char` member, and two `aligned` on one member. */
#if CASE == 1
extern int x;
int *g(void) { return &x; }
_Alignas(16) int x;
int *h(void) { return &x; }
#elif CASE == 2
_Alignas(16) extern int y;
int y = 1;
int *k(void) { return &y; }
#elif CASE == 3
extern int z __attribute__((aligned(16)));
int *g(void) { return &z; }
int z;
int *h(void) { return &z; }
#elif CASE == 4
extern _Alignas(8) int w;
_Alignas(8) _Alignas(16) int w;
int *g(void) { return &w; }
#elif CASE == 5
void fn(void) __attribute__((aligned(32)));
void fn(void) {}
void (*p)(void) = fn;
#elif CASE == 6
int f(void) {
  _Alignas(32) int a = 1;
  int b __attribute__((aligned(16))) = 2;
  static _Alignas(64) char c[3];
  extern int e __attribute__((aligned(8)));
  return a + b + c[0] + e;
}
#elif CASE == 7
int f(void) { extern int q; return q; }
_Alignas(16) int q;
int g(void) { return q; }
#elif CASE == 8
_Alignas(0) int v;
_Alignas(int) char u;
int *g(void) { return &v; }
#elif CASE == 9
typedef int T __attribute__((aligned(16)));
T t;
extern T t2;
int t2 __attribute__((aligned(32)));
int *g(void) { return &t2; }
#elif CASE == 10
int f(void) { extern _Alignas(16) int q; return q; }
int q;
int g(void) { return q; }
#elif CASE == 11
_Alignas(16) int q;
int f(void) { extern int q; return q; }
#elif CASE == 12
int f(void) { extern int q; return q; }
_Alignas(16) int q;
int h(void) { extern int q; return q; }
#elif CASE == 13
extern int z;
int *g(void) { return &z; }
int z __attribute__((aligned(16)));
int *h(void) { return &z; }
#elif CASE == 14
extern int z;
int *g(void) { return &z; }
_Alignas(8) int z __attribute__((aligned(16)));
int *h(void) { return &z; }
#elif CASE == 15
static int s;
int *g(void) { return &s; }
static int s __attribute__((aligned(32)));
int *h(void) { return &s; }
#elif CASE == 16
int f(void) { extern int q __attribute__((aligned(16))); return q; }
int g(void) { extern int q; return q; }
int q;
#elif CASE == 17
int v __attribute__((aligned(1)));
int *g(void) { return &v; }
#elif CASE == 18
int v __attribute__((aligned(2)));
extern int v __attribute__((aligned(16)));
int *g(void) { return &v; }
#elif CASE == 19
int f(void) { int v __attribute__((aligned(1))) = 0; return v; }
#elif CASE == 20
double v __attribute__((aligned(4)));
double *g(void) { return &v; }
#elif CASE == 21
int v;
_Alignas(16) int v;
int *g(void) { return &v; }
#elif CASE == 22
int v __attribute__((aligned(2)));
int v __attribute__((aligned(16)));
int *g(void) { return &v; }
#elif CASE == 23
int v = 1;
extern int v __attribute__((aligned(16)));
int *g(void) { return &v; }
#elif CASE == 24
_Alignas(16) int v;
int v;
int *g(void) { return &v; }
#elif CASE == 25
int v __attribute__((aligned(8)));
int *g(void) { return &v; }
int v __attribute__((aligned(16))) = 3;
int *h(void) { return &v; }
#elif CASE == 26
int q;
int f(void) { extern _Alignas(16) int q; return q; }
int g(void) { return q; }
#elif CASE == 27
static int s;
extern int s __attribute__((aligned(16)));
int *g(void) { return &s; }
#elif CASE == 28
int q;
int f(void) { extern int q __attribute__((aligned(16))); return q; }
int g(void) { extern int q; return q; }
#elif CASE == 29
int q;
int f(void) { { extern _Alignas(16) int q; q = 1; } return q; }
#elif CASE == 30
int q;
int f(void) { extern _Alignas(16) int q; return q; }
int q;
int g(void) { return q; }
#elif CASE == 31
int q;
int f(void) { if (q) { extern _Alignas(16) int q; return q; } else return q; }
int g(void) { int r = 0; { extern int q; r = q; } { int q = 2; r += q; } return r + q; }
#elif CASE == 32
struct s { char c; int x __attribute__((aligned(4))); } s;
#elif CASE == 33
struct s { char c; _Alignas(8) int x; } s;
#elif CASE == 34
struct s { char c; double d __attribute__((aligned(1))); } s;
#elif CASE == 35
struct s { char c; char d __attribute__((aligned(16))); int e __attribute__((aligned(2), aligned(8))); } s;
int f(void) { return sizeof(struct s) + _Alignof(struct s); }
#endif
