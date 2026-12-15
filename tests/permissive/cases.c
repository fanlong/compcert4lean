/* Programs that the Lean C frontend accepts only under -fpermissive (which the driver always
   sets), compared with the OCaml frontend by tests/permissive/run.py, which holds the expected
   verdict of each case, or one at a time:

     python3 scripts/compare_frontends.py tests/permissive/cases.c --flag=-DCASE=N

   A pointer converted to an integer without a cast, which the frontend's AST makes an explicit
   pointerToInt conversion: (1) assignment to an int, (2) to a long, (3) initialisation of a
   local int, (4) of a local long, (5) return from a function returning int, (6) returning
   long, (7) an argument to an int parameter, (8) to a long parameter, (9) a static int array
   initialised with a null pointer constant, NULL as ((void *) 0), (10) a static long
   initialised with a null pointer constant, (11) a compound assignment, (12) a function
   pointer to a long.

   An escape sequence out of range for its code unit, which keeps its low bits: (13) a plain
   character constant '\x1234', (14) octal '\777' and '\400', (15) the in-range boundaries
   '\xff' and '\377', (16) u'\x12345' and U'\x123456789', (17) L'\x123456789', (18) a string
   literal "\x1234\777", (19) u"\x12345" and U"\x123456789", (20) a multi-character constant
   with an out-of-range escape '\x1234\x5678'. CompCert rejects 18 to 20, as GCC warns.

   Not an escape, and a known difference (compare_frontends.py): (21) a UTF-8 character of more
   than one byte in a plain character constant, 'é', and in a u constant outside the BMP,
   u'🍌'. CompCert takes the character's code point; the frontend, as GCC, takes a plain
   constant as a multi-character constant of its bytes and a u constant as its last UTF-16
   unit.

   An integer += a pointer, a constraint violation (C11 6.5.16.2p1) that GCC and CompCert
   accept with the pointer-to-integer warning, and the frontend under -fpermissive
   (lean-c-frontend #91): (11) a long += an int pointer, (22) an int += a char pointer, (23) a
   char += a pointer to a structure, (24) an unsigned long += a pointer, its value used,
   (25) a _Bool += a pointer, (26) an int += a pointer to a pointer through a structure member,
   in a loop. Both reject (27) an integer -= a pointer. */

#define NULL ((void *) 0)

int obj;
int *p = &obj;
long lg;
int ig;

#if CASE == 1
void f(void) { ig = p; }
#elif CASE == 2
void f(void) { lg = p; }
#elif CASE == 3
int f(void) { int x = p; return x; }
#elif CASE == 4
long f(void) { long x = p; return x; }
#elif CASE == 5
int f(int *q) { return q; }
#elif CASE == 6
long f(int *q) { return q; }
#elif CASE == 7
int g(int);
int f(void) { return g(p); }
#elif CASE == 8
long g(long);
long f(void) { return g(p); }
#elif CASE == 9
int t[2] = { NULL, NULL };
#elif CASE == 10
long u = NULL;
#elif CASE == 11
void f(void) { lg += p; }
#elif CASE == 12
void h(void);
void f(void) { lg = h; }
#elif CASE == 13
char c = '\x1234';
unsigned char uc = '\x1234';
int f(void) { return '\x1234'; }
#elif CASE == 14
char c = '\777';
unsigned char uc = '\400';
int f(void) { return '\777' + '\400'; }
#elif CASE == 15
char c = '\xff';
unsigned char uc = '\377';
int f(void) { return '\xff' + '\377'; }
#elif CASE == 16
unsigned short s = u'\x12345';
unsigned int i = U'\x123456789';
#elif CASE == 17
int w = L'\x123456789';
#elif CASE == 18
char s[] = "\x1234\777";
#elif CASE == 19
unsigned short s[] = u"\x12345";
unsigned int t[] = U"\x123456789";
#elif CASE == 20
int m = '\x1234\x5678';
#elif CASE == 21
unsigned char e = 'é';
unsigned short b = u'🍌';
#elif CASE == 22
char *cp;
void f(void) { ig += cp; }
#elif CASE == 23
struct s { int a[3]; } *sp;
char f(void) { char c = 1; c += sp; return c; }
#elif CASE == 24
unsigned long f(unsigned long u) { return u += p; }
#elif CASE == 25
_Bool f(_Bool b) { b += p; return b; }
#elif CASE == 26
struct t { int n; int **q; };
int f(struct t *x) { for (int i = 0; i < 3; i++) x->n += x->q; return x->n; }
#elif CASE == 27
void f(void) { lg -= p; }
#endif
