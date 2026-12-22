/* GNU C that CompCert rejects, or reads differently, and that the Lean C frontend's profile
   classes asm-label, register-variable, nonscalar-cast and bit-field-type reject
   (lean-c-frontend #102); `tests/inline-asm/rejected.c` has the asm labels on declarations.
   `run.py` compares each CASE through both frontends against its expected verdict.

   (1) a global register variable; (2) an asm label on a block-scope static object;
   (3) a cast of a structure to its own type, (4) through a qualified typedef, (5) of a union,
   (6) GCC's cast to a union from a member's type; bit-field values whose GCC type is not the
   declared one, as CompCert gives them: (7) sizeof of a comma expression's value,
   (8) _Generic, (9) __typeof__, (10) __alignof__, (11) an 8-bit field (GCC's unsigned char),
   (12) sizeof of an assignment's value, (13) __auto_type; and what the classes accept, which
   both frontends read alike: (14) sizeof of the promoted value, (15) sizeof of a field as wide
   as its type, (16) arithmetic on a bit-field's value, (17) sizeof of the field's type,
   arithmetic on the value of (18, 19) a comma expression and (20, 21) an assignment.

     python3 tests/reject-classes/run.py [--verbose] */
struct S { int a; unsigned f : 3; int g : 5; unsigned h : 8; int w : 32; } s;
union U { int i; float x; } u;
typedef const struct S CS;
int r;
#if CASE == 1
register long g __asm__("r12");
#endif
void f(void) {
#if CASE == 2
  static int lx __asm__("ly");
  r = lx;
#elif CASE == 3
  s = (struct S)s;
#elif CASE == 4
  s = (CS)s;
#elif CASE == 5
  u = (union U)u;
#elif CASE == 6
  u = (union U)1;
#elif CASE == 7
  r = sizeof((0, s.f));
#elif CASE == 8
  r = _Generic(s.g, int: 1, default: 0);
#elif CASE == 9
  __typeof__((0, s.f)) v = 1;
  r = sizeof v;
#elif CASE == 10
  r = __alignof__((0, s.f));
#elif CASE == 11
  r = sizeof((0, s.h));
#elif CASE == 12
  r = sizeof(s.f = 1);
#elif CASE == 13
  __auto_type v = (0, s.f);
  r = v;
#elif CASE == 14
  r = sizeof(s.g + 0);
#elif CASE == 15
  r = sizeof((0, s.w));
#elif CASE == 16
  r = s.f * 2 + s.g - s.h;
#elif CASE == 17
  r = sizeof(s.a) + sizeof(s);
#elif CASE == 18
  r = (0, s.f) - 4;
#elif CASE == 19
  r = (0, s.h) - 4 > 0;
#elif CASE == 20
  r = (s.h = 3) - 4 > 0;
#elif CASE == 21
  r = (s.w = 3) - 4 > 0;
#endif
}
