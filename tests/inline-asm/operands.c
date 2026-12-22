/* Operand forms of extended inline assembly (`-finline-asm`), for the Csyntax equality of the
   Lean frontend with CompCert's (`ExtendedAsm`, `C2C.convertAsm`):

     python3 scripts/compare_frontends.py tests/inline-asm/operands.c --flag=-finline-asm

   Compile only. */

struct point { int x, y; };
static struct point origin;
int table[8];
volatile int status;

void basic(void)
{
  asm("nop");
  asm volatile("nop %% literal" : : );
  asm("" : : : "memory");
}

int registers(char c, short s, unsigned u, long l, double d, float f, int *p)
{
  int r;
  asm("op %0, %1, %2, %3, %4, %5, %6, %7" : "=r"(r) : "r"(c), "r"(s), "r"(u), "r"(l),
      "r"(d), "r"(f), "r"(p));
  return r;
}

long long wide(long long a)
{
  long long r;
  asm("op %0, %1" : "=r"(r) : "rm"(a) : "cc");
  return r;
}

void memory(int *p, struct point *q, int i)
{
  asm("op %0" : "=m"(*p));
  asm("op %0, %1" : "=m"(q->y) : "m"(*q));
  asm("op %0, %1, %2" : : "m"(table[3]), "m"(origin.x), "m"(p[i]));
  asm("op %0" : : "m"(status) : "memory");
}

int constants(void)
{
  int r;
  asm("op $%1, $%2, $%3, %0" : "=r"(r) : "i"(sizeof(struct point) + 2), "n"(-1),
      "i"((unsigned)-1));
  asm("op $%1, %0" : "=r"(r) : "i"(0xffffffffffffffffUL));
  return r;
}

int named(int a, int b)
{
  int r;
  asm("op %[res], %[lhs], %2, %[k]" : [res] "=r"(r) : [lhs] "r"(a), "r"(b), [k] "i"(7));
  return r;
}

volatile int vout;

void qualified(void)
{
  asm("op %0" : "=r"(vout));
  asm("op %0" : "=r"(status) : : "eax", "rbx", "r10", "xmm3", "cc");
}

double floats(double x, float y)
{
  double r;
  asm("op %1, %2, %0" : "=r"(r) : "r"(x), "r"(y) : "xmm0");
  return r;
}
