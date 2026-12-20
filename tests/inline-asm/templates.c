/* Inline assembly the Lean printer accepts (`--printer=lean`, `-finline-asm`).

   CompCert's extended asm has at most one output, of kind "=r" or "=m", and inputs of kind
   "r", "m", "i" or "n"; a memory operand reaches the template as `0(%reg)`, a constant as its
   decimal value. Each template below parses into checked instructions, and its writes are
   within its output and declared clobbers. tests/inline-asm/run.py compiles this file through
   the OCaml and the Lean printer and compares the objects. Compile only: no register may be
   assumed free of the operands. */

static int counter = 1;

/* The compiler barrier and single instructions. */
void barrier(void) { asm volatile("" : : : "memory"); }
void spin(void) { asm volatile("nop"); }
void spin2(void) { asm volatile("nop\n\tnop ; nop  # three no-ops"); }
void full_fence(void) { asm volatile("mfence" : : : "memory"); }

/* Instructions Kraken does not model, which the library emits as their SDM bytes (`.byte` in
   its printing; the object bytes are those `as` assembles). */
void pause_spin(void) { asm volatile("pause"); }
void load_fence(void) { asm volatile("lfence" : : : "memory"); }
void store_fence(void) { asm volatile("sfence" : : : "memory"); }

unsigned timestamp(void)
{
  unsigned lo;
  asm volatile("rdtsc\n\tmovl %%eax, %0" : "=r"(lo) : : "rax", "rdx");
  return lo;
}

unsigned cpu_vendor(void)
{
  unsigned b;
  asm volatile("xorl %%eax, %%eax\n\tcpuid\n\tmovl %%ebx, %0" : "=r"(b) : : "rax", "rbx", "rcx", "rdx");
  return b;
}

/* bswap, 32 and 64 bits (a pointer or long operand is a 64-bit register). */
unsigned bswap32(unsigned x)
{
  unsigned r;
  asm("movl %1, %0\n\tbswap %0" : "=r"(r) : "r"(x));
  return r;
}

unsigned long bswap64(unsigned long x)
{
  unsigned long r;
  asm("movq %1, %0; bswapq %0" : "=r"(r) : "r"(x));
  return r;
}

/* Arithmetic, which writes the flags: "cc". */
int add(int a, int b)
{
  int r;
  asm("movl %1, %0\n\taddl %2, %0" : "=r"(r) : "r"(a), "r"(b) : "cc");
  return r;
}

/* The same without "cc": as in GCC, the flags are implicitly clobbered, CompCert keeping no
   flags live across an asm statement. */
int add_implicit_cc(int a, int b)
{
  int r;
  asm("movl %1, %0\n\taddl %2, %0" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

/* A block may read a flag it has set itself: the carry of `addl`, by `adcl` (`movl` keeps it). */
int carry_of_add(int a, int b)
{
  int r;
  asm("movl %1, %0\n\taddl %2, %0\n\tmovl $0, %0\n\tadcl $0, %0" : "=r"(r) : "r"(a), "r"(b));
  return r;
}

/* A memory output: `addl %1, 0(%0)`, which stores, so "memory". */
void add_to(int *p, int b)
{
  asm("addl %1, %0" : "=m"(*p) : "r"(b) : "cc", "memory");
}

/* A constant operand. */
int forty_two(void)
{
  int r;
  asm("movl $%1, %0" : "=r"(r) : "i"(40 + 2));
  return r;
}

/* xchg with memory, and `lock; cmpxchg` (the prefix in its own statement). */
int exchange(int *p, int v)
{
  int old;
  asm volatile("movl %2, %0\n\txchgl %0, %1" : "=r"(old) : "m"(*p), "r"(v) : "memory");
  return old;
}

int compare_and_swap(int *p, int expected, int desired)
{
  int prev;
  asm volatile("movl %3, %%eax\n\tlock; cmpxchgl %2, %1\n\tmovl %%eax, %0"
               : "=r"(prev) : "m"(*p), "r"(desired), "r"(expected)
               : "rax", "cc", "memory");
  return prev;
}

/* A symbol in the template. */
int load_counter(void)
{
  int r;
  asm("movl counter(%%rip), %0" : "=r"(r));
  return r + counter;
}

/* Float registers. */
double square_root(double x)
{
  double r;
  asm("sqrtsd %1, %0" : "=r"(r) : "r"(x));
  return r;
}
