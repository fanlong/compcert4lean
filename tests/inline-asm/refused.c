/* Inline assembly the Lean printer refuses (`--printer=lean`, `-finline-asm`), one case per
   value of CASE; tests/inline-asm/run.py compiles each and checks the diagnostic. The OCaml
   printer accepts all of them (it prints the template as text for `as`). */

#if CASE == 1 /* An instruction Kraken does not have (lean-verified-asm docs/KRAKEN.md, IA1). */
void spin(void) { asm volatile("pause"); }
#elif CASE == 2
void load_fence(void) { asm volatile("lfence" : : : "memory"); }
#elif CASE == 3
unsigned timestamp(void)
{
  unsigned lo;
  asm volatile("rdtsc\n\tmovl %%eax, %0" : "=r"(lo) : : "rax", "rdx");
  return lo;
}
#elif CASE == 4 /* Writes the flags without "cc". */
int add(int a, int b)
{
  int r;
  asm("movl %1, %0\n\taddl %2, %0" : "=r"(r) : "r"(a), "r"(b));
  return r;
}
#elif CASE == 5 /* Stores without "memory" (a memory output needs it too). */
void add_to(int *p, int b) { asm("addl %1, %0" : "=m"(*p) : "r"(b) : "cc"); }
#elif CASE == 6 /* Writes an input register. */
void swap_in_place(unsigned x) { asm volatile("bswap %0" : : "r"(x)); }
#elif CASE == 7 /* Labels. */
void loop(void) { asm volatile("1: nop\n\tjmp 1b"); }
#elif CASE == 8 /* Directives. */
void raw_byte(void) { asm volatile(".byte 0x90"); }
#elif CASE == 9 /* Writes the stack pointer. */
void push_pop(long x) { asm volatile("pushq %0\n\tpopq %0" : : "r"(x) : "memory"); }
#endif
