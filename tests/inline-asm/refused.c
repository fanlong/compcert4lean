/* Inline assembly the Lean printer refuses (`--printer=lean`, `-finline-asm`), one case per
   value of CASE; tests/inline-asm/run.py compiles each and checks the diagnostic. The OCaml
   printer accepts all of them (it prints the template as text for `as`). */

#if CASE == 1 /* An instruction neither Kraken nor the library's opaque table has. */
void cache_flush(char *p) { asm volatile("clflush %0" : : "m"(*p) : "memory"); }
#elif CASE == 2 /* rdtscp needs the CPU feature rdtscp, which CompCert's target does not enable. */
unsigned timestamp_p(void)
{
  unsigned lo;
  asm volatile("rdtscp\n\tmovl %%eax, %0" : "=r"(lo) : : "rax", "rcx", "rdx");
  return lo;
}
#elif CASE == 3 /* Reads the carry flag, which the block has not set: the flags are no input. */
int carry_in(void)
{
  int r;
  asm("movl $0, %0\n\tadcl $0, %0" : "=r"(r));
  return r;
}
#elif CASE == 4 /* Reads the flags after an instruction that leaves them undefined. */
int after_undefined(int a, int b)
{
  int r;
  asm("movl %1, %0\n\timull %2, %0\n\tsete %%al\n\tmovzbl %%al, %0" : "=r"(r) : "r"(a), "r"(b) : "rax");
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
