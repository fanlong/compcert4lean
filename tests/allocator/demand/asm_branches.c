/* Each arm passes asmFits, but together the clobbers cover every integer register.
   A reload placed before the branch must not be reused by both statements. */
void f(int p) {
  if (p == 0)
    __asm__ volatile("nop" : : "r"(p) : "rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13","r14","r15");
  else
    __asm__ volatile("nop" : : "r"(p) : "rax","rbx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13","r14","r15");
}
