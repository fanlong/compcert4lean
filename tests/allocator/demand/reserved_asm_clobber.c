/* Regression: the reserved clobber rbx used to count against the 9-register pool, so the
   spill step picked an unspillable asm operand (degree 9, capacity 9). */
#pragma reserve_register "rbx"
#pragma reserve_register "rbp"
#pragma reserve_register "r12"
#pragma reserve_register "r13"
#pragma reserve_register "r14"
#pragma reserve_register "r15"
extern void h(void);
int f(int a0,int a1,int a2,int a3,int a4,int a5,int a6,int a7,int a8){int r; h(); __asm__("" : "=r"(r) : "r"(a0),"r"(a1),"r"(a2),"r"(a3),"r"(a4),"r"(a5),"r"(a6),"r"(a7),"r"(a8) : "rbx"); return r;}
