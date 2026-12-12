int f(int a0,int a1,int a2,int a3,int a4,int a5){int r; __asm__("" : "=r"(r) : "r"(a0),"r"(a1),"r"(a2),"r"(a3),"r"(a4),"r"(a5) : "rax","rbx","rcx","rdx","rsi","rdi","r8","r9"); return r;}
