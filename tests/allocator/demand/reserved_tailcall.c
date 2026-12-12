/* Regression (O2): reserved registers fixed around the indirect tail call used to count
   against the pool, giving the callee-address reload degree 13 with capacity 9. */
#pragma reserve_register "rbx"
#pragma reserve_register "rbp"
#pragma reserve_register "r12"
#pragma reserve_register "r13"
#pragma reserve_register "r14"
#pragma reserve_register "r15"
extern void h(void);
int g(int (*fp)(int,int,int,int,int,int), int a, int b, int c, int d, int e, int f) {
  h();
  return fp(a, b, c, d, e, f);
}
