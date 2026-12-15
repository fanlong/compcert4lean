/* Inlining a direct call whose signature differs from the callee's produces
   ill-typed RTL at -O2 (moves between registers of different types).
   Pinned upstream ccomp -O2 rejects it: "bad definition/use of variable". */
static double g(double x) { return x * 2.0; }
int h(void) { return ((int (*)(int))g)(3); }
