/* A small program for the CI smoke test of both Lean pipelines: integer and
   floating-point register pressure across calls, loops, an indirect call
   and a switch. */

static long mix(long a, long b, long c, long d, long e, long f, long g, long h) {
  long x = a * b + c * d - e * f + g * h;
  long y = (a + h) * (b + g) - (c + f) * (d + e);
  return x ^ y;
}

static double poly(double x, double y) {
  double p = ((3.0 * x + 2.0) * x + 1.0) * x;
  double q = ((y - 1.5) * y + 0.25) * y;
  return p * q + p / (q + 7.0);
}

static double cube(double x) { return x * x * x; }

static double trapezoid(double (*f)(double), double low, double high, int n) {
  double step = (high - low) / n, x = low, sum = 0;
  for (int i = n; i > 0; i--, x += step) sum += f(x);
  return sum * step;
}

static int classify(int k) {
  switch (k & 15) {
  case 0: return 3; case 1: return 5; case 2: return 7; case 3: return 11;
  case 4: return 13; case 5: return 17; case 6: return 19; case 7: return 23;
  case 8: return 29; case 9: return 31; default: return 1;
  }
}

int main(void) {
  int a[16];
  long total = 0;
  double acc = 0.0;
  for (int i = 0; i < 16; i++) a[i] = classify(i * 7 + 3);
  for (int i = 0; i < 16; i++) {
    total += mix(a[i], i, a[(i + 1) & 15], i * i, a[(i + 5) & 15], 3, i - 8, a[15 - i]);
    acc += poly(i * 0.5, a[i] * 0.25);
  }
  acc += trapezoid(cube, 0.0, 2.0, 1000);
  return (int)((total & 0x7f) + ((long)acc & 0x7f)) & 0xff;
}
