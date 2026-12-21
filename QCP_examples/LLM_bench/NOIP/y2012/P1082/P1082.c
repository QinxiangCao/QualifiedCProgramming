/*@ Extern
      (Zgcd : Z -> Z -> Z)
      (LeastPositiveInverse : Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1082.congruence_equation_lib */

int modular_product(int value, int multiplier, int modulus)
/*@ Require
      1 <= modulus && modulus <= INT_MAX &&
      0 <= value && value < modulus &&
      0 <= multiplier && multiplier <= INT_MAX
    Ensure
      0 <= __return && __return < modulus &&
      __return == (value * multiplier) % modulus
 */
{
    return (int)(((long long)value * multiplier) % modulus);
}

int modular_inverse(int a, int b)
/*@ Require
      2 <= a && a <= 2000000000 &&
      2 <= b && b <= 2000000000 && Zgcd(a, b) == 1
    Ensure LeastPositiveInverse(a, b, __return)
 */
{
    int r0 = a;
    int r1 = b;
    int x0 = 1;
    int x1 = 0;
    /*@ Inv Assert
          a == a@pre && b == b@pre &&
          2 <= a && a <= 2000000000 &&
          2 <= b && b <= 2000000000 &&
          0 < r0 && r0 <= 2000000000 &&
          0 <= r1 && r1 <= 2000000000 &&
          Zgcd(r0, r1) == 1 &&
          0 <= x0 && x0 < b && 0 <= x1 && x1 < b &&
          (a * x0) % b == r0 % b &&
          (a * x1) % b == r1 % b
     */
    while (r1 > 0) {
        int q = r0 / r1;
        int next_r = r0 % r1;
        int term = modular_product(x1, q, b);
        int next_x = (int)(((long long)x0 - term + b) % b);
        r0 = r1;
        r1 = next_r;
        x0 = x1;
        x1 = next_x;
    }
    return x0;
}
