/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1075.prime_factorization_lib */
/*@ Extern
      (prime : Z -> Prop)
      (HasFactorBetween : Z -> Z -> Z -> Prop)
      (LargerPrimeFactor : Z -> Z -> Prop)
 */

int largest_prime_factor(int n)
/*@ Require
      1 <= n && n <= 2000000000 &&
      (exists p q, prime(p) && prime(q) && p < q && n == p * q) && emp
    Ensure
      LargerPrimeFactor(n, __return) && emp
 */
{
    int d = 2;
    /*@ Inv Assert
        n == n@pre && 1 <= n && n <= 2000000000 &&
        2 <= d && d <= n &&
        (exists p q, prime(p) && prime(q) && p < q &&
                     n == p * q && d <= p) &&
        (! HasFactorBetween(n, 2, d))
     */
    while (n % d != 0) {
        d = d + 1;
    }
    return n / d;
}
