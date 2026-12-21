#include "../../../../QCP_demos_LLM/simple_arith/gcd.c"

/* Implement the contract declared by gcd.c in this translation unit. */
int abs(int x)
/*@ default */
{
    if (x < 0) {
        return -x;
    }
    return x;
}

/*@ Extern (RatioSpec : Z -> Z -> Z -> Z -> Z -> Prop)
               (RatioPrefixOptimal : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2118.ratio_revision_lib */
void ratio(int A, int B, int L, int *out_num, int *out_den)
/*@ Require
      1 <= A && A <= 1000000 && 1 <= B && B <= 1000000 &&
      1 <= L && L <= 100 && A <= L * B &&
      undef_data_at(out_num, int) * undef_data_at(out_den, int)
    Ensure exists u v,
      RatioSpec(A, B, L, u, v) &&
      data_at(out_num, int, u) * data_at(out_den, int, v)
 */
{
    int best_num = L;
    int best_den = 1;
    int p = 1;
    /*@ Inv Assert
          A == A@pre && B == B@pre && L == L@pre &&
          out_num == out_num@pre && out_den == out_den@pre &&
          1 <= A && A <= 1000000 && 1 <= B && B <= 1000000 &&
          1 <= L && L <= 100 && A <= L * B &&
          1 <= p && p <= L + 1 &&
          1 <= best_num && best_num <= L &&
          1 <= best_den && best_den <= L &&
          RatioPrefixOptimal(A, B, L, p, 1, best_num, best_den) &&
          undef_data_at(out_num, int) * undef_data_at(out_den, int)
     */
    while (p <= L) {
        int q = 1;
        /*@ Inv Assert
              A == A@pre && B == B@pre && L == L@pre &&
              out_num == out_num@pre && out_den == out_den@pre &&
              1 <= A && A <= 1000000 && 1 <= B && B <= 1000000 &&
              1 <= L && L <= 100 && A <= L * B &&
              1 <= p && p <= L && 1 <= q && q <= L + 1 &&
              1 <= best_num && best_num <= L &&
              1 <= best_den && best_den <= L &&
              RatioPrefixOptimal(A, B, L, p, q, best_num, best_den) &&
              undef_data_at(out_num, int) * undef_data_at(out_den, int)
         */
        while (q <= L) {
            if (p * B >= A * q) {
                int g = gcd(p, q);
                if (g == 1) {
                    if (p * best_den < best_num * q) {
                        best_num = p;
                        best_den = q;
                    }
                }
            }
            q = q + 1;
        }
        p = p + 1;
    }
    *out_num = best_num;
    *out_den = best_den;
}
