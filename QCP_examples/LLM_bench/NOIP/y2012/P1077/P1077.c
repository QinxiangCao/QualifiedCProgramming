#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
/*@ Extern
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (FlowerCount : list Z -> Z -> Z)
 (FlowerContribution : list Z -> Z -> Z -> Z)
 (FlowerCapsBounded : list Z -> Prop)
 (FlowerZeroPrefix : list Z -> Z -> Prop)
 (FlowerDPRange : list Z -> list Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1077.flower_arrangement_lib */
int flower_arrangement(int n, int m, int *limits, int *dp)
/*@ With (a : list Z)
    Require 1 <= n && n <= 100 && 1 <= m && m <= 100 && Zlength(a) == n &&
      FlowerCapsBounded(a) &&
      IntArray::full(limits, n, a) * IntArray::undef_full(dp, m + 1)
    Ensure exists d,
      __return == FlowerCount(a, m) % 1000007 &&
      IntArray::full(limits, n, a) * IntArray::full(dp, m + 1, d)
 */
{
    int j = 0;
    /*@ Inv Assert exists zeros,
      n == n@pre && m == m@pre && limits == limits@pre && dp == dp@pre &&
      1 <= n && n <= 100 && 1 <= m && m <= 100 && 0 <= j && j <= m + 1 &&
      Zlength(a) == n && Zlength(zeros) == j &&
      FlowerCapsBounded(a) && FlowerZeroPrefix(zeros, j) &&
      IntArray::full(limits, n, a) *
      IntArray::seg(dp, 0, j, zeros) * IntArray::undef_seg(dp, j, m + 1) by array_length
     */
    while (j <= m) {
        dp[j] = 0;
        j = j + 1;
    }
    dp[0] = 1;
    int i = 0;
    /*@ Inv Assert exists d,
      n == n@pre && m == m@pre && limits == limits@pre && dp == dp@pre &&
      1 <= n && n <= 100 && 1 <= m && m <= 100 && 0 <= i && i <= n && 0 <= j && j <= m + 1 &&
      Zlength(a) == n && Zlength(d) == m + 1 &&
      FlowerCapsBounded(a) && FlowerDPRange(sublist(0, i, a), d, 0, m + 1) &&
      IntArray::full(limits, n, a) * IntArray::full(dp, m + 1, d) by array_length
     */
    while (i < n) {
        int cap = limits[i];
        j = m;
        /*@ Inv Assert exists d,
          n == n@pre && m == m@pre && limits == limits@pre && dp == dp@pre &&
          1 <= n && n <= 100 && 1 <= m && m <= 100 && 0 <= i && i < n &&
          0 <= cap && cap <= 100 && cap == Znth(i, a, 0) && 0 <= j && j <= m &&
          Zlength(a) == n && Zlength(d) == m + 1 &&
          FlowerCapsBounded(a) &&
          FlowerDPRange(sublist(0, i, a), d, 0, j + 1) &&
          FlowerDPRange(sublist(0, i + 1, a), d, j + 1, m + 1) &&
          IntArray::full(limits, n, a) * IntArray::full(dp, m + 1, d) by array_length
         */
        while (j > 0) {
            int sum = 0;
            int k = 0;
            /*@ Inv Assert exists d,
              n == n@pre && m == m@pre && limits == limits@pre && dp == dp@pre &&
              1 <= n && n <= 100 && 1 <= m && m <= 100 && 0 <= i && i < n &&
              0 <= cap && cap <= 100 && cap == Znth(i, a, 0) && 1 <= j && j <= m &&
              0 <= k && k <= cap + 1 && k <= j + 1 && 0 <= sum && sum < 1000007 &&
              Zlength(a) == n && Zlength(d) == m + 1 &&
              sum == FlowerContribution(sublist(0, i, a), j, k) % 1000007 &&
              FlowerCapsBounded(a) &&
              FlowerDPRange(sublist(0, i, a), d, 0, j + 1) &&
              FlowerDPRange(sublist(0, i + 1, a), d, j + 1, m + 1) &&
              IntArray::full(limits, n, a) * IntArray::full(dp, m + 1, d) by array_length
             */
            while (k <= cap && k <= j) {
                sum = (sum + dp[j - k]) % 1000007;
                k = k + 1;
            }
            dp[j] = sum;
            j = j - 1;
        }
        i = i + 1;
    }
    return dp[m];
}
