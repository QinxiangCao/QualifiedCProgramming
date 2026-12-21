/* NOIP 2014 junior: count distinct input values that are sums of two others. */
#include "../../../../verification/int_array_def.h"
/*@ Extern (NoDup : {A} -> list A -> Prop)
               (AbacusValues : list Z -> Prop)
               (PairSumBefore : list Z -> Z -> Z -> Z -> Prop)
               (HasTwoSum : list Z -> Z -> Prop)
               (AbacusCount : list Z -> Z -> Z) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2141.abacus_revision_lib */
int abacus_has_sum(int *a, int n, int target)
/*@ With (l : list Z)
    Require 3 <= n && n <= 100 && 1 <= target && target <= 10000 &&
      AbacusValues(l) &&
      IntArray::full(a,n,l)
    Ensure 0 <= __return && __return <= 1 &&
      (__return == 1 <=> HasTwoSum(l,target)) && IntArray::full(a,n,l)
 */
{
    _Bool found = 0;
    int i = 0;
    /*@ Inv Assert
      a == a@pre && n == n@pre && target == target@pre &&
      3 <= n && n <= 100 && 1 <= target && target <= 10000 &&
      0 <= i && i <= n && 0 <= found && found <= 1 &&
      AbacusValues(l) &&
      (found == 1 <=> PairSumBefore(l,target,i,0)) &&
      IntArray::full(a,n,l) by array_length
     */
    while (i < n) {
        int j = i + 1;
        /*@ Inv Assert
          a == a@pre && n == n@pre && target == target@pre &&
          3 <= n && n <= 100 && 1 <= target && target <= 10000 &&
          0 <= i && i < n && i + 1 <= j && j <= n &&
          0 <= found && found <= 1 &&
          AbacusValues(l) &&
          (found == 1 <=> PairSumBefore(l,target,i,j)) &&
          IntArray::full(a,n,l) by array_length
         */
        while (j < n) {
            if (a[i] + a[j] == target)
                found = 1;
            j = j + 1;
        }
        i = i + 1;
    }
    return found /*@ by array_length */;
}

int abacus(int *a, int n)
/*@ With (l : list Z)
    Require 3 <= n && n <= 100 && NoDup(l) &&
      AbacusValues(l) &&
      IntArray::full(a,n,l)
    Ensure __return == AbacusCount(l,n) && IntArray::full(a,n,l)
 */
{
    int answer = 0;
    int k = 0;
    /*@ Inv Assert
      a == a@pre && n == n@pre && 3 <= n && n <= 100 &&
      0 <= k && k <= n && 0 <= answer && answer <= k &&
      answer == AbacusCount(l,k) && NoDup(l) &&
      AbacusValues(l) &&
      IntArray::full(a,n,l) by array_length
     */
    while (k < n) {
        _Bool found = abacus_has_sum(a, n, a[k]);
        answer = answer + found;
        k = k + 1;
    }
    return answer;
}
