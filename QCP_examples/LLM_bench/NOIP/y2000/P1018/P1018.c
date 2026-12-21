#include "array3_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib */
/*@ Extern
 (Z::le : Z -> Z -> Prop)
 (Z::ge : Z -> Z -> Prop)
 (Z::eq : Z -> Z -> Prop)
 (Z::pow : Z -> Z -> Z)
 (Forall : {A} -> (A -> Prop) -> list A -> Prop)
 (BigValue : list Z -> Z)
 (DecimalSlice : list Z -> Z -> Z -> Z)
 (MaximumProduct : list Z -> Z -> Z -> Z -> Prop)
 (PrefixMaximum : list Z -> Z -> Z -> Z -> Prop)
 (CutMaximum : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
 (ProductTableProgress : list Z -> list Z -> Z -> Z -> Z -> Prop)
 (ProductTableCleared : list (list (list Z)) -> Z -> Z -> Prop)
 (concat : {A} -> list (list A) -> list A)
*/
static void clear_big(int *a)
/*@ Require IntArray::full_shape(a,40)
 Ensure exists out, Forall(Z::eq(0),out) && IntArray::full(a,40,out)
*/
{
    /*@ Inv Assert exists l,
      a == a@pre && 0 <= t && t <= 40 &&
      Forall(Z::eq(0),sublist(0,t,l)) &&
      IntArray::full(a,40,l)
    */
    for (int t = 0; t < 40; ++t)
        a[t] = 0;
}
static void copy_big(int *dst, int *src)
/*@ With (input : list Z) (old : list Z)
 Require IntArray::full(dst,40,old) * IntArray::full(src,40,input)
 Ensure IntArray::full(dst,40,input) * IntArray::full(src,40,input)
*/
{
    /*@ Inv Assert exists l,
      dst == dst@pre && src == src@pre && 0 <= t && t <= 40 &&
      sublist(0,t,l) == sublist(0,t,input) &&
      IntArray::full(dst,40,l) * IntArray::full(src,40,input)
    */
    for (int t = 0; t < 40; ++t)
        dst[t] = src[t];
}
static void append_product(int *value, int *factor, int digit)
/*@ With (input : list Z) (fac : list Z)
 Require 0 <= digit && digit <= 9 &&
 Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
 Forall(Z::le(0),fac) && Forall(Z::ge(9),fac) &&
 IntArray::full(value,40,input) * IntArray::full(factor,40,fac)
 Ensure exists out,
 Forall(Z::le(0),out) && Forall(Z::ge(9),out) &&
 BigValue(out) == (10*BigValue(input)+digit*BigValue(fac)) % (Z::pow(10,40)) &&
 IntArray::full(value,40,out) * IntArray::full(factor,40,fac)
*/
{
    int carry = 0;
    /*@ Inv Assert exists l,
      value == value@pre && factor == factor@pre && digit == digit@pre &&
      0 <= t && t <= 40 && 0 <= digit && digit <= 9 &&
      0 <= carry && carry <= 18 &&
      Zlength(input) == 40 &&
      Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
      Forall(Z::le(0),l) && Forall(Z::ge(9),l) &&
      Forall(Z::le(0),fac) && Forall(Z::ge(9),fac) &&
      sublist(t,40,l) == sublist(t,40,input) &&
      BigValue(sublist(0,t,l)) + carry*(Z::pow(10,t)) ==
        10*BigValue(sublist(0,t,input)) + digit*BigValue(sublist(0,t,fac)) &&
      IntArray::full(value,40,l) * IntArray::full(factor,40,fac)
    */
    for (int t = 0; t < 40; ++t) {
        int v = 10 * value[t] + digit * factor[t] + carry;
        value[t] = v % 10;
        carry = v / 10;
    }
}
static int greater_big(int *a, int *b)
/*@ With (la : list Z) (lb : list Z)
 Require Forall(Z::le(0),la) && Forall(Z::ge(9),la) &&
 Forall(Z::le(0),lb) && Forall(Z::ge(9),lb) &&
 IntArray::full(a,40,la) * IntArray::full(b,40,lb)
 Ensure ((__return == 1 && BigValue(la) > BigValue(lb)) ||
         (__return == 0 && BigValue(la) <= BigValue(lb))) &&
 IntArray::full(a,40,la) * IntArray::full(b,40,lb)
*/
{
    int t = 39;
    /*@ Inv Assert a == a@pre && b == b@pre && -1 <= t && t <= 39 &&
      Forall(Z::le(0),la) && Forall(Z::ge(9),la) &&
      Forall(Z::le(0),lb) && Forall(Z::ge(9),lb) &&
      sublist(t+1,40,la) == sublist(t+1,40,lb) &&
      IntArray::full(a,40,la) * IntArray::full(b,40,lb)
    */
    while (t >= 0) {
        if (a[t] > b[t]) return 1;
        if (a[t] < b[t]) return 0;
        --t;
    }
    return 0;
}
void P1018(int *digits, int n, int k, int dp[][41][40], int *candidate, int *answer)
/*@ With (input initialAnswer : list Z) (initialTable : list (list (list Z)))
 Require 6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
 Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
 IntArray::full(digits,n,input) * IntArray3::full(dp,8,41,40,initialTable) *
 IntArray::full_shape(candidate,40) * IntArray::full(answer,40,initialAnswer)
 Ensure exists (out : list Z) (cubes : list (list (list Z))),
 MaximumProduct(input,k+1,n,BigValue(out)) &&
 Forall(Z::le(0),out) && Forall(Z::ge(9),out) &&
 IntArray::full(digits,n,input) * IntArray3::full(dp,8,41,40,cubes) *
 IntArray::full_shape(candidate,40) * IntArray::full(answer,40,out)
*/
{
    /*@ Inv Assert exists (cubes : list (list (list Z))),
          digits == digits@pre && n == n@pre && k == k@pre &&
          dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
          6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
          Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
          0 <= parts && parts <= 8 && ProductTableCleared(cubes,parts,0) &&
          IntArray::full(digits,n,input) *
          IntArray3::full(dp,8,41,40,cubes) *
          IntArray::full_shape(candidate,40) *
          IntArray::full(answer,40,initialAnswer)
    */
    for (int parts = 0; parts < 8; ++parts) {
        /*@ Inv Assert exists (cubes : list (list (list Z))),
              digits == digits@pre && n == n@pre && k == k@pre &&
              dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
              6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
              Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
              0 <= parts && parts < 8 && 0 <= end && end <= 41 && ProductTableCleared(cubes,parts,end) &&
              IntArray::full(digits,n,input) *
              IntArray3::full(dp,8,41,40,cubes) *
              IntArray::full_shape(candidate,40) *
              IntArray::full(answer,40,initialAnswer)
        */
        for (int end = 0; end < 41; ++end) {
            /*@ Assert exists (cubes : list (list (list Z))),
                  digits == digits@pre && n == n@pre && k == k@pre &&
                  dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
                  6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
                  Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
                  0 <= parts && parts < 8 && 0 <= end && end < 41 && ProductTableCleared(cubes,parts,end) &&
                  IntArray::full(digits,n,input) *
                  IntArray3::missing_i(dp,parts,0,8,41,40,cubes) *
                  IntArray2::missing_i(pointer_offset(dp,parts,int[41][40]),end,0,41,40,cubes[parts]) *
                  IntArray::full_shape(pointer_offset(pointer_offset(pointer_offset(dp,parts,int[41][40]),end,int[40]),0,int),40) *
                  IntArray::full_shape(candidate,40) *
                  IntArray::full(answer,40,initialAnswer)
            */
            clear_big(dp[parts][end]);
        }
    }
    dp[0][0][0] = 1;
    /*@ Inv Assert exists (cubes : list (list (list Z))),
          digits == digits@pre && n == n@pre && k == k@pre &&
          dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
          6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
          Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
          Forall(Z::le(0),concat(concat(cubes))) &&
          Forall(Z::ge(9),concat(concat(cubes))) &&
          1 <= pieces && pieces <= k+2 &&
          ProductTableProgress(input,concat(concat(cubes)),n,pieces,0) &&
          (pieces <= k+1 => BigValue(cubes[pieces][0]) == 0) &&
          IntArray::full(digits,n,input) *
          IntArray3::full(dp,8,41,40,cubes) *
          IntArray::full_shape(candidate,40) *
          IntArray::full(answer,40,initialAnswer)
    */
    for (int pieces = 1; pieces <= k + 1; ++pieces) {
        /*@ Inv Assert exists (cubes : list (list (list Z))),
              digits == digits@pre && n == n@pre && k == k@pre &&
              dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
              6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
              Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
              Forall(Z::le(0),concat(concat(cubes))) &&
              Forall(Z::ge(9),concat(concat(cubes))) &&
              1 <= pieces && pieces <= k+1 && pieces <= endpoint && endpoint <= n+1 &&
              ProductTableProgress(input,concat(concat(cubes)),n,pieces,endpoint) &&
              (endpoint <= n => BigValue(cubes[pieces][endpoint]) == 0) &&
              IntArray::full(digits,n,input) *
              IntArray3::full(dp,8,41,40,cubes) *
              IntArray::full_shape(candidate,40) *
              IntArray::full(answer,40,initialAnswer)
        */
        for (int endpoint = pieces; endpoint <= n; ++endpoint) {
            int *best = dp[pieces][endpoint];
            /*@ Inv Assert exists (cubes : list (list (list Z))),
                  digits == digits@pre && n == n@pre && k == k@pre &&
                  dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
                  6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
                  Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
                  Forall(Z::le(0),concat(concat(cubes))) &&
                  Forall(Z::ge(9),concat(concat(cubes))) &&
                  best == pointer_offset(pointer_offset(pointer_offset(dp,pieces,int[41][40]),endpoint,int[40]),0,int) &&
                  1 <= pieces && pieces <= k+1 && pieces <= endpoint && endpoint <= n &&
                  pieces-1 <= cut && cut <= endpoint &&
                  ProductTableProgress(input,concat(concat(cubes)),n,pieces,endpoint) &&
                  CutMaximum(input,concat(concat(cubes)),pieces,endpoint,cut,BigValue(cubes[pieces][endpoint])) &&
                  IntArray::full(digits,n,input) *
                  IntArray3::full(dp,8,41,40,cubes) *
                  IntArray::full_shape(candidate,40) *
                  IntArray::full(answer,40,initialAnswer)
            */
            for (int cut = pieces - 1; cut < endpoint; ++cut) {
                int *factor = dp[pieces - 1][cut];
                clear_big(candidate);
                /*@ Inv Assert exists (cubes : list (list (list Z))) (acc : list Z),
                      digits == digits@pre && n == n@pre && k == k@pre &&
                      dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
                      6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
                      Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
                      Forall(Z::le(0),concat(concat(cubes))) &&
                      Forall(Z::ge(9),concat(concat(cubes))) &&
                      best == pointer_offset(pointer_offset(pointer_offset(dp,pieces,int[41][40]),endpoint,int[40]),0,int) &&
                      factor == pointer_offset(pointer_offset(pointer_offset(dp,pieces-1,int[41][40]),cut,int[40]),0,int) &&
                      1 <= pieces && pieces <= k+1 && pieces <= endpoint && endpoint <= n &&
                      pieces-1 <= cut && cut < endpoint &&
                      cut <= s && s <= endpoint &&
                      Forall(Z::le(0),acc) && Forall(Z::ge(9),acc) &&
                      Forall(Z::le(0),cubes[pieces-1][cut]) && Forall(Z::ge(9),cubes[pieces-1][cut]) &&
                      ProductTableProgress(input,concat(concat(cubes)),n,pieces,endpoint) &&
                      CutMaximum(input,concat(concat(cubes)),pieces,endpoint,cut,BigValue(cubes[pieces][endpoint])) &&
                      BigValue(acc) == BigValue(cubes[pieces-1][cut]) * DecimalSlice(input,cut,s) &&
                      IntArray::full(digits,n,input) *
                      IntArray3::missing_i(dp,pieces-1,0,8,41,40,cubes) *
                      IntArray2::missing_i(pointer_offset(dp,pieces-1,int[41][40]),cut,0,41,40,cubes[pieces-1]) *
                      IntArray::full(factor,40,cubes[pieces-1][cut]) *
                      IntArray::full(candidate,40,acc) *
                      IntArray::full(answer,40,initialAnswer)
                */
                for (int s = cut; s < endpoint; ++s)
                    append_product(candidate, factor, digits[s]);
                /*@ Assert exists (cubes : list (list (list Z))) (acc : list Z),
                      digits == digits@pre && n == n@pre && k == k@pre &&
                      dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
                      6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
                      Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
                      Forall(Z::le(0),concat(concat(cubes))) &&
                      Forall(Z::ge(9),concat(concat(cubes))) &&
                      factor == pointer_offset(pointer_offset(pointer_offset(dp,pieces-1,int[41][40]),cut,int[40]),0,int) &&
                      best == pointer_offset(pointer_offset(pointer_offset(dp,pieces,int[41][40]),endpoint,int[40]),0,int) &&
                      1 <= pieces && pieces <= k+1 && pieces <= endpoint && endpoint <= n &&
                      pieces-1 <= cut && cut < endpoint &&
                      Forall(Z::le(0),acc) && Forall(Z::ge(9),acc) &&
                      ProductTableProgress(input,concat(concat(cubes)),n,pieces,endpoint) &&
                      CutMaximum(input,concat(concat(cubes)),pieces,endpoint,cut,BigValue(cubes[pieces][endpoint])) &&
                      Zlength(cubes[pieces][endpoint]) == 40 &&
                      BigValue(acc) == BigValue(cubes[pieces-1][cut]) * DecimalSlice(input,cut,endpoint) &&
                      IntArray::full(digits,n,input) *
                      IntArray3::missing_i(dp,pieces,0,8,41,40,cubes) *
                      IntArray2::missing_i(pointer_offset(dp,pieces,int[41][40]),endpoint,0,41,40,cubes[pieces]) *
                      IntArray::full(best,40,cubes[pieces][endpoint]) *
                      IntArray::full(candidate,40,acc) *
                      IntArray::full(answer,40,initialAnswer)
                */
                if (greater_big(candidate, best))
                    copy_big(best, candidate);
            }
        }
    }
    /*@ Assert exists (cubes : list (list (list Z))),
          digits == digits@pre && n == n@pre && k == k@pre &&
          dp == dp@pre && candidate == candidate@pre && answer == answer@pre &&
          6 <= n && n <= 40 && 1 <= k && k <= 6 && k < n &&
          Forall(Z::le(0),input) && Forall(Z::ge(9),input) &&
          Forall(Z::le(0),concat(concat(cubes))) &&
          Forall(Z::ge(9),concat(concat(cubes))) &&
          MaximumProduct(input,k+1,n,BigValue(cubes[k+1][n])) &&
          IntArray::full(digits,n,input) *
          IntArray3::missing_i(dp,k+1,0,8,41,40,cubes) *
          IntArray2::missing_i(pointer_offset(dp,k+1,int[41][40]),n,0,41,40,cubes[k+1]) *
          IntArray::full(pointer_offset(pointer_offset(pointer_offset(dp,k+1,int[41][40]),n,int[40]),0,int),40,cubes[k+1][n]) *
          IntArray::full_shape(candidate,40) *
          IntArray::full(answer,40,initialAnswer)
    */
    copy_big(answer, dp[k + 1][n]);
}
