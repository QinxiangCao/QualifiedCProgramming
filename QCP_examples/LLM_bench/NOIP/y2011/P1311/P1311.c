#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1311.p1311_lib */
/*@ Extern
(p1311_get : Z -> list Z -> Z)
(p1311_pre : list Z -> list Z -> Z -> Z -> Z -> Prop)
(p1311_pairs : list Z -> list Z -> Z -> Z -> Z)
(p1311_last : list Z -> Z -> Z -> Z -> Prop)
(p1311_tables : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
(p1311_reset : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
(p1311_zero : list Z -> list Z -> Z -> Prop)
*/
long long hotel_pairs(int n, int k, int p, int *color, int *price, int *total, int *bad)
/*@ With colors prices old_total old_bad
 Require p1311_pre(colors,prices,n,k,p) &&
 IntArray::full(color,n,colors) * IntArray::full(price,n,prices) *
 IntArray::full(total,k,old_total) * IntArray::full(bad,k,old_bad)
 Ensure exists totals suffix,
 IntArray::full(color,n,colors) * IntArray::full(price,n,prices) *
 IntArray::full(total,k,totals) * IntArray::full(bad,k,suffix) &&
 __return == p1311_pairs(colors,prices,p,n) && 0 <= __return && __return <= 19999900000
*/
{
    int init_idx = 0;
    /*@ Inv exists totals suffix,
        n==n@pre && k==k@pre && p==p@pre && color==color@pre && price==price@pre && total==total@pre &&
        bad==bad@pre &&
        p1311_pre(colors,prices,n,k,p) && 0<=init_idx && init_idx<=k &&
        p1311_zero(totals,suffix,init_idx) &&
        IntArray::full(color,n,colors) *
        IntArray::full(price,n,prices) *
        IntArray::full(total,k,totals) *
        IntArray::full(bad,k,suffix)
    */
    while (init_idx < k) {
        total[init_idx] = 0;
        bad[init_idx] = 0;
        init_idx = init_idx + 1;
    }
    int i = 0;
    int last = -1;
    long long answer = 0;
    /*@ Inv exists totals suffix,
        n==n@pre && k==k@pre && p==p@pre && color==color@pre && price==price@pre && total==total@pre &&
        bad==bad@pre &&
        p1311_pre(colors,prices,n,k,p) && 0<=i && i<=n &&
        p1311_last(prices,p,i,last) && p1311_tables(colors,totals,suffix,k,i,last) &&
        answer==p1311_pairs(colors,prices,p,i) && 0<=answer && answer<=19999900000 &&
        IntArray::full(color,n,colors) *
        IntArray::full(price,n,prices) *
        IntArray::full(total,k,totals) *
        IntArray::full(bad,k,suffix)
    */
    while (i < n) {
        if (price[i] <= p) {
            int reset_idx = 0;
            /*@ Inv exists totals suffix,
                n==n@pre && k==k@pre && p==p@pre && color==color@pre && price==price@pre &&
                total==total@pre && bad==bad@pre &&
                p1311_pre(colors,prices,n,k,p) && 0<=i && i<n && 0<=reset_idx && reset_idx<=k &&
                p1311_get(i,prices)<=p && p1311_last(prices,p,i,last) &&
                p1311_reset(colors,totals,suffix,k,i,reset_idx) &&
                answer==p1311_pairs(colors,prices,p,i) && 0<=answer && answer<=19999900000 &&
                IntArray::full(color,n,colors) *
                IntArray::full(price,n,prices) *
                IntArray::full(total,k,totals) *
                IntArray::full(bad,k,suffix)
            */
            while (reset_idx < k) {
                bad[reset_idx] = 0;
                reset_idx = reset_idx + 1;
            }
            last = i;
        }
        int c = color[i];
        /*@ Assert exists totals suffix init_totals init_bad,
  n==n@pre && k==k@pre && p==p@pre && color==color@pre && price==price@pre && total==total@pre && bad==bad@pre &&
  p1311_pre(colors,prices,n,k,p) && 0<=i && i<n && c==p1311_get(i,colors) && 0<=c && c<k &&
  ((p1311_get(i,prices)<=p && last==i && p1311_reset(colors,totals,suffix,k,i,k)) ||
   (p1311_get(i,prices)>p && p1311_last(prices,p,i,last) && p1311_tables(colors,totals,suffix,k,i,last))) &&
  answer==p1311_pairs(colors,prices,p,i) && 0<=answer && answer<=19999900000 &&
  init_idx>=k && 0<=init_idx && init_idx<=k && p1311_zero(init_totals,init_bad,init_idx) &&
  Zlength(totals)==k && Zlength(suffix)==k &&
  IntArray::full(color,n,colors) * IntArray::full(price,n,prices) *
  IntArray::full(total,k,totals) * IntArray::full(bad,k,suffix) */
        answer = answer + (total[c] - bad[c]);
        total[c] = total[c] + 1;
        if (price[i] > p) {
            bad[c] = bad[c] + 1;
        }
        i = i + 1;
    }
    return answer;
}
