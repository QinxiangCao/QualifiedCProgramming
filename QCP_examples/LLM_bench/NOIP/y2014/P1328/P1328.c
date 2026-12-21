#include "../../../../verification/int_array_def.h"

/*@ Extern
      (RPSPoint : Z -> Z -> Z)
      (PeriodicScore : Z -> list Z -> list Z -> Z)
      (RPSPre : Z -> list Z -> list Z -> Prop)
      (RPSSpec : Z -> list Z -> list Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1328.rps_lib */

int rps_win(int x, int y)
/*@ Require 0 <= x && x <= 4 && 0 <= y && y <= 4 && emp
    Ensure __return == RPSPoint(x, y) &&
           0 <= __return && __return <= 1 && emp
 */
{
    if (x == 0 && (y == 2 || y == 3))
        return 1;
    if (x == 1 && (y == 0 || y == 3))
        return 1;
    if (x == 2 && (y == 1 || y == 4))
        return 1;
    if (x == 3 && (y == 2 || y == 4))
        return 1;
    if (x == 4 && (y == 0 || y == 1))
        return 1;
    return 0;
}

void rps(int *a, int na, int *b, int nb, int n, int *out_a, int *out_b)
/*@ With (la : list Z) (lb : list Z)
    Require
      RPSPre(n, la, lb) &&
      IntArray::full(a, na, la) * IntArray::full(b, nb, lb) *
      undef_data_at(out_a, int) * undef_data_at(out_b, int)
    Ensure exists sa sb,
      RPSSpec(n, la, lb, sa, sb) &&
      IntArray::full(a, na, la) * IntArray::full(b, nb, lb) *
      data_at(out_a, int, sa) * data_at(out_b, int, sb)
 */
{
    int score_a = 0;
    int score_b = 0;
    int t = 0;
    /*@ Inv Assert
          a == a@pre && b == b@pre &&
          na == na@pre && nb == nb@pre && n == n@pre &&
          out_a == out_a@pre && out_b == out_b@pre &&
          1 <= n && n <= 200 &&
          1 <= na && na <= 200 && 1 <= nb && nb <= 200 &&
          0 <= t && t <= n &&
          0 <= t % na && t % na < na &&
          0 <= t % nb && t % nb < nb &&
          0 <= score_a && score_a <= t &&
          0 <= score_b && score_b <= t &&
          score_a == PeriodicScore(t, la, lb) &&
          score_b == PeriodicScore(t, lb, la) &&
          RPSPre(n, la, lb) &&
          IntArray::full(a, na, la) * IntArray::full(b, nb, lb) *
          undef_data_at(out_a, int) * undef_data_at(out_b, int)
          by array_length
     */
    while (t < n) {
        int x = a[t % na];
        int y = b[t % nb];
        int wa = rps_win(x, y);
        int wb = rps_win(y, x);
        score_a = score_a + wa;
        score_b = score_b + wb;
        t = t + 1;
    }
    *out_a = score_a;
    *out_b = score_b;
}
