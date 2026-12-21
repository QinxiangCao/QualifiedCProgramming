#include "../../../../verification/int_array_def.h"

/*@ Extern
  (FlappyPre : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
  (FlappySpec : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
  (FlappyPipes : list Z -> Z -> Z -> Z)
  (FlappyFlapMinimum : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (FlappyMoveMinimum : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (FlappyFilteredStep : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (FlappyPrefixOpt : list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1941.flappy_lib */

/* INF is larger than n*m, an upper bound for every minimum finite cost. */
int flappy_step(int *prev, int *cur, int m, int up, int down, int low, int high)
/*@ With (lp : list Z) (lc0 : list Z)
    Require 5 <= m && m <= 1000 &&
      1 <= up && up < m && 1 <= down && down < m &&
      0 <= low && low < m && low + 1 < high && high <= m + 1 &&
      (forall q, 0 <= q && q <= m =>
        0 <= lp[q] && lp[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m =>
        0 <= lc0[q] && lc0[q] <= 1000000000) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc0)
    Ensure exists lc,
      0 <= __return && __return <= 1000000000 &&
      FlappyFilteredStep(lp, lc, m, up, down, low, high, m + 1, __return) &&
      (forall q, 0 <= q && q <= m =>
        0 <= lc[q] && lc[q] <= 1000000000) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc)
*/
{
    int h = 0;
    /*@ Inv Assert exists lc,
      prev == prev@pre && cur == cur@pre && m == m@pre &&
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      5 <= m && m <= 1000 &&
      1 <= up && up < m && 1 <= down && down < m &&
      0 <= low && low < m && low + 1 < high && high <= m + 1 &&
      0 <= h && h <= m + 1 &&
      (forall q, 0 <= q && q <= m => 0 <= lp[q] && lp[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => 0 <= lc[q] && lc[q] <= 1000000000) &&
      (forall q, 0 <= q && q < h => lc[q] == 1000000000) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc)
      by array_length
    */
    while (h <= m) {
        cur[h] = 1000000000;
        h = h + 1;
    }
    h = 1;
    /*@ Inv Assert exists lc,
      prev == prev@pre && cur == cur@pre && m == m@pre &&
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      5 <= m && m <= 1000 &&
      1 <= up && up < m && 1 <= down && down < m &&
      0 <= low && low < m && low + 1 < high && high <= m + 1 &&
      1 <= h && h <= m + 1 && lc[0] == 1000000000 &&
      (forall q, 0 <= q && q <= m => 0 <= lp[q] && lp[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => 0 <= lc[q] && lc[q] <= 1000000000) &&
      (forall q, 1 <= q && q <= m => FlappyFlapMinimum(lp, m, up, h, q, lc[q])) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc)
      by array_length
    */
    while (h <= m) {
        int target = h + up;
        if (target > m)
            target = m;
        int candidate = prev[h] + 1;
        if (candidate < cur[target])
            cur[target] = candidate;
        candidate = cur[h] + 1;
        if (candidate < cur[target])
            cur[target] = candidate;
        h = h + 1;
    }
    h = down + 1;
    /*@ Inv Assert exists lc,
      prev == prev@pre && cur == cur@pre && m == m@pre &&
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      5 <= m && m <= 1000 &&
      1 <= up && up < m && 1 <= down && down < m &&
      0 <= low && low < m && low + 1 < high && high <= m + 1 &&
      down + 1 <= h && h <= m + 1 && lc[0] == 1000000000 &&
      (forall q, 0 <= q && q <= m => 0 <= lp[q] && lp[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => 0 <= lc[q] && lc[q] <= 1000000000) &&
      (forall q, 1 <= q && q <= m =>
        FlappyMoveMinimum(lp, m, up, down, h, q, lc[q])) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc)
      by array_length
    */
    while (h <= m) {
        int target = h - down;
        int candidate = prev[h];
        if (candidate < cur[target])
            cur[target] = candidate;
        h = h + 1;
    }
    int answer = 1000000000;
    h = 1;
    /*@ Inv Assert exists lc,
      prev == prev@pre && cur == cur@pre && m == m@pre &&
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      5 <= m && m <= 1000 &&
      1 <= up && up < m && 1 <= down && down < m &&
      0 <= low && low < m && low + 1 < high && high <= m + 1 &&
      1 <= h && h <= m + 1 && 0 <= answer && answer <= 1000000000 &&
      (forall q, 0 <= q && q <= m => 0 <= lp[q] && lp[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => 0 <= lc[q] && lc[q] <= 1000000000) &&
      FlappyFilteredStep(lp, lc, m, up, down, low, high, h, answer) &&
      IntArray::full(prev, m + 1, lp) * IntArray::full(cur, m + 1, lc)
      by array_length
    */
    while (h <= m) {
        if (h <= low || h >= high)
            cur[h] = 1000000000;
        if (cur[h] < answer)
            answer = cur[h];
        h = h + 1;
    }
    return answer;
}

/* Constraint at index i belongs to position i+1. No pipe: low=0, high=m+1. */
void flappy(int *up, int *down, int *low, int *high, int n, int m,
            int *work_a, int *work_b, int *out_success, int *out_value)
/*@ With (xs : list Z) (ys : list Z) (ls : list Z) (hs : list Z)
         (a0 : list Z) (b0 : list Z)
    Require 5 <= n && n <= 10000 && 5 <= m && m <= 1000 &&
      FlappyPre(xs, ys, ls, hs, n, m) &&
      (forall q, 0 <= q && q <= m => a0[q] == 0 && b0[q] == 0) &&
      IntArray::full(up, n, xs) * IntArray::full(down, n, ys) *
      IntArray::full(low, n, ls) * IntArray::full(high, n, hs) *
      IntArray::full(work_a, m + 1, a0) * IntArray::full(work_b, m + 1, b0) *
      undef_data_at(out_success, int) * undef_data_at(out_value, int)
    Ensure exists a b success value,
      FlappySpec(xs, ys, ls, hs, n, m, success, value) &&
      IntArray::full(up, n, xs) * IntArray::full(down, n, ys) *
      IntArray::full(low, n, ls) * IntArray::full(high, n, hs) *
      IntArray::full(work_a, m + 1, a) * IntArray::full(work_b, m + 1, b) *
      data_at(out_success, int, success) * data_at(out_value, int, value)
*/
{
    work_a[0] = 1000000000;
    int h = 1;
    /*@ Inv Assert exists a,
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      n == n@pre && m == m@pre && work_a == work_a@pre && work_b == work_b@pre &&
      out_success == out_success@pre && out_value == out_value@pre &&
      5 <= n && n <= 10000 && 5 <= m && m <= 1000 &&
      FlappyPre(xs, ys, ls, hs, n, m) &&
      1 <= h && h <= m + 1 && a[0] == 1000000000 &&
      (forall q, 0 <= q && q <= m => 0 <= a[q] && a[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => b0[q] == 0) &&
      (forall q, 1 <= q && q < h => a[q] == 0) &&
      IntArray::full(up, n, xs) * IntArray::full(down, n, ys) *
      IntArray::full(low, n, ls) * IntArray::full(high, n, hs) *
      IntArray::full(work_a, m + 1, a) * IntArray::full(work_b, m + 1, b0) *
      undef_data_at(out_success, int) * undef_data_at(out_value, int)
      by array_length
    */
    while (h <= m) {
        work_a[h] = 0;
        h = h + 1;
    }
    int i = 0;
    int last = 0;
    int passed = 0;
    int minimum = 0;
    /*@ Inv Assert exists a b,
      up == up@pre && down == down@pre && low == low@pre && high == high@pre &&
      n == n@pre && m == m@pre && work_a == work_a@pre && work_b == work_b@pre &&
      out_success == out_success@pre && out_value == out_value@pre &&
      5 <= n && n <= 10000 && 5 <= m && m <= 1000 &&
      FlappyPre(xs, ys, ls, hs, n, m) && h == m + 1 &&
      0 <= i && i <= n && 0 <= last && last <= 1 &&
      0 <= passed && passed <= i && passed == FlappyPipes(hs, m, i) &&
      0 <= minimum && minimum < 1000000000 &&
      (forall q, 0 <= q && q <= m => 0 <= a[q] && a[q] <= 1000000000) &&
      (forall q, 0 <= q && q <= m => 0 <= b[q] && b[q] <= 1000000000) &&
      ((last == 0 && FlappyPrefixOpt(xs, ys, ls, hs, a, m, i, minimum)) ||
       (last == 1 && FlappyPrefixOpt(xs, ys, ls, hs, b, m, i, minimum))) &&
      IntArray::full(up, n, xs) * IntArray::full(down, n, ys) *
      IntArray::full(low, n, ls) * IntArray::full(high, n, hs) *
      IntArray::full(work_a, m + 1, a) * IntArray::full(work_b, m + 1, b) *
      undef_data_at(out_success, int) * undef_data_at(out_value, int)
      by array_length
    */
    while (i < n) {
        int x = up[i];
        int y = down[i];
        int l = low[i];
        int ceiling = high[i];
        if (last == 0)
            minimum = flappy_step(work_a, work_b, m, x, y, l, ceiling);
        else
            minimum = flappy_step(work_b, work_a, m, x, y, l, ceiling);
        if (minimum == 1000000000) {
            *out_success = 0;
            *out_value = passed;
            return;
        }
        if (ceiling <= m)
            passed = passed + 1;
        last = 1 - last;
        i = i + 1;
    }
    *out_success = 1;
    *out_value = minimum;
}
