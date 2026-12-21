#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
#include "../../../../verification/array2_def.h"
/*@ Extern
 (NotesPredecessorMaximum : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (NotesAnswer : list Z -> Z -> Z -> Z -> Prop)
 (NotesCell : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (NotesTableProgress : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1006.notes_lib */
/* Function contract boundary; */
/* NOIP 2008 Senior P1006; two synchronous monotone grid paths. */
int note_max(int a, int b)
/*@ Require -1 <= a && a <= 19600 && -1 <= b && b <= 19600
    Ensure (a >= b && __return == a) || (a < b && __return == b)
 */
{
    if (a > b) return a;
    return b;
}

int note_value(int m, int n, int t, int r1, int r2, int *grid, int *dp)
/*@ With (a : list Z) (d : list Z)
    Require 2 <= m && m <= 50 && 2 <= n && n <= 50 &&
      1 <= t && t <= m + n - 2 &&
      0 <= r1 && r1 < m && 0 <= r2 && r2 < m &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 &&
      Znth(m * n - 1, a, 0) == 0 &&
      Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, 0, 0) &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
    Ensure NotesCell(a, m, n, t, r1, r2, __return) &&
      -1 <= __return && __return <= 200 * t &&
      Zlength(a) == m * n &&
      Zlength(d) == (m + n - 1) * m * m &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
 */
{
    int c1 = t - r1;
    int c2 = t - r2;
    if (c1 < 0 || c1 >= n || c2 < 0 || c2 >= n) return -1;
    if (r1 == r2 && t != m + n - 2) return -1;
    int previous = (t - 1) * m * m;
    /*@ Assert
      m == m@pre && n == n@pre && t == t@pre && r1 == r1@pre && r2 == r2@pre &&
      grid == grid@pre && dp == dp@pre &&
      2 <= m && m <= 50 && 2 <= n && n <= 50 &&
      1 <= t && t <= m + n - 2 && 0 <= r1 && r1 < m && 0 <= r2 && r2 < m &&
      c1 == t - r1 && c2 == t - r2 && previous == (t - 1) * m * m &&
      0 <= c1 && c1 < n && 0 <= c2 && c2 < n &&
      (r1 != r2 || t == m + n - 2) &&
      0 <= previous + r1 * m + r2 &&
      previous + r1 * m + r2 < (m + n - 1) * m * m &&
      (r1 > 0 => (0 <= previous + (r1 - 1) * m + r2 &&
        previous + (r1 - 1) * m + r2 < (m + n - 1) * m * m)) &&
      (r2 > 0 => (0 <= previous + r1 * m + r2 - 1 &&
        previous + r1 * m + r2 - 1 < (m + n - 1) * m * m)) &&
      ((r1 > 0 && r2 > 0) => (0 <= previous + (r1 - 1) * m + r2 - 1 &&
        previous + (r1 - 1) * m + r2 - 1 < (m + n - 1) * m * m)) &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 && Znth(m * n - 1, a, 0) == 0 &&
      Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, 0, 0) &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
    */
    int best = dp[previous + r1 * m + r2];
    if (r1 > 0) best = note_max(best, dp[previous + (r1 - 1) * m + r2]);
    if (r2 > 0) best = note_max(best, dp[previous + r1 * m + r2 - 1]);
    if (r1 > 0 && r2 > 0)
        best = note_max(best, dp[previous + (r1 - 1) * m + r2 - 1]);
    /*@ Assert
      m == m@pre && n == n@pre && t == t@pre && r1 == r1@pre && r2 == r2@pre &&
      grid == grid@pre && dp == dp@pre &&
      2 <= m && m <= 50 && 2 <= n && n <= 50 &&
      1 <= t && t <= m + n - 2 && 0 <= r1 && r1 < m && 0 <= r2 && r2 < m &&
      c1 == t - r1 && c2 == t - r2 && previous == (t - 1) * m * m &&
      0 <= c1 && c1 < n && 0 <= c2 && c2 < n &&
      (r1 != r2 || t == m + n - 2) &&
      0 <= r1 * n + c1 && r1 * n + c1 < m * n &&
      0 <= r2 * n + c2 && r2 * n + c2 < m * n &&
      -1 <= best && best <= 200 * (t - 1) &&
      NotesPredecessorMaximum(d, m, t, r1, r2, best) &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 &&
      Znth(m * n - 1, a, 0) == 0 &&
      Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, 0, 0) &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
    */
    if (best < 0) return -1;
    return best + grid[r1 * n + c1] + grid[r2 * n + c2];
}

/* Actual table: m+n-1 layers, m*m row-pair states per layer. */
int note_solve(int m, int n, int *grid, int *dp)
/*@ With (a : list Z)
    Require 2 <= m && m <= 50 && 2 <= n && n <= 50 &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 &&
      Znth(m * n - 1, a, 0) == 0 &&
      IntArray::full(grid, m * n, a) * IntArray::undef_full(dp, (m + n - 1) * m * m)
    Ensure exists d,
      NotesAnswer(a, m, n, __return) && 0 <= __return && __return <= 19600 &&
      Zlength(a) == m * n &&
      Zlength(d) == (m + n - 1) * m * m &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
 */
{
    int i = 0;
    /*@ Inv Assert exists d,
      m == m@pre && n == n@pre && grid == grid@pre && dp == dp@pre &&
      2 <= m && m <= 50 && 2 <= n && n <= 50 && 0 <= i && i <= (m + n - 1) * m * m &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 &&
      Znth(m * n - 1, a, 0) == 0 &&
      (forall k, 0 <= k && k < i => Znth(k, d, 0) == -1) &&
      IntArray::full(grid, m * n, a) *
      IntArray::seg(dp, 0, i, d) * IntArray::undef_seg(dp, i, (m + n - 1) * m * m)
    */
    while (i < (m + n - 1) * m * m) {
        dp[i] = -1;
        i = i + 1;
    }
    dp[0] = 0;
    int t = 1;
    /*@ Inv Assert exists d,
      m == m@pre && n == n@pre && grid == grid@pre && dp == dp@pre &&
      2 <= m && m <= 50 && 2 <= n && n <= 50 && i == (m + n - 1) * m * m && 1 <= t && t <= m + n - 1 &&
      0 <= ((m + n - 2) * m + m - 1) * m + m - 1 &&
      ((m + n - 2) * m + m - 1) * m + m - 1 < (m + n - 1) * m * m &&
      Zlength(a) == m * n &&
      (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
        0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
      Znth(0, a, 0) == 0 &&
      Znth(m * n - 1, a, 0) == 0 &&
      Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, 0, 0) &&
      IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
    */
    while (t <= m + n - 2) {
        int r1 = 0;
        /*@ Inv Assert exists d,
          m == m@pre && n == n@pre && grid == grid@pre && dp == dp@pre &&
          2 <= m && m <= 50 && 2 <= n && n <= 50 &&
          i == (m + n - 1) * m * m && 1 <= t && t <= m + n - 2 && 0 <= r1 && r1 <= m &&
          Zlength(a) == m * n &&
          (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
            0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
          Znth(0, a, 0) == 0 &&
          Znth(m * n - 1, a, 0) == 0 &&
          Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, r1, 0) &&
          IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
        */
        while (r1 < m) {
            int r2 = 0;
            /*@ Inv Assert exists d,
              m == m@pre && n == n@pre && grid == grid@pre && dp == dp@pre &&
              2 <= m && m <= 50 && 2 <= n && n <= 50 &&
              i == (m + n - 1) * m * m && 1 <= t && t <= m + n - 2 &&
              0 <= r1 && r1 < m && 0 <= r2 && r2 <= m &&
              (r2 < m => (0 <= (t * m + r1) * m + r2 &&
                (t * m + r1) * m + r2 < (m + n - 1) * m * m)) &&
              Zlength(a) == m * n &&
              (forall r c, 0 <= r && r < m && 0 <= c && c < n =>
                0 <= Znth(r * n + c, a, 0) && Znth(r * n + c, a, 0) <= 100) &&
              Znth(0, a, 0) == 0 &&
              Znth(m * n - 1, a, 0) == 0 &&
              Zlength(d) == (m + n - 1) * m * m && NotesTableProgress(a, d, m, n, t, r1, r2) &&
              IntArray::full(grid, m * n, a) * IntArray::full(dp, (m + n - 1) * m * m, d)
            */
            while (r2 < m) {
                int value = note_value(m, n, t, r1, r2, grid, dp);
                dp[(t * m + r1) * m + r2] = value;
                r2 = r2 + 1;
            }
            r1 = r1 + 1;
        }
        t = t + 1;
    }
    return dp[((m + n - 2) * m + m - 1) * m + m - 1];
}
