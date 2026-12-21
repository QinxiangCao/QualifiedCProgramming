#include "../../../../QCP_demos_LLM/simple_arith/abs.c"
#include "../../../../verification/int_array_def.h"
#include "../../../../verification/array2_def.h"

/*@ Extern
    (Zabs : Z -> Z)
    (mono_inc : list Z -> Prop)
    (VerticalScore : list (list Z) -> list Z -> Z -> Z -> Z)
    (HorizontalScore : list (list Z) -> list Z -> Z -> Z -> Z -> Z)
    (SubmatrixSpec : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Prop)
    (ColumnsMinimum : list (list Z) -> list Z -> Z -> Z -> Z -> Prop)
    (ColumnTable : list (list Z) -> list Z -> list Z -> Z -> Z -> Z -> Prop)
    (ColumnPredecessorMinimum : list (list Z) -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (ColumnAnswerMinimum : list Z -> Z -> Z -> Z -> Z -> Prop)
    (RowPrefixMinimum : list (list Z) -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (RowSuccessorPrefix : list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import AUXLib.MonotonicList */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2258.submatrix_revision_lib */

int submatrix_columns(int *a, int n, int m, int r, int c, int *rows,
                      int *vertical, int horizontal[][16], int *dp)
/*@ With (g: list (list Z)) (rs0: list Z) (vv0: list Z)
         (hh0: list (list Z)) (dd0: list Z)
    Require 1 <= n && n <= 16 && 1 <= m && m <= 16 &&
      1 <= r && r <= n && 1 <= c && c <= m &&
      (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
        (1 <= g[p][q] && g[p][q] <= 1000)) &&
      mono_inc(rs0) &&
      (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&

      Zlength(g) == n &&
      (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
      Zlength(hh0) == m &&
      (forall (p: Z), (0 <= p && p < m) => (Zlength(hh0[p]) == 16)) &&
      IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
      IntArray::full(vertical, m, vv0) *
      IntArray2::full(horizontal, m, 16, hh0) *
      IntArray::full(dp, 272, dd0)
    Ensure exists vv hh dd,
      ColumnsMinimum(g, rs0, m, c, __return) &&
      0 <= __return && __return <= 480000 &&
      Zlength(g) == n &&
      (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
      Zlength(hh) == m &&
      (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
      IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
      IntArray::full(vertical, m, vv) *
      IntArray2::full(horizontal, m, 16, hh) *
      IntArray::full(dp, 272, dd)
*/
{
    int x = 0;
    /*@ Inv Assert
        exists vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs0) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
        0 <= x && x <= m &&
        (forall (p: Z), (0 <= p && p < x) =>
          (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (x < m) {
        int sum = 0;
        int k = 1;
        /*@ Inv Assert
            exists vv hh dd,
            a == a@pre && n == n@pre && m == m@pre &&
            r == r@pre && c == c@pre && rows == rows@pre &&
            vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
            1 <= n && n <= 16 && 1 <= m && m <= 16 &&
            1 <= r && r <= n && 1 <= c && c <= m &&
            (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
              (1 <= g[p][q] && g[p][q] <= 1000)) &&
            mono_inc(rs0) &&
            (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
            0 <= x && x < m && 1 <= k && k <= r &&
            0 <= sum && sum <= 999 * (k - 1) &&
            sum == VerticalScore(g, rs0, k, x) &&
            (forall (p: Z), (0 <= p && p < x) =>
              (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
            Zlength(g) == n &&
            (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
            Zlength(hh) == m &&
            (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
            IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
            IntArray::full(vertical, m, vv) *
            IntArray2::full(horizontal, m, 16, hh) *
            IntArray::full(dp, 272, dd) by array_length
        */
        while (k < r) {
            int first_value = a[rows[k] * m + x];
            /*@ Assert
                exists vv hh dd,
                a == a@pre && n == n@pre && m == m@pre &&
                r == r@pre && c == c@pre && rows == rows@pre &&
                vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
                1 <= n && n <= 16 && 1 <= m && m <= 16 &&
                1 <= r && r <= n && 1 <= c && c <= m &&
                (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
                  (1 <= g[p][q] && g[p][q] <= 1000)) &&
                mono_inc(rs0) &&
                (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
                0 <= x && x < m && 1 <= k && k < r &&
                0 <= sum && sum <= 999 * (k - 1) &&
                sum == VerticalScore(g, rs0, k, x) &&
                (forall (p: Z), (0 <= p && p < x) =>
                  (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
                first_value == g[rs0[k]][x] &&
                Zlength(g) == n &&
                (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
                Zlength(hh) == m &&
                (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
                IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
                IntArray::full(vertical, m, vv) *
                IntArray2::full(horizontal, m, 16, hh) *
                IntArray::full(dp, 272, dd) by array_length
            */
            int second_value = a[rows[k - 1] * m + x];
            int d = first_value - second_value;
            sum = sum + abs(d);
            k = k + 1;
        }
        vertical[x] = sum;
        x = x + 1;
    }
    x = 0;
    /*@ Inv Assert
        exists vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs0) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
        0 <= x && x <= m &&
        (forall (p: Z), (0 <= p && p < m) =>
          (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
        (forall (p: Z) (q: Z),
          (0 <= p && p < q && q < m && (p < x)) =>
          (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
           0 <= hh[p][q] && hh[p][q] <= 16000)) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (x < m) {
        int y = x + 1;
        /*@ Inv Assert
            exists vv hh dd,
            a == a@pre && n == n@pre && m == m@pre &&
            r == r@pre && c == c@pre && rows == rows@pre &&
            vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
            1 <= n && n <= 16 && 1 <= m && m <= 16 &&
            1 <= r && r <= n && 1 <= c && c <= m &&
            (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
              (1 <= g[p][q] && g[p][q] <= 1000)) &&
            mono_inc(rs0) &&
            (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
            0 <= x && x < m && x + 1 <= y && y <= m &&
            (forall (p: Z), (0 <= p && p < m) =>
              (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
            (forall (p: Z) (q: Z),
              (0 <= p && p < q && q < m && (p < x || (p == x && q < y))) =>
              (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
               0 <= hh[p][q] && hh[p][q] <= 16000)) &&
            Zlength(g) == n &&
            (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
            Zlength(hh) == m &&
            (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
            IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
            IntArray::full(vertical, m, vv) *
            IntArray2::full(horizontal, m, 16, hh) *
            IntArray::full(dp, 272, dd) by array_length
        */
        while (y < m) {
            int sum = 0;
            int k = 0;
            /*@ Inv Assert
                exists vv hh dd,
                a == a@pre && n == n@pre && m == m@pre &&
                r == r@pre && c == c@pre && rows == rows@pre &&
                vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
                1 <= n && n <= 16 && 1 <= m && m <= 16 &&
                1 <= r && r <= n && 1 <= c && c <= m &&
                (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
                  (1 <= g[p][q] && g[p][q] <= 1000)) &&
                mono_inc(rs0) &&
                (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
                0 <= x && x < y && y < m && 0 <= k && k <= r &&
                0 <= sum && sum <= 999 * k &&
                sum == HorizontalScore(g, rs0, k, x, y) &&
                (forall (p: Z), (0 <= p && p < m) =>
                  (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
                (forall (p: Z) (q: Z),
                  (0 <= p && p < q && q < m && (p < x || (p == x && q < y))) =>
                  (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
                   0 <= hh[p][q] && hh[p][q] <= 16000)) &&
                Zlength(g) == n &&
                (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
                Zlength(hh) == m &&
                (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
                IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
                IntArray::full(vertical, m, vv) *
                IntArray2::full(horizontal, m, 16, hh) *
                IntArray::full(dp, 272, dd) by array_length
            */
            while (k < r) {
                int first_value = a[rows[k] * m + x];
                /*@ Assert
                    exists vv hh dd,
                    a == a@pre && n == n@pre && m == m@pre &&
                    r == r@pre && c == c@pre && rows == rows@pre &&
                    vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
                    1 <= n && n <= 16 && 1 <= m && m <= 16 &&
                    1 <= r && r <= n && 1 <= c && c <= m &&
                    (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
                      (1 <= g[p][q] && g[p][q] <= 1000)) &&
                    mono_inc(rs0) &&
                    (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
                    0 <= x && x < y && y < m && 0 <= k && k < r &&
                    0 <= sum && sum <= 999 * k &&
                    sum == HorizontalScore(g, rs0, k, x, y) &&
                    (forall (p: Z), (0 <= p && p < m) =>
                      (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
                    (forall (p: Z) (q: Z),
                      (0 <= p && p < q && q < m && (p < x || (p == x && q < y))) =>
                      (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
                       0 <= hh[p][q] && hh[p][q] <= 16000)) &&
                    first_value == g[rs0[k]][x] &&
                    Zlength(g) == n &&
                    (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
                    Zlength(hh) == m &&
                    (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
                    IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
                    IntArray::full(vertical, m, vv) *
                    IntArray2::full(horizontal, m, 16, hh) *
                    IntArray::full(dp, 272, dd) by array_length
                */
                int second_value = a[rows[k] * m + y];
                int d = first_value - second_value;
                sum = sum + abs(d);
                k = k + 1;
            }
            horizontal[x][y] = sum;
            y = y + 1;
        }
        x = x + 1;
    }
    x = 0;
    /*@ Inv Assert
        exists vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs0) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
        0 <= x && x <= m &&
        (forall (p: Z), (0 <= p && p < m) =>
          (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
        (forall (p: Z) (q: Z), (0 <= p && p < q && q < m) =>
          (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
           0 <= hh[p][q] && hh[p][q] <= 16000)) &&
        ColumnTable(g, rs0, dd, m, 1, x) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (x < m) {
        dp[m + x] = vertical[x];
        x = x + 1;
    }
    int k = 2;
    /*@ Inv Assert
        exists vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs0) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
        2 <= k && k <= c + 1 && 0 <= x && x <= m &&
        (forall (p: Z), (0 <= p && p < m) =>
          (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
        (forall (p: Z) (q: Z), (0 <= p && p < q && q < m) =>
          (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
           0 <= hh[p][q] && hh[p][q] <= 16000)) &&
        ColumnTable(g, rs0, dd, m, k, 0) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (k <= c) {
        int y = 0;
        /*@ Inv Assert
            exists vv hh dd,
            a == a@pre && n == n@pre && m == m@pre &&
            r == r@pre && c == c@pre && rows == rows@pre &&
            vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
            1 <= n && n <= 16 && 1 <= m && m <= 16 &&
            1 <= r && r <= n && 1 <= c && c <= m &&
            (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
              (1 <= g[p][q] && g[p][q] <= 1000)) &&
            mono_inc(rs0) &&
            (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
            2 <= k && k <= c && 0 <= y && y <= m && 0 <= x && x <= m &&
            (forall (p: Z), (0 <= p && p < m) =>
              (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
            (forall (p: Z) (q: Z), (0 <= p && p < q && q < m) =>
              (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
               0 <= hh[p][q] && hh[p][q] <= 16000)) &&
            ColumnTable(g, rs0, dd, m, k, y) &&
            Zlength(g) == n &&
            (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
            Zlength(hh) == m &&
            (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
            IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
            IntArray::full(vertical, m, vv) *
            IntArray2::full(horizontal, m, 16, hh) *
            IntArray::full(dp, 272, dd) by array_length
        */
        while (y < m) {
            int best = 1000000;
            x = 0;
            /*@ Inv Assert
                exists vv hh dd,
                a == a@pre && n == n@pre && m == m@pre &&
                r == r@pre && c == c@pre && rows == rows@pre &&
                vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
                1 <= n && n <= 16 && 1 <= m && m <= 16 &&
                1 <= r && r <= n && 1 <= c && c <= m &&
                (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
                  (1 <= g[p][q] && g[p][q] <= 1000)) &&
                mono_inc(rs0) &&
                (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
                2 <= k && k <= c && 0 <= y && y < m &&
                0 <= x && x <= y && 0 <= best && best <= 1000000 &&
                (forall (p: Z), (0 <= p && p < m) =>
                  (vv[p] == VerticalScore(g, rs0, r, p) && 0 <= vv[p] && vv[p] <= 16000)) &&
                (forall (p: Z) (q: Z), (0 <= p && p < q && q < m) =>
                  (hh[p][q] == HorizontalScore(g, rs0, r, p, q) &&
                   0 <= hh[p][q] && hh[p][q] <= 16000)) &&
                ColumnTable(g, rs0, dd, m, k, y) &&
                ColumnPredecessorMinimum(g, rs0, dd, m, k, y, x, best) &&
                Zlength(g) == n &&
                (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
                Zlength(hh) == m &&
                (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
                IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
                IntArray::full(vertical, m, vv) *
                IntArray2::full(horizontal, m, 16, hh) *
                IntArray::full(dp, 272, dd) by array_length
            */
            while (x < y) {
                int candidate = dp[(k - 1) * m + x] +
                                horizontal[x][y] + vertical[y];
                if (candidate < best)
                    best = candidate;
                x = x + 1;
            }
            dp[k * m + y] = best;
            y = y + 1;
        }
        k = k + 1;
    }
    int answer = 1000000;
    x = 0;
    /*@ Inv Assert
        exists vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs0) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs0[p] && rs0[p] < n)) &&
        k == c + 1 && 0 <= x && x <= m && 0 <= answer && answer <= 1000000 &&
        ColumnTable(g, rs0, dd, m, c + 1, 0) &&
        ColumnAnswerMinimum(dd, m, c, x, answer) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (x < m) {
        if (dp[c * m + x] < answer)
            answer = dp[c * m + x];
        x = x + 1;
    }
    return answer /*@ by array_length */;
}

int submatrix(int *a, int n, int m, int r, int c, int *rows,
              int *vertical, int horizontal[][16], int *dp)
/*@ With (g: list (list Z)) (rs0: list Z) (vv0: list Z)
         (hh0: list (list Z)) (dd0: list Z)
    Require 1 <= n && n <= 16 && 1 <= m && m <= 16 &&
      1 <= r && r <= n && 1 <= c && c <= m &&
      (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
        (1 <= g[p][q] && g[p][q] <= 1000)) &&

      Zlength(g) == n &&
      (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
      Zlength(hh0) == m &&
      (forall (p: Z), (0 <= p && p < m) => (Zlength(hh0[p]) == 16)) &&
      IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs0) *
      IntArray::full(vertical, m, vv0) *
      IntArray2::full(horizontal, m, 16, hh0) *
      IntArray::full(dp, 272, dd0)
    Ensure exists rs vv hh dd,
      SubmatrixSpec(g, n, m, r, c, __return) &&
      0 <= __return && __return <= 480000 &&
      Zlength(g) == n &&
      (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
      Zlength(hh) == m &&
      (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
      IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs) *
      IntArray::full(vertical, m, vv) *
      IntArray2::full(horizontal, m, 16, hh) *
      IntArray::full(dp, 272, dd)
*/
{
    int k = 0;
    /*@ Inv Assert
        exists rs vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        0 <= k && k <= r &&
        (forall (p: Z), (0 <= p && p < k) => (rs[p] == p)) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (k < r) {
        rows[k] = k;
        k = k + 1;
    }
    int answer = 1000000;
    int more = 1;
    /*@ Inv Assert
        exists rs vv hh dd,
        a == a@pre && n == n@pre && m == m@pre &&
        r == r@pre && c == c@pre && rows == rows@pre &&
        vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
        1 <= n && n <= 16 && 1 <= m && m <= 16 &&
        1 <= r && r <= n && 1 <= c && c <= m &&
        (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
          (1 <= g[p][q] && g[p][q] <= 1000)) &&
        mono_inc(rs) &&
        (forall (p: Z), (0 <= p && p < r) => (0 <= rs[p] && rs[p] < n)) &&
        k == r && 0 <= answer && answer <= 1000000 &&
        ((more == 1 && RowPrefixMinimum(g, rs, n, m, r, c, 0, answer)) ||
         (more == 0 && SubmatrixSpec(g, n, m, r, c, answer))) &&
        Zlength(g) == n &&
        (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
        Zlength(hh) == m &&
        (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
        IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs) *
        IntArray::full(vertical, m, vv) *
        IntArray2::full(horizontal, m, 16, hh) *
        IntArray::full(dp, 272, dd) by array_length
    */
    while (more != 0) {
        int value = submatrix_columns(a, n, m, r, c, rows,
                                      vertical, horizontal, dp);
        if (value < answer)
            answer = value;
        int pivot = r - 1;
        /*@ Inv Assert
            exists rs vv hh dd,
            a == a@pre && n == n@pre && m == m@pre &&
            r == r@pre && c == c@pre && rows == rows@pre &&
            vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
            1 <= n && n <= 16 && 1 <= m && m <= 16 &&
            1 <= r && r <= n && 1 <= c && c <= m &&
            (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
              (1 <= g[p][q] && g[p][q] <= 1000)) &&
            mono_inc(rs) &&
            (forall (p: Z), (0 <= p && p < r) => (0 <= rs[p] && rs[p] < n)) &&
            k == r && -1 <= pivot && pivot < r && more == 1 &&
            0 <= value && value <= 480000 &&
            0 <= answer && answer <= 1000000 &&
            RowPrefixMinimum(g, rs, n, m, r, c, 1, answer) &&
            (forall (p: Z), (pivot < p && p < r) => (rs[p] == n - r + p)) &&
            Zlength(g) == n &&
            (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
            Zlength(hh) == m &&
            (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
            IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs) *
            IntArray::full(vertical, m, vv) *
            IntArray2::full(horizontal, m, 16, hh) *
            IntArray::full(dp, 272, dd) by array_length
        */
        while (pivot >= 0 && rows[pivot] == n - r + pivot)
            pivot = pivot - 1;
        if (pivot < 0) {
            more = 0;
        } else {
            rows[pivot] = rows[pivot] + 1;
            int next_row = pivot + 1;
            /*@ Inv Assert
                exists old rs vv hh dd,
                a == a@pre && n == n@pre && m == m@pre &&
                r == r@pre && c == c@pre && rows == rows@pre &&
                vertical == vertical@pre && horizontal == horizontal@pre && dp == dp@pre &&
                1 <= n && n <= 16 && 1 <= m && m <= 16 &&
                1 <= r && r <= n && 1 <= c && c <= m &&
                (forall (p: Z) (q: Z), (0 <= p && p < n && 0 <= q && q < m) =>
                  (1 <= g[p][q] && g[p][q] <= 1000)) &&
                mono_inc(rs) &&
                (forall (p: Z), (0 <= p && p < r) => (0 <= rs[p] && rs[p] < n)) &&
                k == r && 0 <= pivot && pivot < r && pivot + 1 <= next_row && next_row <= r &&
                0 <= value && value <= 480000 &&
                more == 1 && 0 <= answer && answer <= 1000000 &&
                RowPrefixMinimum(g, old, n, m, r, c, 1, answer) &&
                RowSuccessorPrefix(old, rs, n, r, pivot, next_row) &&
                Zlength(g) == n &&
                (forall (p: Z), (0 <= p && p < n) => (Zlength(g[p]) == m)) &&
                Zlength(hh) == m &&
                (forall (p: Z), (0 <= p && p < m) => (Zlength(hh[p]) == 16)) &&
                IntArray2::full(a, n, m, g) * IntArray::full(rows, r, rs) *
                IntArray::full(vertical, m, vv) *
                IntArray2::full(horizontal, m, 16, hh) *
                IntArray::full(dp, 272, dd) by array_length
            */
            while (next_row < r) {
                rows[next_row] = rows[next_row - 1] + 1;
                next_row = next_row + 1;
            }
        }
    }
    return answer /*@ by array_length */;
}
