#include "array3_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib */
/*@ Extern
 (TwoPathMaximum : Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 (GridEntries : Z -> list (list Z) -> list Z)
 (GridPreviousValue : list (list (list Z)) -> Z -> Z -> Z -> Z)
 (Z::max : Z -> Z -> Z)
 (Z::min : Z -> Z -> Z)
 (GridDiagonalProgress : Z -> list Z -> list (list (list Z)) -> Z -> Z -> Z -> Prop)
*/
int P1004(int n, const int grid[][9], int dp[][10][10])
/*@ With (rows : list (list Z)) (initial : list (list (list Z)))
    Require 1 <= n && n <= 9 &&
      (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
        (0 <= rows[r][c] && rows[r][c] <= 30)) &&
      IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, initial)
    Ensure exists (table : list (list (list Z))),
      TwoPathMaximum(n@pre, GridEntries(n@pre, rows), n@pre, n@pre, n@pre, n@pre, __return) &&
      IntArray2::full(grid@pre, n@pre, 9, rows) * IntArray3::full(dp@pre, 2*n@pre+1, 10, 10, table)
*/
{
    /*@ Inv Assert
        exists (table : list (list (list Z))),
        n == n@pre && grid == grid@pre && dp == dp@pre &&
        1 <= n && n <= 9 && 2 <= step && step <= 2*n+1 &&
        (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
            (0 <= rows[r][c] && rows[r][c] <= 30)) &&
        GridDiagonalProgress(n, GridEntries(n, rows), table, step, 0, 0) &&
        IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
    */
    for (int step = 2; step <= 2 * n; ++step) {
        int lo = step > n ? step - n : 1;
        int hi = step <= n ? step - 1 : n;
        /*@ Inv Assert
            exists (table : list (list (list Z))),
            n == n@pre && grid == grid@pre && dp == dp@pre &&
            1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
            ((step > n && lo == step-n) || (step <= n && lo == 1)) &&
            ((step <= n && hi == step-1) || (step > n && hi == n)) &&
            lo <= first && first <= hi+1 &&
            (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                (0 <= rows[r][c] && rows[r][c] <= 30)) &&
            GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, 0) &&
            IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
        */
        for (int first = lo; first <= hi; ++first) {
            int first_col = step - first;
            /*@ Inv Assert
                exists (table : list (list (list Z))),
                n == n@pre && grid == grid@pre && dp == dp@pre &&
                1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
                ((step > n && lo == step-n) || (step <= n && lo == 1)) &&
                ((step <= n && hi == step-1) || (step > n && hi == n)) &&
                lo <= first && first <= hi && lo <= second && second <= hi+1 &&
                first_col == step-first &&
                (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                    (0 <= rows[r][c] && rows[r][c] <= 30)) &&
                GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, second) &&
                IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
            */
            for (int second = lo; second <= hi; ++second) {
                int second_col = step - second;
                int best = 0;
                if (first > 1 && second > 1)
                    best = dp[step - 1][first - 1][second - 1];
                /*@ Assert
                    exists (table : list (list (list Z))),
                    n == n@pre && grid == grid@pre && dp == dp@pre &&
                    1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
                    lo == Z::max(1, step-n) &&
                    hi == Z::min(n, step-1) &&
                    lo <= first && first <= hi && lo <= second && second <= hi &&
                    first_col == step-first && second_col == step-second &&
                    1 <= first && first <= n && 1 <= second && second <= n &&
                    1 <= first_col && first_col <= n && 1 <= second_col && second_col <= n &&
                    (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                        (0 <= rows[r][c] && rows[r][c] <= 30)) &&
                    GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, second) &&
                    best == GridPreviousValue(table, step-1, first-1, second-1) &&
                    IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
                */
                if (first > 1 && second_col > 1) {
                    int candidate = dp[step - 1][first - 1][second];
                    if (candidate > best) best = candidate;
                }
                /*@ Assert
                    exists (table : list (list (list Z))),
                    n == n@pre && grid == grid@pre && dp == dp@pre &&
                    1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
                    lo == Z::max(1, step-n) &&
                    hi == Z::min(n, step-1) &&
                    lo <= first && first <= hi && lo <= second && second <= hi &&
                    first_col == step-first && second_col == step-second &&
                    1 <= first && first <= n && 1 <= second && second <= n &&
                    1 <= first_col && first_col <= n && 1 <= second_col && second_col <= n &&
                    (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                        (0 <= rows[r][c] && rows[r][c] <= 30)) &&
                    GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, second) &&
                    best == Z::max(GridPreviousValue(table, step-1, first-1, second-1), GridPreviousValue(table, step-1, first-1, second)) &&
                    IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
                */
                if (first_col > 1 && second > 1) {
                    int candidate = dp[step - 1][first][second - 1];
                    if (candidate > best) best = candidate;
                }
                /*@ Assert
                    exists (table : list (list (list Z))),
                    n == n@pre && grid == grid@pre && dp == dp@pre &&
                    1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
                    lo == Z::max(1, step-n) &&
                    hi == Z::min(n, step-1) &&
                    lo <= first && first <= hi && lo <= second && second <= hi &&
                    first_col == step-first && second_col == step-second &&
                    1 <= first && first <= n && 1 <= second && second <= n &&
                    1 <= first_col && first_col <= n && 1 <= second_col && second_col <= n &&
                    (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                        (0 <= rows[r][c] && rows[r][c] <= 30)) &&
                    GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, second) &&
                    best == Z::max(Z::max(GridPreviousValue(table, step-1, first-1, second-1), GridPreviousValue(table, step-1, first-1, second)), GridPreviousValue(table, step-1, first, second-1)) &&
                    IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
                */
                if (first_col > 1 && second_col > 1) {
                    int candidate = dp[step - 1][first][second];
                    if (candidate > best) best = candidate;
                }
                /*@ Assert
                    exists (table : list (list (list Z))),
                    n == n@pre && grid == grid@pre && dp == dp@pre &&
                    1 <= n && n <= 9 && 2 <= step && step <= 2*n &&
                    lo == Z::max(1, step-n) &&
                    hi == Z::min(n, step-1) &&
                    lo <= first && first <= hi && lo <= second && second <= hi &&
                    first_col == step-first && second_col == step-second &&
                    1 <= first && first <= n && 1 <= second && second <= n &&
                    1 <= first_col && first_col <= n && 1 <= second_col && second_col <= n &&
                    (forall (r c : Z), (0 <= r && r < n && 0 <= c && c < n) =>
                        (0 <= rows[r][c] && rows[r][c] <= 30)) &&
                    GridDiagonalProgress(n, GridEntries(n, rows), table, step, first, second) &&
                    best == Z::max(Z::max(Z::max(GridPreviousValue(table, step-1, first-1, second-1), GridPreviousValue(table, step-1, first-1, second)), GridPreviousValue(table, step-1, first, second-1)), GridPreviousValue(table, step-1, first, second)) &&
                    IntArray2::full(grid, n, 9, rows) * IntArray3::full(dp, 2*n+1, 10, 10, table)
                */
                best += grid[first - 1][first_col - 1];
                if (first != second)
                    best += grid[second - 1][second_col - 1];
                dp[step][first][second] = best;
            }
        }
    }
    return dp[2 * n][n][n];
}
