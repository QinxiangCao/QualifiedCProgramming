#define MOD 998244353LL
#include "../../../../verification/array2_def.h"
/* CharArray predicates and strategies are built into the current verifier. */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8865.plant_lib */
/*@ Extern
    (PlantGardenRows : list Z -> Z -> Z -> list (list Z))
    (PlantGardenLayout : list Z -> list (list Z) -> Z -> Z -> Prop)
    (PlantCells : list (list Z) -> Z -> Z -> Prop)
    (PlantSpec : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (PlantRuns : list (list Z) -> list (list Z) -> list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (PlantUpper : list (list Z) -> Z -> Z -> Z -> Z)
    (PlantPrefix : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/

/* The scalar accessors preserve the whole matrix interface across accesses. */
int plant_read(int n, int m, int *table, int row, int col)
/*@ With (rows : list (list Z))
    Require 1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
      0 <= row && row < n && 0 <= col && col < m &&
      IntArray2::full(table, n, m, rows)
    Ensure __return == rows[row][col] && IntArray2::full(table, n, m, rows)
*/
{
    (void)n;
    return table[row * m + col];
}

void plant_write(int n, int m, int *table, int row, int col, int value)
/*@ With (rows : list (list Z))
    Require 1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
      0 <= row && row < n && 0 <= col && col < m &&
      IntArray2::full(table, n, m, rows)
    Ensure IntArray2::full(table, n, m,
      replace_Znth(row, replace_Znth(col, value, rows[row]), rows))
*/
{
    (void)n;
    table[row * m + col] = value;
}

void count_patterns(int n, int m, char *garden, int *rightward, int *downward,
                    long long *count_c, long long *count_f)
/*@ With (bytes : list Z) (r0 : list (list Z)) (d0 : list (list Z)) oldc oldf
    Require PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
      Zlength(r0) == n && Zlength(d0) == n &&
      (forall (x : Z), (0 <= x && x < n) =>
        (Zlength(r0[x]) == m && Zlength(d0[x]) == m)) &&
      1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
      PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r0) *
      IntArray2::full(downward, n, m, d0) *
      data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
    Ensure exists r d cc ff,
      0 <= cc && cc < 998244353 && 0 <= ff && ff < 998244353 &&
      PlantSpec(PlantGardenRows(bytes, n, m), n, m, 1, 1, cc, ff) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r) *
      IntArray2::full(downward, n, m, d) *
      data_at(count_c, long long, cc) * data_at(count_f, long long, ff)
*/
{
    /*@ Inv Assert exists r d,
      n == n@pre && m == m@pre && garden == garden@pre &&
      rightward == rightward@pre && downward == downward@pre &&
      count_c == count_c@pre && count_f == count_f@pre &&
      1 <= n && n <= 1000 && 1 <= m && m <= 1000 && -1 <= i && i < n &&
      PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
      PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
      PlantRuns(PlantGardenRows(bytes, n, m), r, d, n, m, i, m - 1) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r) *
      IntArray2::full(downward, n, m, d) *
      data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
    */
    for (int i = n - 1; i >= 0; i = i - 1)
        /*@ Inv Assert exists r d,
          n == n@pre && m == m@pre && garden == garden@pre &&
          rightward == rightward@pre && downward == downward@pre &&
          count_c == count_c@pre && count_f == count_f@pre &&
          1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
          0 <= i && i < n && -1 <= j && j < m &&
          (0 <= j => 0 <= i * (m + 1) + j && i * (m + 1) + j < n * (m + 1)) &&
          (0 <= j && j + 1 < m => 0 <= i * (m + 1) + (j + 1) &&
            i * (m + 1) + (j + 1) < n * (m + 1)) &&
          (0 <= j && i + 1 < n => 0 <= (i + 1) * (m + 1) + j &&
            (i + 1) * (m + 1) + j < n * (m + 1)) &&
          (i + 1 < n => (i + 2) * (m + 1) <= n * (m + 1)) &&
          PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
          PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
          PlantRuns(PlantGardenRows(bytes, n, m), r, d, n, m, i, j) &&
          CharArray::full(garden, n * (m + 1), bytes) *
          IntArray2::full(rightward, n, m, r) *
          IntArray2::full(downward, n, m, d) *
          data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
        */
        for (int j = m - 1; j >= 0; j = j - 1) {
            plant_write(n, m, rightward, i, j, 0);
            plant_write(n, m, downward, i, j, 0);
            if (garden[i * (m + 1) + j] == '0') {
                if (j + 1 < m && garden[i * (m + 1) + (j + 1)] == '0')
                    plant_write(n, m, rightward, i, j,
                        plant_read(n, m, rightward, i, j + 1) + 1);
                if (i + 1 < n && garden[(i + 1) * (m + 1) + j] == '0')
                    plant_write(n, m, downward, i, j,
                        plant_read(n, m, downward, i + 1, j) + 1);
            }
        }
    long long total_c = 0, total_f = 0;
    /*@ Inv Assert exists r d,
      n == n@pre && m == m@pre && garden == garden@pre &&
      rightward == rightward@pre && downward == downward@pre &&
      count_c == count_c@pre && count_f == count_f@pre &&
      1 <= n && n <= 1000 && 1 <= m && m <= 1000 && 0 <= j && j <= m &&
      0 <= total_c && total_c < 998244353 && 0 <= total_f && total_f < 998244353 &&
      PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
      PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
      PlantRuns(PlantGardenRows(bytes, n, m), r, d, n, m, -1, m - 1) &&
      PlantPrefix(PlantGardenRows(bytes, n, m), n, m, j, 0, total_c, total_f) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r) *
      IntArray2::full(downward, n, m, d) *
      data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
    */
    for (int j = 0; j < m; j = j + 1) {
        long long upper = 0;
        /*@ Inv Assert exists r d,
          n == n@pre && m == m@pre && garden == garden@pre &&
          rightward == rightward@pre && downward == downward@pre &&
          count_c == count_c@pre && count_f == count_f@pre &&
          1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
          0 <= j && j < m && 0 <= i && i <= n &&
          (i < n => 0 <= i * (m + 1) + j && i * (m + 1) + j < n * (m + 1)) &&
          (2 <= i => 0 <= (i - 1) * (m + 1) + j &&
            (i - 1) * (m + 1) + j < n * (m + 1)) &&
          (i < n => (i + 1) * (m + 1) <= n * (m + 1)) &&
          (2 <= i => 0 <= (i - 1) * (m + 1) &&
            i * (m + 1) <= n * (m + 1)) &&
          0 <= total_c && total_c < 998244353 && 0 <= total_f && total_f < 998244353 &&
          0 <= upper && upper < 998244353 &&
          upper == PlantUpper(PlantGardenRows(bytes, n, m), m, i - 1, j) % 998244353 &&
          PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
          PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
          PlantRuns(PlantGardenRows(bytes, n, m), r, d, n, m, -1, m - 1) &&
          PlantPrefix(PlantGardenRows(bytes, n, m), n, m, j, i, total_c, total_f) &&
          CharArray::full(garden, n * (m + 1), bytes) *
          IntArray2::full(rightward, n, m, r) *
          IntArray2::full(downward, n, m, d) *
          data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
        */
        for (int i = 0; i < n; i = i + 1) {
            if (garden[i * (m + 1) + j] == '1') {
                upper = 0;
                continue;
            }
            if (i >= 2 && garden[(i - 1) * (m + 1) + j] == '0')
                upper = (upper + plant_read(n, m, rightward, i - 2, j)) % MOD;
            long long pairs = upper * plant_read(n, m, rightward, i, j) % MOD;
            total_c = (total_c + pairs) % MOD;
            total_f = (total_f + pairs * plant_read(n, m, downward, i, j)) % MOD;
        }
    }
    *count_c = total_c;
    *count_f = total_f;
}
void plant_solve(int n, int m, int c_scale, int f_scale,
                 char *garden, int *rightward, int *downward,
                 long long *count_c, long long *count_f)
/*@ With (bytes : list Z) (r0 : list (list Z)) (d0 : list (list Z)) oldc oldf
    Require PlantGardenLayout(bytes, PlantGardenRows(bytes, n, m), n, m) &&
      Zlength(r0) == n && Zlength(d0) == n &&
      (forall (x : Z), (0 <= x && x < n) =>
        (Zlength(r0[x]) == m && Zlength(d0[x]) == m)) &&
      1 <= n && n <= 1000 && 1 <= m && m <= 1000 &&
      0 <= c_scale && c_scale <= 1 && 0 <= f_scale && f_scale <= 1 &&
      PlantCells(PlantGardenRows(bytes, n, m), n, m) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r0) *
      IntArray2::full(downward, n, m, d0) *
      data_at(count_c, long long, oldc) * data_at(count_f, long long, oldf)
    Ensure exists r d cc ff,
      0 <= cc && cc < 998244353 && 0 <= ff && ff < 998244353 &&
      PlantSpec(PlantGardenRows(bytes, n, m), n, m, c_scale, f_scale, cc, ff) &&
      CharArray::full(garden, n * (m + 1), bytes) *
      IntArray2::full(rightward, n, m, r) *
      IntArray2::full(downward, n, m, d) *
      data_at(count_c, long long, cc) * data_at(count_f, long long, ff)
*/
{
    count_patterns(n, m, garden, rightward, downward, count_c, count_f);
    *count_c = c_scale * (*count_c);
    *count_f = f_scale * (*count_f);
}
