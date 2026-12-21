#include "../../../Codeforces/array2_ext_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib */
/*@ Extern
    (BinomialRectangleCount : Z -> Z -> Z -> Z -> Prop)
    (PascalRectanglePrefix : Z -> Z -> Z -> Z -> list (list (option Z)) -> list (list (option Z)) -> Prop)
*/
/* The work matrices have stride 2001. Only the first limit + 1 rows and
   columns are used; unused columns need not hold initialized values. */
void P2822_prepare(int limit, int k, int choose_mod[][2001], int prefix[][2001])
/*@ With (initial_coeff initial_counts : list (list (option Z)))
    Require
      0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
      IntArray2::mixed_full(choose_mod, limit + 1, 2001, initial_coeff) *
      IntArray2::mixed_full(prefix, limit + 1, 2001, initial_counts)
    Ensure exists coeff counts,
      PascalRectanglePrefix(limit, k, limit + 1, 0, coeff, counts) &&
      IntArray2::mixed_full(choose_mod, limit + 1, 2001, coeff) *
      IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
*/
{
    /*@ Inv Assert
      exists coeff counts,
        limit == limit@pre && k == k@pre &&
        choose_mod == choose_mod@pre && prefix == prefix@pre &&
        0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
        0 <= i && i <= limit + 1 &&
        PascalRectanglePrefix(limit, k, i, 0, coeff, counts) &&
        IntArray2::mixed_full(choose_mod, limit + 1, 2001, coeff) *
        IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
    */
    for (int i = 0; i <= limit; ++i) {
        /*@ Inv Assert
          exists coeff counts,
            limit == limit@pre && k == k@pre &&
            choose_mod == choose_mod@pre && prefix == prefix@pre &&
            0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
            0 <= i && i <= limit && 0 <= j && j <= limit + 1 &&
            PascalRectanglePrefix(limit, k, i, j, coeff, counts) &&
            IntArray2::mixed_full(choose_mod, limit + 1, 2001, coeff) *
            IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
        */
        for (int j = 0; j <= limit; ++j) {
            int value = 0;
            if (j <= i) {
                if (j == 0 || j == i)
                    value = 1;
                else
                    value = (choose_mod[i - 1][j - 1]
                           + choose_mod[i - 1][j]) % k;
            }
            choose_mod[i][j] = value;
            int count = 0;
            if (j <= i && value == 0)
                count = 1;
            if (i > 0)
                count += prefix[i - 1][j];
            if (j > 0)
                count += prefix[i][j - 1];
            if (i > 0 && j > 0)
                count -= prefix[i - 1][j - 1];
            prefix[i][j] = count;
        }
    }
}
int P2822_query(int n, int m, int limit, const int prefix[][2001])
/*@ With (counts : list (list (option Z))) (k : Z)
    Require
      0 <= limit && limit <= 2000 && 0 <= n && n <= limit &&
      0 <= m && m <= limit && 2 <= k && k <= 21 &&
      (forall r c, (0 <= r && r <= limit && 0 <= c && c <= limit) =>
         (Array2::mixed_def(counts[r], c) &&
          BinomialRectangleCount(r, c, k, Array2::mixed_val(counts[r], c)))) &&
      IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
    Ensure
      BinomialRectangleCount(n, m, k, __return) &&
      IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
*/
{
    return prefix[n][m];
}

/* Prepare the tables and answer one query. For multiple queries, prepare once
   and use P2822_query for each pair of bounds. */
int P2822(int n, int m, int limit, int k, int choose_mod[][2001], int prefix[][2001])
/*@ With (initial_coeff initial_counts : list (list (option Z)))
    Require
      0 <= limit && limit <= 2000 && 0 <= n && n <= limit &&
      0 <= m && m <= limit && 2 <= k && k <= 21 &&
      IntArray2::mixed_full(choose_mod, limit + 1, 2001, initial_coeff) *
      IntArray2::mixed_full(prefix, limit + 1, 2001, initial_counts)
    Ensure exists coeff counts,
      BinomialRectangleCount(n, m, k, __return) &&
      PascalRectanglePrefix(limit, k, limit + 1, 0, coeff, counts) &&
      IntArray2::mixed_full(choose_mod, limit + 1, 2001, coeff) *
      IntArray2::mixed_full(prefix, limit + 1, 2001, counts)
*/
{
    P2822_prepare(limit, k, choose_mod, prefix);
    return prefix[n][m];
}
