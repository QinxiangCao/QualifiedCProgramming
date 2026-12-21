#include "../../../../../verification/verification_stdlib.h"
#include "../../../../../verification/verification_list.h"
#include "../../../../../verification/int_array_def.h"
#include "../../../../../verification/array2_def.h"

/*@ Extern
      (BinomialDivisibleCount : Z -> Z -> Z -> Z)
      (BinomialTable : Z -> Z -> list (list Z) -> Prop)
      (RollingBinomialResidues : Z -> Z -> Z -> Z -> list Z -> Prop)
      (BinomialPrefix : Z -> Z -> Z -> list Z -> Prop)
      (concat : {A} -> list (list A) -> list A)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan.binomial_lib */

void combination_table(int k, int *row, int prefix[][2001])
/*@ With (initial_table : list (list Z))
    Require 2 <= k && k <= 21 &&
      IntArray::undef_full(row, 2000 + 1) *
      IntArray2::full(prefix, 2001, 2001, initial_table)
    Ensure exists (r : list Z) (table : list (list Z)),
      BinomialTable(k, 2000, table) &&
      (forall a b, 0 <= a && a <= 2000 && 0 <= b && b <= 2000 =>
        0 <= Znth(b, Znth(a, table, nil), 0) &&
        Znth(b, Znth(a, table, nil), 0) <= 4004001) &&
      IntArray::full(row, 2000 + 1, r) *
      IntArray2::full(prefix, 2000 + 1, 2000 + 1, table)
*/
{
    int width = 2000 + 1;
    int j = 0;
    /*@ Inv Assert exists (rs : list Z) (ps : list (list Z)),
      k == k@pre && row == row@pre && prefix == prefix@pre &&
      2 <= k && k <= 21 &&
      width == 2000 + 1 && 0 <= j && j <= width &&
      (forall c, 0 <= c && c < j => Znth(c, rs, 0) == 0 && Znth(c, Znth(0, ps, nil), 0) == 0) &&
      IntArray::seg(row, 0, j, rs) * IntArray::undef_seg(row, j, width) *
      IntArray2::full(prefix, width, width, ps)
      by array_length
    */
    while (j < width) {
        row[j] = 0;
        prefix[0][j] = 0;
        j = j + 1;
    }
    row[0] = 1;
    int i = 1;
    /*@ Inv Assert exists (rs : list Z) (ps : list (list Z)),
      k == k@pre && row == row@pre && prefix == prefix@pre &&
      2 <= k && k <= 21 &&
      width == 2000 + 1 && j == width && 1 <= i && i <= width &&
      0 <= i * width && i * width <= width * width &&
      RollingBinomialResidues(k, i, width, 2000, rs) &&
      (forall c, 0 <= c && c < width => 0 <= Znth(c, rs, 0) && Znth(c, rs, 0) < k) &&
      BinomialPrefix(k, width, i * width, concat(ps)) &&
      (forall p, 0 <= p && p < i * width => 0 <= Znth(p, concat(ps), 0) && Znth(p, concat(ps), 0) <= 4004001) &&
      IntArray::full(row, width, rs) *
      IntArray2::full(prefix, width, width, ps)
      by array_length
    */
    while (i <= 2000) {
        j = 2000;
        /*@ Inv Assert exists (rs : list Z) (ps : list (list Z)),
          k == k@pre && row == row@pre && prefix == prefix@pre &&
          2 <= k && k <= 21 &&
          width == 2000 + 1 && 1 <= i && i <= 2000 && 0 <= j && j <= 2000 &&
          0 <= i * width && i * width < width * width &&
          RollingBinomialResidues(k, i, width, j, rs) &&
          (forall c, 0 <= c && c < width => 0 <= Znth(c, rs, 0) && Znth(c, rs, 0) < k) &&
          BinomialPrefix(k, width, i * width, concat(ps)) &&
          (forall p, 0 <= p && p < i * width => 0 <= Znth(p, concat(ps), 0) && Znth(p, concat(ps), 0) <= 4004001) &&
          IntArray::full(row, width, rs) *
          IntArray2::full(prefix, width, width, ps)
          by array_length
        */
        while (j > 0) {
            row[j] = (row[j] + row[j - 1]) % k;
            j = j - 1;
        }
        prefix[i][0] = 0;
        j = 1;
        /*@ Inv Assert exists (rs : list Z) (ps : list (list Z)),
          k == k@pre && row == row@pre && prefix == prefix@pre &&
          2 <= k && k <= 21 &&
          width == 2000 + 1 && 1 <= i && i <= 2000 && 1 <= j && j <= width &&
          0 <= i * width && i * width + width <= width * width &&
          0 <= i * width + j && i * width + j <= width * width &&
          0 <= (i - 1) * width + j && (i - 1) * width + j < i * width + j &&
          0 <= i * width + j - 1 && i * width + j - 1 < i * width + j &&
          0 <= (i - 1) * width + j - 1 && (i - 1) * width + j - 1 < i * width + j &&
          RollingBinomialResidues(k, i, width, 0, rs) &&
          (forall c, 0 <= c && c < width => 0 <= Znth(c, rs, 0) && Znth(c, rs, 0) < k) &&
          BinomialPrefix(k, width, i * width + j, concat(ps)) &&
          (forall p, 0 <= p && p < i * width + j => 0 <= Znth(p, concat(ps), 0) && Znth(p, concat(ps), 0) <= 4004001) &&
          IntArray::full(row, width, rs) *
          IntArray2::full(prefix, width, width, ps)
          by array_length
        */
        while (j <= 2000) {
            int count = prefix[i - 1][j]
                      + prefix[i][j - 1]
                      - prefix[i - 1][j - 1];
            if (j <= i && row[j] == 0) {
                count = count + 1;
            }
            prefix[i][j] = count;
            j = j + 1;
        }
        i = i + 1;
    }
}

int combination_query(int n, int m, int prefix[][2001])
/*@ With (k : Z) (table : list (list Z))
    Require 0 <= n && n <= 2000 &&
      0 <= m && m <= 2000 && 2 <= k && k <= 21 &&
      BinomialTable(k, 2000, table) &&
      (forall a b, 0 <= a && a <= 2000 && 0 <= b && b <= 2000 =>
        0 <= Znth(b, Znth(a, table, nil), 0) &&
        Znth(b, Znth(a, table, nil), 0) <= 4004001) &&
      IntArray2::full(prefix, 2000 + 1, 2000 + 1, table)
    Ensure __return == BinomialDivisibleCount(k, n, m) &&
      IntArray2::full(prefix, 2000 + 1, 2000 + 1, table)
*/
{
    return prefix[n][m] /*@ by array_length */;
}
