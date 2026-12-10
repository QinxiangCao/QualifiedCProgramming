/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib */
/*@ Extern Coq
    (BinomialRectangleCount : Z -> Z -> Z -> Z -> Prop)
    (PascalPrefixTable : Z -> Z -> Z -> list Z -> list Z -> Prop)
*/
/* NOIP 2016 P2822: Pascal residues and two-dimensional prefix counts. */
void P2822_prepare(int limit, int k, int *choose_mod, int *prefix)
/*@ Require
      0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
      IntArray::full_shape(choose_mod, (limit + 1) * (limit + 1)) *
      IntArray::full_shape(prefix, (limit + 1) * (limit + 1))
    Ensure exists coeff counts,
      PascalPrefixTable(limit, k, (limit + 1) * (limit + 1), coeff, counts) &&
      IntArray::full(choose_mod, (limit + 1) * (limit + 1), coeff) *
      IntArray::full(prefix, (limit + 1) * (limit + 1), counts)
*/
{
    int width = limit + 1;
    /*@ Inv Assert
      exists coeff counts,
        limit == limit@pre && k == k@pre &&
        choose_mod == choose_mod@pre && prefix == prefix@pre &&
        0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
        width == limit + 1 && 0 <= i && i <= width &&
        0 <= i * width && i * width <= width * width &&
        PascalPrefixTable(limit, k, i * width, coeff, counts) &&
        IntArray::full(choose_mod, width * width, coeff) *
        IntArray::full(prefix, width * width, counts)
    */
    for (int i = 0; i <= limit; ++i) {
        /*@ Inv Assert
          exists coeff counts,
            limit == limit@pre && k == k@pre &&
            choose_mod == choose_mod@pre && prefix == prefix@pre &&
            0 <= limit && limit <= 2000 && 2 <= k && k <= 21 &&
            width == limit + 1 && 0 <= i && i <= limit &&
            0 <= j && j <= width &&
            0 <= i * width + j && i * width + j <= width * width &&
            (j <= limit => i * width + j < width * width) &&
            (i > 0 => (0 <= (i - 1) * width + j &&
                         (i - 1) * width + j < width * width)) &&
            (j > 0 => (0 <= i * width + j - 1 &&
                         i * width + j - 1 < width * width)) &&
            (i > 0 && j > 0 => (0 <= (i - 1) * width + j - 1 &&
                         (i - 1) * width + j - 1 < width * width)) &&
            PascalPrefixTable(limit, k, i * width + j, coeff, counts) &&
            IntArray::full(choose_mod, width * width, coeff) *
            IntArray::full(prefix, width * width, counts)
        */
        for (int j = 0; j <= limit; ++j) {
            int index = i * width + j;
            int value = 0;
            if (j <= i) {
                if (j == 0 || j == i)
                    value = 1;
                else
                    value = (choose_mod[(i - 1) * width + j - 1]
                           + choose_mod[(i - 1) * width + j]) % k;
            }
            choose_mod[index] = value;
            int count = 0;
            if (j <= i && value == 0)
                count = 1;
            if (i > 0)
                count += prefix[(i - 1) * width + j];
            if (j > 0)
                count += prefix[i * width + j - 1];
            if (i > 0 && j > 0)
                count -= prefix[(i - 1) * width + j - 1];
            prefix[index] = count;
        }
    }
}
int P2822_query(int n, int m, int limit, int *prefix)
/*@ With (counts : list Z) (k : Z)
    Require
      0 <= limit && limit <= 2000 && 0 <= n && n <= limit &&
      0 <= m && m <= limit && 2 <= k && k <= 21 &&
      (forall r c, (0 <= r && r <= limit && 0 <= c && c <= limit) =>
         BinomialRectangleCount(r, c, k, counts[r * (limit + 1) + c])) &&
      0 <= n * (limit + 1) + m &&
      n * (limit + 1) + m < (limit + 1) * (limit + 1) &&
      IntArray::full(prefix, (limit + 1) * (limit + 1), counts)
    Ensure
      BinomialRectangleCount(n, m, k, __return) &&
      IntArray::full(prefix, (limit + 1) * (limit + 1), counts)
*/
{
    return prefix[n * (limit + 1) + m];
}

/* Prepare the tables and answer one query. For multiple queries, prepare once
   and use P2822_query for each pair of bounds. */
int P2822(int n, int m, int limit, int k, int *choose_mod, int *prefix)
/*@ Require
      0 <= limit && limit <= 2000 && 0 <= n && n <= limit &&
      0 <= m && m <= limit && 2 <= k && k <= 21 &&
      0 <= n * (limit + 1) + m &&
      n * (limit + 1) + m < (limit + 1) * (limit + 1) &&
      IntArray::full_shape(choose_mod, (limit + 1) * (limit + 1)) *
      IntArray::full_shape(prefix, (limit + 1) * (limit + 1))
    Ensure exists coeff counts,
      BinomialRectangleCount(n, m, k, __return) &&
      PascalPrefixTable(limit, k, (limit + 1) * (limit + 1), coeff, counts) &&
      IntArray::full(choose_mod, (limit + 1) * (limit + 1), coeff) *
      IntArray::full(prefix, (limit + 1) * (limit + 1), counts)
*/
{
    P2822_prepare(limit, k, choose_mod, prefix);
    return prefix[n * (limit + 1) + m];
}
