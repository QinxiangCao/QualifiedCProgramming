/*@ Extern
      (Pre : Z -> Z -> list Z -> Prop)
      (Spec : list Z -> list Z -> list Z -> list Z -> list Z -> Prop)
      (ItemMultiplicity : list Z -> Z -> Z)
      (MagicRightPairs : list Z -> Z -> Z -> Z -> Z)
      (MagicLeftPairs : list Z -> Z -> Z -> Z -> Z)
      (MagicRoleTotals : Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2119.magic_lib */

void magic_array(int n, int m, int *values, int *frequency,
                 long long *role_a, long long *role_b,
                 long long *role_c, long long *role_d)
/*@ With (xs : list Z)
    Require 1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
      (forall i, 0 <= i && i < m =>
        1 <= Znth(i, xs, 0) && Znth(i, xs, 0) <= n) &&
      Pre(n, m, xs) &&
      IntArray::full(values, m, xs) *
      IntArray::undef_full(frequency, n + 1) *
      Int64Array::undef_full(role_a, n + 1) *
      Int64Array::undef_full(role_b, n + 1) *
      Int64Array::undef_full(role_c, n + 1) *
      Int64Array::undef_full(role_d, n + 1)
    Ensure exists f aa bb cc dd,
      Spec(xs, aa, bb, cc, dd) &&
      IntArray::full(values, m, xs) *
      IntArray::full(frequency, n + 1, f) *
      Int64Array::full(role_a, n + 1, aa) *
      Int64Array::full(role_b, n + 1, bb) *
      Int64Array::full(role_c, n + 1, cc) *
      Int64Array::full(role_d, n + 1, dd)
*/
{
    int value = 0;
    /*@ Inv Assert exists f aa bb cc dd,
      n == n@pre && m == m@pre && values == values@pre &&
      frequency == frequency@pre && role_a == role_a@pre &&
      role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
      1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
      0 <= value && value <= n + 1 && Pre(n, m, xs) &&
      (forall i, 0 <= i && i < m =>
        1 <= Znth(i, xs, 0) && Znth(i, xs, 0) <= n) &&
      (forall z, 0 <= z && z < value =>
        Znth(z, f, 0) == 0 && Znth(z, aa, 0) == 0 &&
        Znth(z, bb, 0) == 0 && Znth(z, cc, 0) == 0 && Znth(z, dd, 0) == 0) &&
      IntArray::full(values, m, xs) *
      IntArray::seg(frequency, 0, value, f) * IntArray::undef_seg(frequency, value, n + 1) *
      Int64Array::seg(role_a, 0, value, aa) * Int64Array::undef_seg(role_a, value, n + 1) *
      Int64Array::seg(role_b, 0, value, bb) * Int64Array::undef_seg(role_b, value, n + 1) *
      Int64Array::seg(role_c, 0, value, cc) * Int64Array::undef_seg(role_c, value, n + 1) *
      Int64Array::seg(role_d, 0, value, dd) * Int64Array::undef_seg(role_d, value, n + 1)
      by array_length
    */
    while (value <= n) {
        frequency[value] = 0;
        role_a[value] = 0;
        role_b[value] = 0;
        role_c[value] = 0;
        role_d[value] = 0;
        value = value + 1;
    }
    int item = 0;
    /*@ Inv Assert exists f aa bb cc dd,
      n == n@pre && m == m@pre && values == values@pre &&
      frequency == frequency@pre && role_a == role_a@pre &&
      role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
      1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
      value == n + 1 && 0 <= item && item <= m && Pre(n, m, xs) &&
      (forall i, 0 <= i && i < m =>
        1 <= Znth(i, xs, 0) && Znth(i, xs, 0) <= n) &&
      (forall z, 0 <= z && z <= n =>
        Znth(z, f, 0) == ItemMultiplicity(sublist(0, item, xs), z) &&
        0 <= Znth(z, f, 0) && Znth(z, f, 0) <= item &&
        Znth(z, aa, 0) == 0 && Znth(z, bb, 0) == 0 &&
        Znth(z, cc, 0) == 0 && Znth(z, dd, 0) == 0) &&
      IntArray::full(values, m, xs) * IntArray::full(frequency, n + 1, f) *
      Int64Array::full(role_a, n + 1, aa) * Int64Array::full(role_b, n + 1, bb) *
      Int64Array::full(role_c, n + 1, cc) * Int64Array::full(role_d, n + 1, dd)
      by array_length
    */
    while (item < m) {
        int x = values[item];
        /*@ Assert exists f aa bb cc dd,
          n == n@pre && m == m@pre && values == values@pre &&
          frequency == frequency@pre && role_a == role_a@pre &&
          role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
          1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
          value == n + 1 && 0 <= item && item < m && Pre(n, m, xs) &&
          x == Znth(item, xs, 0) && 1 <= x && x <= n &&
          (forall i, 0 <= i && i < m =>
            1 <= Znth(i, xs, 0) && Znth(i, xs, 0) <= n) &&
          (forall z, 0 <= z && z <= n =>
            Znth(z, f, 0) == ItemMultiplicity(sublist(0, item, xs), z) &&
            0 <= Znth(z, f, 0) && Znth(z, f, 0) <= item &&
            Znth(z, aa, 0) == 0 && Znth(z, bb, 0) == 0 &&
            Znth(z, cc, 0) == 0 && Znth(z, dd, 0) == 0) &&
          IntArray::full(values, m, xs) * IntArray::full(frequency, n + 1, f) *
          Int64Array::full(role_a, n + 1, aa) * Int64Array::full(role_b, n + 1, bb) *
          Int64Array::full(role_c, n + 1, cc) * Int64Array::full(role_d, n + 1, dd)
          by array_length
        */
        frequency[x] = frequency[x] + 1;
        item = item + 1;
    }
    int gap = 1;
    /*@ Inv Assert exists f aa bb cc dd,
      n == n@pre && m == m@pre && values == values@pre &&
      frequency == frequency@pre && role_a == role_a@pre &&
      role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
      1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
      value == n + 1 && item == m && 1 <= gap && gap <= 1667 &&
      (gap == 1 || 9 * (gap - 1) + 2 <= n) && Pre(n, m, xs) &&
      (forall z, 0 <= z && z <= n =>
        Znth(z, f, 0) == ItemMultiplicity(xs, z) &&
        0 <= Znth(z, f, 0) && Znth(z, f, 0) <= m &&
        0 <= Znth(z, aa, 0) && Znth(z, aa, 0) <= m * m * m &&
        0 <= Znth(z, bb, 0) && Znth(z, bb, 0) <= m * m * m &&
        0 <= Znth(z, cc, 0) && Znth(z, cc, 0) <= m * m * m &&
        0 <= Znth(z, dd, 0) && Znth(z, dd, 0) <= m * m * m) &&
      MagicRoleTotals(n, xs, aa, bb, cc, dd, gap, n, 0) &&
      IntArray::full(values, m, xs) * IntArray::full(frequency, n + 1, f) *
      Int64Array::full(role_a, n + 1, aa) * Int64Array::full(role_b, n + 1, bb) *
      Int64Array::full(role_c, n + 1, cc) * Int64Array::full(role_d, n + 1, dd)
      by array_length
    */
    while (9 * gap + 2 <= n) {
        long long right_pairs = 0;
        int b = n - 7 * gap - 1;
        /*@ Inv Assert exists f aa bb cc dd,
          n == n@pre && m == m@pre && values == values@pre &&
          frequency == frequency@pre && role_a == role_a@pre &&
          role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
          1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
          value == n + 1 && item == m && 1 <= gap && gap <= 1666 &&
          9 * gap + 2 <= n && 2 * gap <= b && b <= n - 7 * gap - 1 &&
          Pre(n, m, xs) &&
          0 <= right_pairs && right_pairs <= m * m &&
          right_pairs == MagicRightPairs(xs, gap, b + 6 * gap + 2, n - gap + 1) &&
          (forall z, 0 <= z && z <= n =>
            Znth(z, f, 0) == ItemMultiplicity(xs, z) &&
            0 <= Znth(z, f, 0) && Znth(z, f, 0) <= m &&
            0 <= Znth(z, aa, 0) && Znth(z, aa, 0) <= m * m * m &&
            0 <= Znth(z, bb, 0) && Znth(z, bb, 0) <= m * m * m &&
            0 <= Znth(z, cc, 0) && Znth(z, cc, 0) <= m * m * m &&
            0 <= Znth(z, dd, 0) && Znth(z, dd, 0) <= m * m * m) &&
          MagicRoleTotals(n, xs, aa, bb, cc, dd, gap, b, 0) &&
          IntArray::full(values, m, xs) * IntArray::full(frequency, n + 1, f) *
          Int64Array::full(role_a, n + 1, aa) * Int64Array::full(role_b, n + 1, bb) *
          Int64Array::full(role_c, n + 1, cc) * Int64Array::full(role_d, n + 1, dd)
          by array_length
        */
        while (b >= 2 * gap + 1) {
            int c = b + 6 * gap + 1;
            int d = c + gap;
            int a = b - 2 * gap;
            right_pairs = right_pairs
                        + (long long)frequency[c] * frequency[d];
            role_a[a] = role_a[a] + (long long)frequency[b] * right_pairs;
            role_b[b] = role_b[b] + (long long)frequency[a] * right_pairs;
            b = b - 1;
        }
        long long left_pairs = 0;
        int c = 8 * gap + 2;
        /*@ Inv Assert exists f aa bb cc dd,
          n == n@pre && m == m@pre && values == values@pre &&
          frequency == frequency@pre && role_a == role_a@pre &&
          role_b == role_b@pre && role_c == role_c@pre && role_d == role_d@pre &&
          1 <= n && n <= 15000 && 1 <= m && m <= 40000 &&
          value == n + 1 && item == m && 1 <= gap && gap <= 1666 &&
          9 * gap + 2 <= n && b == 2 * gap &&
          8 * gap + 2 <= c && c <= n - gap + 1 && Pre(n, m, xs) &&
          0 <= right_pairs && right_pairs <= m * m &&
          right_pairs == MagicRightPairs(xs, gap, 8 * gap + 2, n - gap + 1) &&
          0 <= left_pairs && left_pairs <= m * m &&
          left_pairs == MagicLeftPairs(xs, gap, 2 * gap + 1, c - 6 * gap - 1) &&
          (forall z, 0 <= z && z <= n =>
            Znth(z, f, 0) == ItemMultiplicity(xs, z) &&
            0 <= Znth(z, f, 0) && Znth(z, f, 0) <= m &&
            0 <= Znth(z, aa, 0) && Znth(z, aa, 0) <= m * m * m &&
            0 <= Znth(z, bb, 0) && Znth(z, bb, 0) <= m * m * m &&
            0 <= Znth(z, cc, 0) && Znth(z, cc, 0) <= m * m * m &&
            0 <= Znth(z, dd, 0) && Znth(z, dd, 0) <= m * m * m) &&
          MagicRoleTotals(n, xs, aa, bb, cc, dd, gap, 2 * gap, c) &&
          IntArray::full(values, m, xs) * IntArray::full(frequency, n + 1, f) *
          Int64Array::full(role_a, n + 1, aa) * Int64Array::full(role_b, n + 1, bb) *
          Int64Array::full(role_c, n + 1, cc) * Int64Array::full(role_d, n + 1, dd)
          by array_length
        */
        while (c + gap <= n) {
            int b = c - 6 * gap - 1;
            int a = b - 2 * gap;
            int d = c + gap;
            left_pairs = left_pairs
                       + (long long)frequency[a] * frequency[b];
            role_c[c] = role_c[c] + (long long)frequency[d] * left_pairs;
            role_d[d] = role_d[d] + (long long)frequency[c] * left_pairs;
            c = c + 1;
        }
        gap = gap + 1;
    }
}
