/*@ Extern
      (SeatValidPairs : Z -> Z -> Z -> list Z -> Prop)
      (SeatRowCount : list Z -> Z -> Z -> Z)
      (SeatColCount : list Z -> Z -> Z -> Z)
      (SeatRank : list Z -> Z -> Z -> Z)
      (SeatBestCuts : list Z -> Z -> list Z -> Prop)
      (SeatSpec : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1056.seating_lib */
/* Translation boundary; */
/* NOIP 2008 Junior, P1056. Input pairs are flattened as x,y,p,q; */
void seat_counts(int m, int n, int d, int *pairs, int *row, int *col)
/*@ With (ps : list Z)
    Require 2 <= m && m <= 1000 && 2 <= n && n <= 1000 &&
      0 <= d && d <= 2000 &&
      SeatValidPairs(m, n, d, ps) &&
      IntArray::full(pairs, 4*d, ps) *
      IntArray::undef_full(row, m-1) * IntArray::undef_full(col, n-1)
    Ensure exists rs cs,
      Zlength(rs) == m-1 && Zlength(cs) == n-1 &&
      (forall (t : Z), 0 <= t && t < m-1 =>
        Znth(t, rs, 0) == SeatRowCount(ps, d, t) &&
        0 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= d) &&
      (forall (t : Z), 0 <= t && t < n-1 =>
        Znth(t, cs, 0) == SeatColCount(ps, d, t) &&
        0 <= Znth(t, cs, 0) && Znth(t, cs, 0) <= d) &&
      IntArray::full(pairs, 4*d, ps) *
      IntArray::full(row, m-1, rs) * IntArray::full(col, n-1, cs)
 */
{
    int i = 0;
    /*@ Inv Assert exists rs,
      m == m@pre && n == n@pre && d == d@pre &&
      pairs == pairs@pre && row == row@pre && col == col@pre &&
      2 <= m && m <= 1000 && 2 <= n && n <= 1000 && 0 <= d && d <= 2000 &&
      (forall (t : Z), 0 <= t && t < d =>
        1 <= Znth(4*t, ps, 0) && Znth(4*t, ps, 0) <= m &&
        1 <= Znth(4*t+1, ps, 0) && Znth(4*t+1, ps, 0) <= n &&
        1 <= Znth(4*t+2, ps, 0) && Znth(4*t+2, ps, 0) <= m &&
        1 <= Znth(4*t+3, ps, 0) && Znth(4*t+3, ps, 0) <= n &&
        ((Znth(4*t, ps, 0) == Znth(4*t+2, ps, 0) &&
          (Znth(4*t+1, ps, 0) + 1 == Znth(4*t+3, ps, 0) ||
           Znth(4*t+3, ps, 0) + 1 == Znth(4*t+1, ps, 0))) ||
         (Znth(4*t+1, ps, 0) == Znth(4*t+3, ps, 0) &&
          (Znth(4*t, ps, 0) + 1 == Znth(4*t+2, ps, 0) ||
           Znth(4*t+2, ps, 0) + 1 == Znth(4*t, ps, 0))))) &&
      0 <= i && i <= m-1 && Zlength(rs) == i &&
      (forall (t : Z), 0 <= t && t < i => Znth(t, rs, 0) == 0) &&
      IntArray::full(pairs, 4*d, ps) * IntArray::seg(row, 0, i, rs) *
      IntArray::undef_seg(row, i, m-1) * IntArray::undef_full(col, n-1)
     */
    while (i < m - 1) {
        row[i] = 0;
        i = i + 1;
    }
    i = 0;
    /*@ Inv Assert exists rs cs,
      m == m@pre && n == n@pre && d == d@pre &&
      pairs == pairs@pre && row == row@pre && col == col@pre &&
      2 <= m && m <= 1000 && 2 <= n && n <= 1000 && 0 <= d && d <= 2000 &&
      (forall (t : Z), 0 <= t && t < d =>
        1 <= Znth(4*t, ps, 0) && Znth(4*t, ps, 0) <= m &&
        1 <= Znth(4*t+1, ps, 0) && Znth(4*t+1, ps, 0) <= n &&
        1 <= Znth(4*t+2, ps, 0) && Znth(4*t+2, ps, 0) <= m &&
        1 <= Znth(4*t+3, ps, 0) && Znth(4*t+3, ps, 0) <= n &&
        ((Znth(4*t, ps, 0) == Znth(4*t+2, ps, 0) &&
          (Znth(4*t+1, ps, 0) + 1 == Znth(4*t+3, ps, 0) ||
           Znth(4*t+3, ps, 0) + 1 == Znth(4*t+1, ps, 0))) ||
         (Znth(4*t+1, ps, 0) == Znth(4*t+3, ps, 0) &&
          (Znth(4*t, ps, 0) + 1 == Znth(4*t+2, ps, 0) ||
           Znth(4*t+2, ps, 0) + 1 == Znth(4*t, ps, 0))))) &&
      0 <= i && i <= n-1 && Zlength(rs) == m-1 && Zlength(cs) == i &&
      (forall (t : Z), 0 <= t && t < m-1 => Znth(t, rs, 0) == 0) &&
      (forall (t : Z), 0 <= t && t < i => Znth(t, cs, 0) == 0) &&
      IntArray::full(pairs, 4*d, ps) * IntArray::full(row, m-1, rs) *
      IntArray::seg(col, 0, i, cs) * IntArray::undef_seg(col, i, n-1)
     */
    while (i < n - 1) {
        col[i] = 0;
        i = i + 1;
    }
    i = 0;
    /*@ Inv Assert exists rs cs,
      m == m@pre && n == n@pre && d == d@pre &&
      pairs == pairs@pre && row == row@pre && col == col@pre &&
      2 <= m && m <= 1000 && 2 <= n && n <= 1000 && 0 <= d && d <= 2000 &&
      (forall (t : Z), 0 <= t && t < d =>
        1 <= Znth(4*t, ps, 0) && Znth(4*t, ps, 0) <= m &&
        1 <= Znth(4*t+1, ps, 0) && Znth(4*t+1, ps, 0) <= n &&
        1 <= Znth(4*t+2, ps, 0) && Znth(4*t+2, ps, 0) <= m &&
        1 <= Znth(4*t+3, ps, 0) && Znth(4*t+3, ps, 0) <= n &&
        ((Znth(4*t, ps, 0) == Znth(4*t+2, ps, 0) &&
          (Znth(4*t+1, ps, 0) + 1 == Znth(4*t+3, ps, 0) ||
           Znth(4*t+3, ps, 0) + 1 == Znth(4*t+1, ps, 0))) ||
         (Znth(4*t+1, ps, 0) == Znth(4*t+3, ps, 0) &&
          (Znth(4*t, ps, 0) + 1 == Znth(4*t+2, ps, 0) ||
           Znth(4*t+2, ps, 0) + 1 == Znth(4*t, ps, 0))))) &&
      0 <= i && i <= d && Zlength(rs) == m-1 && Zlength(cs) == n-1 &&
      (forall (t : Z), 0 <= t && t < m-1 =>
        Znth(t, rs, 0) == SeatRowCount(ps, i, t) &&
        0 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= i) &&
      (forall (t : Z), 0 <= t && t < n-1 =>
        Znth(t, cs, 0) == SeatColCount(ps, i, t) &&
        0 <= Znth(t, cs, 0) && Znth(t, cs, 0) <= i) &&
      IntArray::full(pairs, 4*d, ps) *
      IntArray::full(row, m-1, rs) * IntArray::full(col, n-1, cs)
     */
    while (i < d) {
        int x = pairs[4 * i];
        int y = pairs[4 * i + 1];
        int p = pairs[4 * i + 2];
        int q = pairs[4 * i + 3];
        int cut;
    /*@ Assert exists rs cs,
      m == m@pre && n == n@pre && d == d@pre &&
      pairs == pairs@pre && row == row@pre && col == col@pre &&
      2 <= m && m <= 1000 && 2 <= n && n <= 1000 && 0 <= d && d <= 2000 &&
      (forall (t : Z), 0 <= t && t < d =>
        1 <= Znth(4*t, ps, 0) && Znth(4*t, ps, 0) <= m &&
        1 <= Znth(4*t+1, ps, 0) && Znth(4*t+1, ps, 0) <= n &&
        1 <= Znth(4*t+2, ps, 0) && Znth(4*t+2, ps, 0) <= m &&
        1 <= Znth(4*t+3, ps, 0) && Znth(4*t+3, ps, 0) <= n &&
        ((Znth(4*t, ps, 0) == Znth(4*t+2, ps, 0) &&
          (Znth(4*t+1, ps, 0) + 1 == Znth(4*t+3, ps, 0) ||
           Znth(4*t+3, ps, 0) + 1 == Znth(4*t+1, ps, 0))) ||
         (Znth(4*t+1, ps, 0) == Znth(4*t+3, ps, 0) &&
          (Znth(4*t, ps, 0) + 1 == Znth(4*t+2, ps, 0) ||
           Znth(4*t+2, ps, 0) + 1 == Znth(4*t, ps, 0))))) &&
      0 <= i && i < d && Zlength(rs) == m-1 && Zlength(cs) == n-1 &&
      x == Znth(4*i, ps, 0) && y == Znth(4*i+1, ps, 0) &&
      p == Znth(4*i+2, ps, 0) && q == Znth(4*i+3, ps, 0) &&
      1 <= x && x <= m && 1 <= p && p <= m &&
      1 <= y && y <= n && 1 <= q && q <= n &&
      ((x == p && (y+1 == q || q+1 == y)) ||
       (y == q && (x+1 == p || p+1 == x))) &&
      (forall (t : Z), 0 <= t && t < m-1 =>
        Znth(t, rs, 0) == SeatRowCount(ps, i, t) &&
        0 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= i) &&
      (forall (t : Z), 0 <= t && t < n-1 =>
        Znth(t, cs, 0) == SeatColCount(ps, i, t) &&
        0 <= Znth(t, cs, 0) && Znth(t, cs, 0) <= i) &&
      undef_data_at(&cut, int) * IntArray::full(pairs, 4*d, ps) *
      IntArray::full(row, m-1, rs) * IntArray::full(col, n-1, cs)
     */
        if (x == p) {
            if (y < q) cut = y - 1;
            else cut = q - 1;
            col[cut] = col[cut] + 1;
        } else {
            if (x < p) cut = x - 1;
            else cut = p - 1;
            row[cut] = row[cut] + 1;
        }
        i = i + 1;
    }
}

/* Rank all cuts by decreasing weight, breaking ties by increasing index. */
void seat_select(int n, int k, int *score, int *selected)
/*@ With (scores : list Z)
    Require 1 <= n && n <= 999 && 0 <= k && k <= n &&
      (forall (t : Z), 0 <= t && t < n =>
        0 <= Znth(t, scores, 0) && Znth(t, scores, 0) <= 2000) &&
      IntArray::full(score, n, scores) * IntArray::undef_full(selected, n)
    Ensure exists flags,
      SeatBestCuts(scores, k, flags) &&
      IntArray::full(score, n, scores) * IntArray::full(selected, n, flags)
 */
{
    int i = 0;
    /*@ Inv Assert exists flags,
      n == n@pre && k == k@pre && score == score@pre && selected == selected@pre &&
      1 <= n && n <= 999 && 0 <= k && k <= n &&
      (forall (t : Z), 0 <= t && t < n =>
        0 <= Znth(t, scores, 0) && Znth(t, scores, 0) <= 2000) &&
      0 <= i && i <= n && Zlength(flags) == i &&
      (forall (t : Z), 0 <= t && t < i =>
        ((SeatRank(scores, t, n) < k && Znth(t, flags, 0) == 1) ||
         (k <= SeatRank(scores, t, n) && Znth(t, flags, 0) == 0))) &&
      IntArray::full(score, n, scores) * IntArray::seg(selected, 0, i, flags) *
      IntArray::undef_seg(selected, i, n)
     */
    while (i < n) {
        int j = 0;
        int rank = 0;
        /*@ Inv Assert exists flags,
      n == n@pre && k == k@pre && score == score@pre && selected == selected@pre &&
      1 <= n && n <= 999 && 0 <= k && k <= n &&
      (forall (t : Z), 0 <= t && t < n =>
        0 <= Znth(t, scores, 0) && Znth(t, scores, 0) <= 2000) &&
      0 <= i && i < n && 0 <= j && j <= n &&
      Zlength(flags) == i &&
      0 <= rank && rank <= j && rank == SeatRank(scores, i, j) &&
      (forall (t : Z), 0 <= t && t < i =>
        ((SeatRank(scores, t, n) < k && Znth(t, flags, 0) == 1) ||
         (k <= SeatRank(scores, t, n) && Znth(t, flags, 0) == 0))) &&
      IntArray::full(score, n, scores) * IntArray::seg(selected, 0, i, flags) *
      IntArray::undef_seg(selected, i, n)
         */
        while (j < n) {
            if (score[j] > score[i]) rank = rank + 1;
            else if (score[j] == score[i] && j < i) rank = rank + 1;
            j = j + 1;
        }
        if (rank < k) selected[i] = 1;
        else selected[i] = 0;
        i = i + 1;
    }
}

void seat_solve(int m, int n, int k, int l, int d, int *pairs,
                int *row, int *col, int *horizontal, int *vertical)
/*@ With (ps : list Z)
    Require 2 <= m && m <= 1000 && 2 <= n && n <= 1000 &&
      0 <= k && k < m && 0 <= l && l < n && 0 <= d && d <= 2000 &&
      SeatValidPairs(m, n, d, ps) &&
      (forall (h1 : list Z) (v1 : list Z) (h2 : list Z) (v2 : list Z),
        SeatSpec(m, n, k, l, d, ps, h1, v1) && SeatSpec(m, n, k, l, d, ps, h2, v2) =>
        h1 == h2 && v1 == v2) &&
      IntArray::full(pairs, 4*d, ps) *
      IntArray::undef_full(row, m-1) * IntArray::undef_full(col, n-1) *
      IntArray::undef_full(horizontal, m-1) * IntArray::undef_full(vertical, n-1)
    Ensure exists rs cs hs vs,
      SeatSpec(m, n, k, l, d, ps, hs, vs) &&
      (forall (t : Z), 0 <= t && t < m-1 => Znth(t, rs, 0) == SeatRowCount(ps, d, t)) &&
      (forall (t : Z), 0 <= t && t < n-1 => Znth(t, cs, 0) == SeatColCount(ps, d, t)) &&
      IntArray::full(pairs, 4*d, ps) *
      IntArray::full(row, m-1, rs) * IntArray::full(col, n-1, cs) *
      IntArray::full(horizontal, m-1, hs) * IntArray::full(vertical, n-1, vs)
 */
{
    seat_counts(m, n, d, pairs, row, col);
    seat_select(m - 1, k, row, horizontal);
    seat_select(n - 1, l, col, vertical);
}
