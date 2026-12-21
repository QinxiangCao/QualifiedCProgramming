/*@ Extern
    (Pre : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Prop)
    (ClassroomDemand : list Z -> list Z -> list Z -> Z -> Z -> Z)
    (OrdersFit : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
    (Spec : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
    (ZeroPrefix : list Z -> Z -> Prop)
    (DifferenceBuilt : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
    (DaysChecked : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1083.classroom_borrowing_lib */

int can_accept_orders(int n, int m, int count, int *rooms, int *demand,
                      int *start, int *end, long long *difference)
/*@ With (rs : list Z) (ds : list Z) (ss : list Z) (es : list Z)
    Require 1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 &&
      0 <= count && count <= m && Pre(n, m, rs, ds, ss, es) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::undef_full(difference, n + 1)
    Ensure 0 <= __return && __return <= 1 &&
      (__return == 1 => OrdersFit(rs, ds, ss, es, count)) &&
      (__return == 0 => !OrdersFit(rs, ds, ss, es, count)) &&
      Pre(n, m, rs, ds, ss, es) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::undef_full(difference, n + 1)
 */
{
    int i = 0;
    /*@ Inv Assert exists diff,
      n == n@pre && m == m@pre && count == count@pre &&
      rooms == rooms@pre && demand == demand@pre && start == start@pre && end == end@pre &&
      difference == difference@pre &&
      1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 && 0 <= count && count <= m &&
      Pre(n, m, rs, ds, ss, es) && 0 <= i && i <= n + 1 &&
      Zlength(diff) == i && ZeroPrefix(diff, i) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::seg(difference, 0, i, diff) && Int64Array::undef_seg(difference, i, n + 1)
     */
    while (i <= n) {
        difference[i] = 0;
        i = i + 1;
    }
    int k = 0;
    /*@ Inv Assert exists diff,
      n == n@pre && m == m@pre && count == count@pre &&
      rooms == rooms@pre && demand == demand@pre && start == start@pre && end == end@pre &&
      difference == difference@pre &&
      1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 && 0 <= count && count <= m &&
      Pre(n, m, rs, ds, ss, es) && 0 <= k && k <= count && i == n + 1 &&
      Zlength(diff) == n + 1 && DifferenceBuilt(ds, ss, es, diff, k, n) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::full(difference, n + 1, diff)
     */
    while (k < count) {
        int d = demand[k];
        int s = start[k];
        int t = end[k];
        /*@ Assert exists diff,
          n == n@pre && m == m@pre && count == count@pre &&
          rooms == rooms@pre && demand == demand@pre && start == start@pre && end == end@pre &&
          difference == difference@pre &&
          1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 && 0 <= count && count <= m &&
          Pre(n, m, rs, ds, ss, es) && 0 <= k && k < count && i == n + 1 &&
          d == Znth(k, ds, 0) && s == Znth(k, ss, 0) && t == Znth(k, es, 0) &&
          0 <= d && d <= 1000000000 && 0 <= s && s < t && t <= n &&
          Zlength(diff) == n + 1 && DifferenceBuilt(ds, ss, es, diff, k, n) &&
          IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
          IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
          Int64Array::full(difference, n + 1, diff)
         */
        difference[s] = difference[s] + d;
        difference[t] = difference[t] - d;
        k = k + 1;
    }
    long long current = 0;
    i = 0;
    /*@ Inv Assert exists diff,
      n == n@pre && m == m@pre && count == count@pre &&
      rooms == rooms@pre && demand == demand@pre && start == start@pre && end == end@pre &&
      difference == difference@pre &&
      1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 && 0 <= count && count <= m &&
      Pre(n, m, rs, ds, ss, es) && 0 <= i && i <= n && k == count &&
      0 <= current && current <= 1000000000 &&
      (i == 0 => current == 0) &&
      (i > 0 => current == ClassroomDemand(ds, ss, es, count, i - 1)) &&
      DaysChecked(rs, ds, ss, es, count, i) &&
      Zlength(diff) == n + 1 && DifferenceBuilt(ds, ss, es, diff, count, n) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::full(difference, n + 1, diff)
     */
    while (i < n) {
        current = current + difference[i];
        if (current > rooms[i]) {
            return 0;
        }
        i = i + 1;
    }
    return 1;
}

int first_rejected_order(int n, int m, int *rooms, int *demand,
                         int *start, int *end, long long *difference)
/*@ With (rs : list Z) (ds : list Z) (ss : list Z) (es : list Z)
    Require 1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 &&
      Pre(n, m, rs, ds, ss, es) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::undef_full(difference, n + 1)
    Ensure Spec(rs, ds, ss, es, __return) && Pre(n, m, rs, ds, ss, es) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::undef_full(difference, n + 1)
 */
{
    if (can_accept_orders(n, m, m, rooms, demand, start, end, difference)) {
        return 0;
    }
    int accepted = 0;
    int rejected = m;
    /*@ Inv Assert
      n == n@pre && m == m@pre &&
      rooms == rooms@pre && demand == demand@pre && start == start@pre && end == end@pre &&
      difference == difference@pre &&
      1 <= n && n <= 1000000 && 1 <= m && m <= 1000000 &&
      Pre(n, m, rs, ds, ss, es) &&
      0 <= accepted && accepted < rejected && rejected <= m &&
      OrdersFit(rs, ds, ss, es, accepted) && !OrdersFit(rs, ds, ss, es, rejected) &&
      IntArray::full(rooms, n, rs) && IntArray::full(demand, m, ds) &&
      IntArray::full(start, m, ss) && IntArray::full(end, m, es) &&
      Int64Array::undef_full(difference, n + 1)
     */
    while (rejected - accepted > 1) {
        int middle = accepted + (rejected - accepted) / 2;
        if (can_accept_orders(n, m, middle, rooms, demand, start, end, difference)) {
            accepted = middle;
        } else {
            rejected = middle;
        }
    }
    return rejected;
}
