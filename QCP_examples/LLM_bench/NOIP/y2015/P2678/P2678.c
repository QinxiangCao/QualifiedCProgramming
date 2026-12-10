/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib */
/* NOIP 2015 P2678: River Hopscotch. */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib */
/*@ Extern Coq
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (mono_inc : list Z -> Prop)
    (CanJump : list Z -> Z -> Z -> Prop)
    (JumpOptimum : list Z -> Z -> Z -> Prop)
    (EarliestLongestChain : list Z -> Z -> Z -> Z -> Z -> Prop)
*/
int feasible(int *a, int n, int distance, int budget)
/*@ With (rocks : list Z)
    Require
      0 <= n && n <= 50000 && 0 <= budget && budget <= n &&
      0 <= distance && distance <= 1000000000 && distance <= rocks[n + 1] &&
      rocks[0] == 0 && mono_inc(rocks) &&
      Forall(Z::le(0), rocks) && Forall(Z::ge(1000000000), rocks) &&
      IntArray::full(a, n + 2, rocks)
    Ensure
      ((__return != 0 && CanJump(rocks, budget, distance)) ||
       (__return == 0 && !CanJump(rocks, budget, distance))) &&
      IntArray::full(a, n + 2, rocks)
*/
{
    int last = 0;
    int removed = 0;
    /*@ Inv Assert
      a == a@pre && n == n@pre && distance == distance@pre && budget == budget@pre &&
      0 <= n && n <= 50000 && 0 <= budget && budget <= n &&
      0 <= distance && distance <= 1000000000 && distance <= rocks[n + 1] &&
      rocks[0] == 0 && mono_inc(rocks) &&
      Forall(Z::le(0), rocks) && Forall(Z::ge(1000000000), rocks) &&
      1 <= i && i <= n + 2 && 0 <= removed && removed < i &&
      0 <= last && last <= 1000000000 &&
      EarliestLongestChain(rocks, distance, i, last, removed) &&
      IntArray::full(a, n + 2, rocks)
    */
    for (int i = 1; i <= n + 1; ++i) {
        if (a[i] - last < distance)
            ++removed;
        else
            last = a[i];
    }
    return removed <= budget;
}
int P2678(int *a, int n, int budget, int length)
/*@ With (rocks : list Z)
    Require
      0 <= n && n <= 50000 && 0 <= budget && budget <= n &&
      1 <= length && length <= 1000000000 &&
      rocks[0] == 0 && rocks[n + 1] == length && mono_inc(rocks) &&
      Forall(Z::le(0), rocks) && Forall(Z::ge(1000000000), rocks) &&
      IntArray::full(a, n + 2, rocks)
    Ensure
      JumpOptimum(rocks, budget, __return) && IntArray::full(a, n + 2, rocks)
*/
{
    int lo = 0, hi = length;
    /*@ Inv Assert
      exists answer,
        a == a@pre && n == n@pre && budget == budget@pre && length == length@pre &&
        0 <= n && n <= 50000 && 0 <= budget && budget <= n &&
        1 <= length && length <= 1000000000 &&
        rocks[0] == 0 && rocks[n + 1] == length && mono_inc(rocks) &&
        Forall(Z::le(0), rocks) && Forall(Z::ge(1000000000), rocks) &&
        0 <= lo && lo <= answer && answer <= hi && hi <= length &&
        JumpOptimum(rocks, budget, answer) && IntArray::full(a, n + 2, rocks)
    */
    while (lo < hi) {
        int mid = lo + (hi - lo + 1) / 2;
        if (feasible(a, n, mid, budget))
            lo = mid;
        else
            hi = mid - 1;
    }
    return lo;
}