/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib */
/*@ Printing Lean Name Z::eq := Eq */
/* NOIP 2018 P5020: Money System. */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib */
/*@ Extern Coq
    (Permutation : list Z -> list Z -> Prop)
    (NoDup : {A} -> list A -> Prop)
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (Z::eq : Z -> Z -> Prop)
    (increasing : list Z -> Prop)
    (MinimumMoneyTypes : list Z -> Z -> Prop)
    (DpReachableTable : list Z -> list Z -> Z -> Prop)
    (DpCoinInnerProgress : list Z -> Z -> list Z -> Z -> Z -> Prop)
*/
static void sort_coins(int *a, int n)
/*@ With (input : list Z)
    Require 1 <= n && n <= 100 &&
      Forall(Z::le(1), input) && Forall(Z::ge(25000), input) &&
      IntArray::full(a, n, input)
    Ensure exists sorted,
      Permutation(input, sorted) && increasing(sorted) &&
      Forall(Z::le(1), sorted) && Forall(Z::ge(25000), sorted) &&
      IntArray::full(a, n, sorted)
*/
{
    /*@ Inv Assert exists current,
      a == a@pre && n == n@pre && 1 <= n && n <= 100 &&
      1 <= i && i <= n && Permutation(input, current) &&
      increasing(sublist(0, i, current)) &&
      Forall(Z::le(1), current) && Forall(Z::ge(25000), current) &&
      IntArray::full(a, n, current)
    */
    for (int i = 1; i < n; ++i) {
        int x = a[i];
        int j = i;
        /*@ Inv Assert exists current,
          a == a@pre && n == n@pre && 1 <= n && n <= 100 &&
          1 <= i && i < n && 0 <= j && j <= i &&
          1 <= x && x <= 25000 &&
          Permutation(input, replace_Znth(j, x, current)) &&
          increasing(sublist(0, j, current)) &&
          increasing(sublist(j + 1, i + 1, current)) &&
          (forall p, (j < p && p <= i) => x < current[p]) &&
          (forall p q, (0 <= p && p < j && j < q && q <= i) => current[p] <= current[q]) &&
          Forall(Z::le(1), current) && Forall(Z::ge(25000), current) &&
          IntArray::full(a, n, current)
        */
        while (j > 0 && a[j - 1] > x) {
            a[j] = a[j - 1];
            --j;
        }
        a[j] = x;
    }
}
int P5020(int *a, int n, int *work)
/*@ With (input : list Z)
    Require 1 <= n && n <= 100 && NoDup(input) &&
      Forall(Z::le(1), input) && Forall(Z::ge(25000), input) &&
      IntArray::full(a, n, input) * IntArray::full_shape(work, 25001)
    Ensure MinimumMoneyTypes(input, __return) &&
      IntArray::full_shape(a, n) * IntArray::full_shape(work, 25001)
*/
{
    sort_coins(a, n);
    int limit = a[n - 1];
    /*@ Inv Assert exists coins table,
      a == a@pre && n == n@pre && work == work@pre &&
      1 <= n && n <= 100 && 1 <= limit && limit <= 25000 &&
      limit == coins[n - 1] &&
      Permutation(input, coins) && increasing(coins) &&
      Forall(Z::le(1), coins) && Forall(Z::ge(25000), coins) &&
      0 <= s && s <= limit + 1 && Forall(Z::eq(0), sublist(0, s, table)) &&
      IntArray::full(a, n, coins) * IntArray::full(work, 25001, table)
    */
    for (int s = 0; s <= limit; ++s)
        work[s] = 0;
    work[0] = 1;
    int answer = 0;
    /*@ Inv Assert exists coins table,
      a == a@pre && n == n@pre && work == work@pre &&
      1 <= n && n <= 100 && 1 <= limit && limit <= 25000 &&
      limit == coins[n - 1] &&
      Permutation(input, coins) && increasing(coins) &&
      Forall(Z::le(1), coins) && Forall(Z::ge(25000), coins) &&
      0 <= i && i <= n && 0 <= answer && answer <= i &&
      MinimumMoneyTypes(sublist(0, i, coins), answer) &&
      DpReachableTable(sublist(0, i, coins), table, limit + 1) &&
      IntArray::full(a, n, coins) * IntArray::full(work, limit + 1, table) *
      IntArray::seg_shape(work, limit + 1, 25001)
    */
    for (int i = 0; i < n; ++i) {
        int coin = a[i];
        /*@ Assert exists coins table,
          a == a@pre && n == n@pre && work == work@pre &&
          1 <= n && n <= 100 && 1 <= limit && limit <= 25000 &&
          limit == coins[n - 1] &&
          Permutation(input, coins) && increasing(coins) &&
          Forall(Z::le(1), coins) && Forall(Z::ge(25000), coins) &&
          0 <= i && i < n && coin == coins[i] && 1 <= coin && coin <= limit &&
          0 <= answer && answer <= i &&
          MinimumMoneyTypes(sublist(0, i, coins), answer) &&
          DpReachableTable(sublist(0, i, coins), table, limit + 1) &&
          IntArray::full(a, n, coins) * IntArray::full(work, limit + 1, table) *
          IntArray::seg_shape(work, limit + 1, 25001)
        */
        if (work[coin] == 0)
            ++answer;
        /*@ Inv Assert exists coins table,
          a == a@pre && n == n@pre && work == work@pre &&
          1 <= n && n <= 100 && 1 <= limit && limit <= 25000 &&
          limit == coins[n - 1] &&
          Permutation(input, coins) && increasing(coins) &&
          Forall(Z::le(1), coins) && Forall(Z::ge(25000), coins) &&
          0 <= i && i < n && coin == coins[i] &&
          1 <= coin && coin <= limit && coin <= s && s <= limit + 1 &&
          0 <= answer && answer <= i + 1 &&
          MinimumMoneyTypes(sublist(0, i + 1, coins), answer) &&
          DpCoinInnerProgress(sublist(0, i, coins), coin, table, s, limit) &&
          IntArray::full(a, n, coins) * IntArray::full(work, limit + 1, table) *
          IntArray::seg_shape(work, limit + 1, 25001)
        */
        for (int s = coin; s <= limit; ++s) {
            if (work[s - coin] != 0)
                work[s] = 1;
        }
    }
    return answer;
}
