/*@ Extern
      (MinimumMoney : list Z -> Z -> Prop)
      (MoneyTable : list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (MoneyRepresents : list Z -> Z -> Prop)
      (Permutation : list Z -> list Z -> Prop)
      (increasing : list Z -> Prop)
      (range_nondecreasing : list Z -> Z -> Z -> Prop)
      (same_outside_range : list Z -> list Z -> Z -> Z -> Prop)
      (partitioned_at : list Z -> Z -> Z -> Z -> Prop)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (NoDup : {A} -> list A -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan.money_lib */


static unsigned char reachable[25001];

/* Typed integer sorting reused from repository source dated 2026-09-15. */
void swap(int *arr, int i, int j)
/*@ With (n : Z) (l : list Z)
    Require 0 <= n && n <= 100 && 0 <= i && i < n &&
            0 <= j && j < n && Zlength(l) <= n && n <= Zlength(l) &&
            IntArray::full(arr, n, l)
    Ensure Zlength(l) == n &&
      Zlength(replace_Znth(j, Znth(i, l, 0), replace_Znth(i, Znth(j, l, 0), l))) == n &&
      IntArray::full(arr, n,
        replace_Znth(j, Znth(i, l, 0), replace_Znth(i, Znth(j, l, 0), l)))
 */
{
  int tmp = arr[i];
  arr[i] = arr[j];
  arr[j] = tmp;
}

int partition(int *arr, int n, int low, int high)
/*@ With (l : list Z)
    Require 1 <= n && n <= 100 && 0 <= low && low <= high &&
            high < n && Zlength(l) == n && IntArray::full(arr, n, l)
    Ensure exists l1,
      Zlength(l) == n && Zlength(l1) == n &&
      low <= __return && __return <= high &&
      Permutation(l, l1) && same_outside_range(l, l1, low, high) &&
      partitioned_at(l1, low, high, __return) && IntArray::full(arr, n, l1)
 */
{
  int pivot = arr[high];
  int i = low - 1;
  /*@ Inv Assert exists l1,
      arr == arr@pre && n == n@pre && low == low@pre && high == high@pre &&
      1 <= n && n <= 100 && 0 <= low && low <= high && high < n &&
      Zlength(l) == n && Zlength(l1) == n &&
      pivot == Znth(high, l, 0) && Znth(high, l1, 0) == pivot &&
      low - 1 <= i && i < j && low <= j && j <= high &&
      Permutation(l, l1) && same_outside_range(l, l1, low, high) &&
      (forall (k : Z), (low <= k && k <= i) => (Znth(k, l1, 0) <= pivot)) &&
      (forall (k : Z), (i < k && k < j) => (pivot < Znth(k, l1, 0))) &&
      IntArray::full(arr, n, l1)
   */
  for (int j = low; j < high; j++) {
    if (arr[j] <= pivot) {
      i++;
      swap(arr, i, j);
    }
  }

  swap(arr, i + 1, high);
  return i + 1 ;
}

void quicksort_range(int *arr, int n, int left, int right)
/*@ With (l : list Z)
    Require 1 <= n && n <= 100 && 0 <= left && left <= n &&
      -1 <= right && right < n && Zlength(l) == n && IntArray::full(arr, n, l)
    Ensure exists l1,
      Zlength(l) == n && Zlength(l1) == n &&
      Permutation(l, l1) && same_outside_range(l, l1, left, right) &&
      range_nondecreasing(l1, left, right) && IntArray::full(arr, n, l1)
 */
{
  if (left < right) {
    int p = partition(arr, n, left, right);
    if (p > left) {
      quicksort_range(arr, n, left, p - 1);
    }
    if (p < right) {
      quicksort_range(arr, n, p + 1, right);
    }
  }
  return ;
}

void quicksort(int *arr, int n)
/*@ With (l : list Z)
    Require 1 <= n && n <= 100 && Zlength(l) == n && IntArray::full(arr, n, l)
    Ensure exists l1,
      Zlength(l) == n && Zlength(l1) == n &&
      Permutation(l, l1) && increasing(l1) && IntArray::full(arr, n, l1)
 */
{
  quicksort_range(arr, n, 0, n - 1);
  return ;
}

int essential_coins(int n, int coins[])
/*@ With (input : list Z)
    Require
      1 <= n && n <= 100 && Zlength(input) == n && NoDup(input) &&
      (forall (k : Z), (0 <= k && k < n) =>
        (1 <= Znth(k, input, 0) && Znth(k, input, 0) <= 25000)) &&
      IntArray::full(coins, n, input) *
      UCharArray::undef_full(reachable, 25001)
    Ensure
      exists sorted table limit,
      MinimumMoney(input, __return) &&
      Zlength(input) == n && Zlength(sorted) == n &&
      Zlength(table) == limit + 1 && 1 <= limit && limit <= 25000 &&
      IntArray::full(coins, n, sorted) *
      UCharArray::seg(reachable, 0, limit + 1, table) *
      UCharArray::undef_seg(reachable, limit + 1, 25001)
 */
{
    quicksort(coins, n);
    int limit = coins[n - 1], answer = 0;
    /*@ Inv Assert exists sorted zeroes,
      coins == coins@pre && n == n@pre && 1 <= n && n <= 100 &&
      Zlength(input) == n && Zlength(sorted) == n && Zlength(zeroes) == clear &&
      Permutation(input, sorted) && increasing(sorted) &&
      (forall (k : Z), (0 <= k && k < n) =>
        (1 <= Znth(k, sorted, 0) && Znth(k, sorted, 0) <= 25000)) &&
      limit == Znth(n - 1, sorted, 0) && 1 <= limit && limit <= 25000 &&
      answer == 0 && 0 <= clear && clear <= limit + 1 &&
      (forall (k : Z), (0 <= k && k < clear) => Znth(k, zeroes, 0) == 0) &&
      IntArray::full(coins, n, sorted) *
      UCharArray::seg(reachable, 0, clear, zeroes) *
      UCharArray::undef_seg(reachable, clear, 25001)
     */
    for (int clear = 0; clear <= limit; ++clear) {
        reachable[clear] = 0;
    }
    reachable[0] = 1;
    /*@ Inv Assert exists sorted table,
      coins == coins@pre && n == n@pre && 1 <= n && n <= 100 &&
      Zlength(input) == n && Zlength(sorted) == n && Zlength(table) == limit + 1 &&
      Permutation(input, sorted) && increasing(sorted) &&
      (forall (k : Z), (0 <= k && k < n) =>
        (1 <= Znth(k, sorted, 0) && Znth(k, sorted, 0) <= 25000)) &&
      limit == Znth(n - 1, sorted, 0) && 1 <= limit && limit <= 25000 &&
      0 <= i && i <= n && 0 <= answer && answer <= i &&
      MinimumMoney(sublist(0, i, sorted), answer) &&
      MoneyTable(sublist(0, i, sorted), sublist(0, i, sorted), table, 0, limit) &&
      IntArray::full(coins, n, sorted) *
      UCharArray::seg(reachable, 0, limit + 1, table) *
      UCharArray::undef_seg(reachable, limit + 1, 25001)
     */
    for (int i = 0; i < n; ++i) {
        int coin = coins[i];
        /*@ Assert exists sorted table,
          coins == coins@pre && n == n@pre && 1 <= n && n <= 100 &&
          Zlength(input) == n && Zlength(sorted) == n && Zlength(table) == limit + 1 &&
          Permutation(input, sorted) && increasing(sorted) &&
          (forall (k : Z), (0 <= k && k < n) =>
            (1 <= Znth(k, sorted, 0) && Znth(k, sorted, 0) <= 25000)) &&
          limit == Znth(n - 1, sorted, 0) && 1 <= limit && limit <= 25000 &&
          0 <= i && i < n && coin == Znth(i, sorted, 0) &&
          1 <= coin && coin <= limit && 0 <= answer && answer <= i &&
          MinimumMoney(sublist(0, i, sorted), answer) &&
          MoneyTable(sublist(0, i, sorted), sublist(0, i, sorted), table, 0, limit) &&
          IntArray::full(coins, n, sorted) *
          UCharArray::seg(reachable, 0, limit + 1, table) *
          UCharArray::undef_seg(reachable, limit + 1, 25001)
         */
        if (reachable[coin]) continue;
        ++answer;
        /*@ Inv Assert exists sorted table,
          coins == coins@pre && n == n@pre && 1 <= n && n <= 100 &&
          Zlength(input) == n && Zlength(sorted) == n && Zlength(table) == limit + 1 &&
          Permutation(input, sorted) && increasing(sorted) &&
          (forall (k : Z), (0 <= k && k < n) =>
            (1 <= Znth(k, sorted, 0) && Znth(k, sorted, 0) <= 25000)) &&
          limit == Znth(n - 1, sorted, 0) && 1 <= limit && limit <= 25000 &&
          0 <= i && i < n && coin == Znth(i, sorted, 0) &&
          1 <= coin && coin <= limit && coin <= value && value <= limit + 1 &&
          1 <= answer && answer <= i + 1 &&
          MinimumMoney(sublist(0, i + 1, sorted), answer) &&
          MoneyTable(sublist(0, i, sorted), sublist(0, i + 1, sorted), table, value, limit) &&
          IntArray::full(coins, n, sorted) *
          UCharArray::seg(reachable, 0, limit + 1, table) *
          UCharArray::undef_seg(reachable, limit + 1, 25001)
         */
        for (int value = coin; value <= limit; ++value)
            if (reachable[value - coin]) reachable[value] = 1;
    }
    return answer;
}
