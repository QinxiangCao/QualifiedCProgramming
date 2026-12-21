#include "int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1097.P1097_lib */
/*@ Extern
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (Permutation : list Z -> list Z -> Prop)
    (increasing : list Z -> Prop)
    (DistinctValueCount : list Z -> Z)
    (FrequencyTable : list Z -> list Z -> list Z -> Prop)
    (HeapRange : list Z -> Z -> Z -> Prop)
    (SiftReady : list Z -> Z -> Z -> Z -> Prop)
    (OrderedSuffix : list Z -> Z -> Prop)
*/

static void sift_down(int values[], int root, int end)
/*@ With (n : Z) (initial : list Z)
    Require 1 <= n && n <= 200000 && 0 <= root && root < end && end <= n &&
      SiftReady(initial, root, end, root) &&
      IntArray::full(values, n, initial)
    Ensure exists (after : list Z),
      Permutation(initial, after) &&
      HeapRange(after, root, end) &&
      (OrderedSuffix(initial, end) => OrderedSuffix(after, end)) &&
      IntArray::full(values, n, after)
*/
{
    /*@ Inv Assert exists (current : list Z),
        values == values@pre && end == end@pre &&
        1 <= n && n <= 200000 && 0 <= root@pre && root@pre <= root &&
        root < end && end <= n &&
        Permutation(initial, current) &&
        SiftReady(current, root@pre, end, root) &&
        (OrderedSuffix(initial, end) => OrderedSuffix(current, end)) &&
        IntArray::full(values, n, current)
    */
    while (2 * root + 1 < end) {
        int child = 2 * root + 1;
        if (child + 1 < end && values[child] < values[child + 1]) {
            child = child + 1;
        }
        if (values[root] >= values[child]) {
            break;
        }
        int saved = values[root];
        values[root] = values[child];
        values[child] = saved;
        root = child;
    }
}

static void sort_values(int values[], int n)
/*@ With (initial : list Z)
    Require 1 <= n && n <= 200000 &&
      IntArray::full(values, n, initial)
    Ensure exists (sorted : list Z),
      Permutation(initial, sorted) && increasing(sorted) &&
      IntArray::full(values, n, sorted)
*/
{
    /*@ Inv Assert exists (current : list Z),
        values == values@pre && n == n@pre &&
        1 <= n && n <= 200000 && 0 <= root && root <= n / 2 &&
        Permutation(initial, current) &&
        HeapRange(current, root, n) &&
        IntArray::full(values, n, current)
    */
    for (int root = n / 2; root > 0; --root) {
        sift_down(values, root - 1, n);
    }
    /*@ Inv Assert exists (current : list Z),
        values == values@pre && n == n@pre &&
        1 <= n && n <= 200000 && 0 <= end && end < n &&
        Permutation(initial, current) &&
        HeapRange(current, 0, end + 1) && OrderedSuffix(current, end + 1) &&
        IntArray::full(values, n, current)
    */
    for (int end = n - 1; end > 0; --end) {
        int saved = values[0];
        values[0] = values[end];
        values[end] = saved;
        /*@ Assert exists (current : list Z),
            values == values@pre && n == n@pre &&
            1 <= n && n <= 200000 && 0 < end && end < n &&
            Permutation(initial, current) && saved == current[end] &&
            SiftReady(current, 0, end, 0) && OrderedSuffix(current, end) &&
            IntArray::full(values, n, current)
        */
        sift_down(values, 0, end);
    }
}

int count_frequencies(int values[], int n, int distinct[], int counts[])
/*@ With (input : list Z) (old_distinct : list Z) (old_counts : list Z)
    Require 1 <= n && n <= 200000 && DistinctValueCount(input) <= 10000 &&
      Forall(Z::le(0), input) && Forall(Z::ge(1500000000), input) &&
      IntArray::full(values, n, input) *
      IntArray::full(distinct, n, old_distinct) *
      IntArray::full(counts, n, old_counts)
    Ensure exists (sorted : list Z) (keys : list Z) (frequencies : list Z),
      1 <= __return && __return <= n &&
      FrequencyTable(input, sublist(0, __return, keys), sublist(0, __return, frequencies)) &&
      IntArray::full(values, n, sorted) *
      IntArray::full(distinct, n, keys) *
      IntArray::full(counts, n, frequencies)
*/
{
    sort_values(values, n);
    int groups = 0;
    int start = 0;
    /*@ Inv Assert exists (sorted : list Z) (keys : list Z) (frequencies : list Z),
        values == values@pre && n == n@pre &&
        distinct == distinct@pre && counts == counts@pre &&
        1 <= n && n <= 200000 && 0 <= groups && groups <= start && start <= n &&
        (0 < start => 0 < groups) &&
        ((0 < start && start < n) => sorted[start - 1] < sorted[start]) &&
        Permutation(input, sorted) && increasing(sorted) &&
        FrequencyTable(sublist(0, start, sorted),
          sublist(0, groups, keys), sublist(0, groups, frequencies)) &&
        IntArray::full(values, n, sorted) *
        IntArray::full(distinct, n, keys) *
        IntArray::full(counts, n, frequencies)
    */
    while (start < n) {
        int value = values[start];
        int end = start + 1;
        /*@ Inv Assert exists (sorted : list Z) (keys : list Z) (frequencies : list Z),
            values == values@pre && n == n@pre &&
            distinct == distinct@pre && counts == counts@pre &&
            1 <= n && n <= 200000 && 0 <= groups && groups <= start &&
            start < end && end <= n &&
            ((0 < start && start < n) => sorted[start - 1] < sorted[start]) &&
            Permutation(input, sorted) && increasing(sorted) &&
            value == sorted[start] &&
            (forall (i : Z), (start <= i && i < end) => sorted[i] == value) &&
            FrequencyTable(sublist(0, start, sorted),
              sublist(0, groups, keys), sublist(0, groups, frequencies)) &&
            IntArray::full(values, n, sorted) *
            IntArray::full(distinct, n, keys) *
            IntArray::full(counts, n, frequencies)
        */
        while (end < n && values[end] == value) {
            ++end;
        }
        distinct[groups] = value;
        counts[groups] = end - start;
        ++groups;
        start = end;
    }
    return groups;
}
