#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1063.P1063_lib */
/*@ Extern
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
      (NecklacePlan : list Z -> Z -> Z -> Z -> Z -> Prop)
      (NecklaceAnswer : list Z -> Z -> Z -> Prop)
      (NecklaceSolved : list Z -> Z -> list (list Z) -> Z -> Z -> Prop)
      (NecklaceSplitPrefix : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (NecklaceRingPrefix : list Z -> Z -> Z -> Z -> Prop)
 */

int max_necklace_energy(int n, const int heads[100], int energy[200][200])
/*@ With (labels : list Z) (initial : list (list Z))
    Require
      4 <= n && n <= 100 &&
      Forall(Z::le(1), labels) && Forall(Z::ge(1000), labels) &&
      (forall (i : Z) (v : Z),
        (0 <= i && i < n && NecklacePlan(labels, n, i, i + n - 1, v)) =>
        v <= 2100000000) &&
      IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, initial)
    Ensure
      exists (final : list (list Z)),
      NecklaceAnswer(labels, n, __return) &&
      IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, final)
 */
{
    /*@ Inv Assert
      exists (table : list (list Z)),
      n == n@pre && heads == heads@pre && energy == energy@pre &&
      4 <= n && n <= 100 && 0 <= start && start <= 2 * n &&
      Forall(Z::le(1), labels) && Forall(Z::ge(1000), labels) &&
      (forall (i : Z) (v : Z),
        (0 <= i && i < n && NecklacePlan(labels, n, i, i + n - 1, v)) =>
        v <= 2100000000) &&
      NecklaceSolved(labels, n, table, 1, start) &&
      IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, table)
     */
    for (int start = 0; start < 2 * n; ++start) {
        energy[start][start] = 0;
    }
    int answer = 0;
    /*@ Inv Assert
      exists (table : list (list Z)),
      n == n@pre && heads == heads@pre && energy == energy@pre &&
      4 <= n && n <= 100 && 2 <= length && length <= n + 1 &&
      Forall(Z::le(1), labels) && Forall(Z::ge(1000), labels) &&
      (forall (i : Z) (v : Z),
        (0 <= i && i < n && NecklacePlan(labels, n, i, i + n - 1, v)) =>
        v <= 2100000000) &&
      NecklaceSolved(labels, n, table, length, 0) &&
      (length <= n => answer == 0) &&
      (length == n + 1 => NecklaceAnswer(labels, n, answer)) &&
      IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, table)
     */
    for (int length = 2; length <= n; ++length) {
        /*@ Inv Assert
          exists (table : list (list Z)),
          n == n@pre && heads == heads@pre && energy == energy@pre &&
          4 <= n && n <= 100 && 2 <= length && length <= n &&
          0 <= start && start + length <= 2 * n + 1 &&
          Forall(Z::le(1), labels) && Forall(Z::ge(1000), labels) &&
          (forall (i : Z) (v : Z),
            (0 <= i && i < n && NecklacePlan(labels, n, i, i + n - 1, v)) =>
            v <= 2100000000) &&
          NecklaceSolved(labels, n, table, length, start) &&
          (length < n => answer == 0) &&
          (length == n => NecklaceRingPrefix(labels, n, start, answer)) &&
          IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, table)
         */
        for (int start = 0; start + length <= 2 * n; ++start) {
            int end = start + length - 1;
            int best = 0;
            /*@ Inv Assert
              exists (table : list (list Z)),
              n == n@pre && heads == heads@pre && energy == energy@pre &&
              4 <= n && n <= 100 && 2 <= length && length <= n &&
              0 <= start && end == start + length - 1 && end < 2 * n &&
              start <= split && split <= end &&
              0 <= start % n && start % n < n &&
              0 <= (split + 1) % n && (split + 1) % n < n &&
              0 <= (end + 1) % n && (end + 1) % n < n &&
              Forall(Z::le(1), labels) && Forall(Z::ge(1000), labels) &&
              (forall (i : Z) (v : Z),
                (0 <= i && i < n && NecklacePlan(labels, n, i, i + n - 1, v)) =>
                v <= 2100000000) &&
              NecklaceSolved(labels, n, table, length, start) &&
              NecklaceSplitPrefix(labels, n, start, end, split, best) &&
              (length < n => answer == 0) &&
              (length == n => NecklaceRingPrefix(labels, n, start, answer)) &&
              IntArray::full(heads, n, labels) * IntArray2::full(energy, 200, 200, table)
             */
            for (int split = start; split < end; ++split) {
                int gain = heads[start % n] * heads[(split + 1) % n] *
                           heads[(end + 1) % n];
                int candidate = energy[start][split] + energy[split + 1][end] + gain;
                if (candidate > best) {
                    best = candidate;
                }
            }
            energy[start][end] = best;
            if (length == n && best > answer) {
                answer = best;
            }
        }
    }
    return answer;
}
