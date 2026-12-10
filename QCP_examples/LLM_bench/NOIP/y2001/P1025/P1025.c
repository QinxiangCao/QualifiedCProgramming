/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib */
/*@ Extern Coq
      (PartitionCount : Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib */

int count_partitions(int n, int k)
/*@ Require
      0 <= n && n <= 200 && 0 <= k && k <= 6 && emp
    Ensure
      PartitionCount(n@pre, k@pre, __return) && emp
 */
{
    if (n < 0 || k < 0) return 0;
    if (n == 0 && k == 0) return 1;
    if (n == 0 || k == 0) return 0;
    if (k == 1) return 1;
    if (n < k) return 0;
    return count_partitions(n - 1, k - 1) + count_partitions(n - k, k);
}

