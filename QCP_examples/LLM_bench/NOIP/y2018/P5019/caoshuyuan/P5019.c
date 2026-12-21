#include "../../../../../verification/verification_stdlib.h"
#include "../../../../../verification/verification_list.h"
#include "../../../../../verification/int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.caoshuyuan.road_lib */
/*@ Extern (MinimumRoadDays : list Z -> Z -> Prop)
               (RoadPotential : list Z -> Z) */

long long minimum_days(int n, const int depth[])
/*@ With (l : list Z)
    Require 1 <= n && n <= 100000 && Zlength(l) == n &&
      (forall j, 0 <= j && j < n =>
        0 <= Znth(j, l, 0) && Znth(j, l, 0) <= 10000) &&
      IntArray::full(depth, n, l)
    Ensure MinimumRoadDays(l, __return) && IntArray::full(depth, n, l)
*/
{
    long long days = depth[0];
    /*@ Inv Assert
      n == n@pre && depth == depth@pre &&
      1 <= n && n <= 100000 && 1 <= i && i <= n &&
      Zlength(l) == n &&
      (forall j, 0 <= j && j < n =>
        0 <= Znth(j, l, 0) && Znth(j, l, 0) <= 10000) &&
      0 <= days && days <= 10000 * i &&
      days == RoadPotential(sublist(0, i, l)) &&
      IntArray::full(depth, n, l)
    */
    for (int i = 1; i < n; ++i)
        if (depth[i] > depth[i - 1])
            days += depth[i] - depth[i - 1];
    return days;
}
