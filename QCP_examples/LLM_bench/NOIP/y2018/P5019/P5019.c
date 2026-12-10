/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib */
/* NOIP 2018 P5019: Road Paving. */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5019.P5019_lib */
/*@ Extern Coq
      (MinimumRoadDays : list Z -> Z -> Prop)
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::ge : Z -> Z -> Prop)
*/
int P5019(int *depth, int n)
/*@ With (input : list Z)
    Require
      1 <= n && n <= 100000 &&
      Forall(Z::le(0), input) && Forall(Z::ge(10000), input) &&
      IntArray::full(depth, n, input)
    Ensure
      MinimumRoadDays(input, __return) && IntArray::full(depth, n, input)
*/
{
    int previous = 0;
    int answer = 0;
    /*@ Inv Assert
      depth == depth@pre && n == n@pre &&
      1 <= n && n <= 100000 && 0 <= i && i <= n &&
      0 <= previous && previous <= 10000 &&
      ((i == 0 && previous == 0) ||
       (0 < i && previous == input[i - 1])) &&
      0 <= answer && answer <= 10000 * i &&
      MinimumRoadDays(sublist(0, i, input), answer) &&
      Forall(Z::le(0), input) && Forall(Z::ge(10000), input) &&
      IntArray::full(depth, n, input)
    */
    for (int i = 0; i < n; ++i) {
        int current = depth[i];
        if (current > previous)
            answer += current - previous;
        previous = current;
    }
    return answer;
}