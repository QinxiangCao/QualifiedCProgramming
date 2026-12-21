/*@ Extern (Zabs : Z -> Z) */

long long llabs(long long x)
/*@ Require -9223372036854775807 <= x && x <= 9223372036854775807 && emp
    Ensure __return == Zabs(x) && emp
 */
{
    if (x < 0)
        return -x;
    else
        return x;
}

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5016.dragon_lib */
/*@ Extern
      (PartialBalance : list Z -> Z -> Z -> Z -> Z -> Z)
      (MoraleGap : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z)
      (LeastGapCamp : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 */

int choose_camp(int n, const long long soldiers[], int middle,
                int first, long long reinforcement, long long available)
/*@ With (s : list Z)
    Require 3 <= n && n <= 100000 &&
            1 < middle && middle < n &&
            1 <= first && first <= n &&
            1 <= reinforcement && reinforcement <= 1000000000 &&
            1 <= available && available <= 1000000000 &&
            (forall (j : Z), 1 <= j && j <= n =>
              1 <= Znth(j, s, 0) && Znth(j, s, 0) <= 1000000000) &&
            Int64Array::full(soldiers, n + 1, s)
    Ensure LeastGapCamp(s, n, middle, first, reinforcement, available, n, __return) &&
           Int64Array::full(soldiers, n + 1, s)
 */
{
    long long balance = reinforcement * (middle - first);
    /*@ Inv Assert
          n == n@pre && soldiers == soldiers@pre &&
          middle == middle@pre && first == first@pre &&
          reinforcement == reinforcement@pre && available == available@pre &&
          3 <= n && n <= 100000 &&
          1 < middle && middle < n &&
          1 <= first && first <= n &&
          1 <= reinforcement && reinforcement <= 1000000000 &&
          1 <= available && available <= 1000000000 &&
          1 <= i && i <= n + 1 &&
          (forall (j : Z), 1 <= j && j <= n =>
            1 <= Znth(j, s, 0) && Znth(j, s, 0) <= 1000000000) &&
          balance == PartialBalance(s, middle, first, reinforcement, i) &&
          -5000100000000000000 <= balance && balance <= 5000100000000000000 &&
          Int64Array::full(soldiers, n + 1, s)
     */
    for (int i = 1; i <= n; ++i)
        balance += soldiers[i] * (middle - i);
    int answer = 1;
    long long best = llabs(balance + available * (middle - 1));
    /*@ Inv Assert
          n == n@pre && soldiers == soldiers@pre &&
          middle == middle@pre && first == first@pre &&
          reinforcement == reinforcement@pre && available == available@pre &&
          3 <= n && n <= 100000 &&
          1 < middle && middle < n &&
          1 <= first && first <= n &&
          1 <= reinforcement && reinforcement <= 1000000000 &&
          1 <= available && available <= 1000000000 &&
          2 <= i && i <= n + 1 && 1 <= answer && answer < i &&
          balance == PartialBalance(s, middle, first, reinforcement, n + 1) &&
          -5000100000000000000 <= balance && balance <= 5000100000000000000 &&
          0 <= best && best <= 5000200000000000000 &&
          best == MoraleGap(s, n, middle, first, reinforcement, available, answer) &&
          LeastGapCamp(s, n, middle, first, reinforcement, available, i - 1, answer) &&
          Int64Array::full(soldiers, n + 1, s)
     */
    for (int i = 2; i <= n; ++i) {
        long long difference = llabs(balance + available * (middle - i));
        if (difference < best) {
            best = difference;
            answer = i;
        }
    }
    return answer;
}
