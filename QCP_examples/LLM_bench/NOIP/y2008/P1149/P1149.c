/* NOIP 2008 Senior P1149; decimal representations have no leading zero. */
/*@ Extern
    (DigitCost : Z -> Z)
    (DecimalCost : Z -> Z -> Prop)
    (MatchSpec : Z -> Z -> Prop)
    (MatchPrefixCount : Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1149.matches_lib */
/* Logical declarations end here; function contracts follow. */
int match_digit(int digit)
/*@ Require 0 <= digit && digit <= 9
    Ensure __return == DigitCost(digit) && 2 <= __return && __return <= 7
*/
{
    if (digit == 1) return 2;
    if (digit == 7) return 3;
    if (digit == 4) return 4;
    if (digit == 2 || digit == 3 || digit == 5) return 5;
    if (digit == 8) return 7;
    return 6;
}

int match_equations(int n, int *cost)
/*@ Require 1 <= n && n <= 24 && IntArray::undef_full(cost,19999)
    Ensure exists q, MatchSpec(n,__return) &&
      Zlength(q) == 19999 && IntArray::full(cost,19999,q)
*/
{
    int i = 0;
    /*@ Inv Assert exists q,
        n == n@pre && cost == cost@pre && 1 <= n && n <= 24 &&
        0 <= i && i <= 19999 && Zlength(q) == i &&
        (10 <= i => 0 <= i/10 && i/10 < i && 0 <= i%10 && i%10 <= 9) &&
        (forall (j: Z), 0 <= j && j < i =>
          DecimalCost(j,Znth(j,q,0)) &&
          2 <= Znth(j,q,0) && Znth(j,q,0) <= 7*(j+1)) &&
        IntArray::seg(cost,0,i,q) * IntArray::undef_seg(cost,i,19999)
    */
    while (i < 19999) {
        if (i < 10) cost[i] = match_digit(i);
        else cost[i] = cost[i / 10] + match_digit(i % 10);
        i = i + 1;
    }
    int answer = 0;
    int a = 0;
    /*@ Inv Assert exists q,
        n == n@pre && cost == cost@pre && 1 <= n && n <= 24 &&
        i == 19999 && 0 <= a && a <= 10000 &&
        0 <= answer && answer <= a*10000 &&
        MatchPrefixCount(n,a,0,answer) && Zlength(q) == 19999 &&
        (forall (j: Z), 0 <= j && j < 19999 =>
          DecimalCost(j,Znth(j,q,0)) &&
          2 <= Znth(j,q,0) && Znth(j,q,0) <= 7*(j+1)) &&
        IntArray::full(cost,19999,q)
    */
    while (a < 10000) {
        int b = 0;
        /*@ Inv Assert exists q,
            n == n@pre && cost == cost@pre && 1 <= n && n <= 24 &&
            i == 19999 && 0 <= a && a < 10000 && 0 <= b && b <= 10000 &&
            0 <= answer && answer <= a*10000+b &&
            MatchPrefixCount(n,a,b,answer) && Zlength(q) == 19999 &&
            (forall (j: Z), 0 <= j && j < 19999 =>
              DecimalCost(j,Znth(j,q,0)) &&
              2 <= Znth(j,q,0) && Znth(j,q,0) <= 7*(j+1)) &&
            IntArray::full(cost,19999,q)
        */
        while (b < 10000) {
            int used = cost[a] + cost[b] + cost[a + b] + 4;
            if (used == n) answer = answer + 1;
            b = b + 1;
        }
        a = a + 1;
    }
    return answer;
}
