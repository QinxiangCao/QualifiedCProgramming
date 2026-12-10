/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib */
/*@ Extern Coq
    (MinimumCardMoves : list Z -> Z -> Prop)
    (prefix_imbalance_count : list Z -> Z -> Z -> Z)
    (sum : list Z -> Z)
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (Z::divide : Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib */

int min_moves(int *a, int n)
/*@ With (cards : list Z)
    Require 1 <= n && n <= 100 &&
      Forall(Z::le(1), cards) && Forall(Z::ge(10000), cards) &&
      Z::divide(n, sum(cards)) &&
      IntArray::full(a, n, cards)
    Ensure MinimumCardMoves(cards, __return) && IntArray::full(a, n, cards)
*/
{
    int total = 0;
    int i = 0;
    /*@ Inv Assert
      a == a@pre && n == n@pre && 1 <= n && n <= 100 &&
      0 <= i && i <= n && 0 <= total && total <= 10000 * i &&
      total == sum(sublist(0, i, cards)) &&
      Forall(Z::le(1), cards) && Forall(Z::ge(10000), cards) &&
      (exists quotient, sum(cards) == n * quotient) &&
      IntArray::full(a, n, cards)
    */
    while (i < n) {
        total = total + a[i];
        i = i + 1;
    }
    int avg = total / n;
    int balance = 0;
    int moves = 0;
    i = 0;
    /*@ Inv Assert
      a == a@pre && n == n@pre && 1 <= n && n <= 100 &&
      0 <= i && i <= n - 1 && 0 <= moves && moves <= i &&
      total == sum(cards) && 0 <= total && total <= 1000000 &&
      1 <= avg && avg <= 10000 && sum(cards) == n * avg &&
      balance == sum(sublist(0, i, cards)) - i * avg &&
      -10000 * i <= balance && balance <= 10000 * i &&
      moves == prefix_imbalance_count(cards, avg, i) &&
      Forall(Z::le(1), cards) && Forall(Z::ge(10000), cards) &&
      IntArray::full(a, n, cards)
    */
    while (i < n - 1) {
        balance = balance + a[i] - avg;
        if (balance != 0) {
            moves = moves + 1;
        }
        i = i + 1;
    }
    return moves;
}
