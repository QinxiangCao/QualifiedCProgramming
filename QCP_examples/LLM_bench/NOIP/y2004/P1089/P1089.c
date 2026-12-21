/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1089.P1089_lib */
/*@ Extern
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (SavingsPrefix : list Z -> Z -> Z -> Z -> Prop)
    (SavingsResult : list Z -> Z -> Prop)
 */

int savings_plan(const int budget[12])
/*@ With (budgets : list Z)
    Require
      Forall(Z::le(0), budgets) && Forall(Z::ge(349), budgets) &&
      IntArray::full(budget, 12, budgets)
    Ensure
      SavingsResult(budgets, __return) &&
      IntArray::full(budget, 12, budgets)
 */
{
    int cash = 0;
    int savings = 0;
    /*@ Inv Assert
      budget == budget@pre &&
      0 <= month && month <= 12 &&
      0 <= cash && cash < 100 &&
      0 <= savings && savings <= 3 * month &&
      Forall(Z::le(0), budgets) && Forall(Z::ge(349), budgets) &&
      SavingsPrefix(budgets, month, cash, savings) &&
      IntArray::full(budget, 12, budgets)
     */
    for (int month = 0; month < 12; ++month) {
        cash += 300 - budget[month];
        if (cash < 0) {
            return -(month + 1);
        }
        int deposit = cash / 100;
        savings += deposit;
        cash -= 100 * deposit;
    }
    return cash + 120 * savings;
}
