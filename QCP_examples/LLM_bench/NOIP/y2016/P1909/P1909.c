/*@ Extern
      (PackageMinimum : Z -> Z -> Z -> Z -> Prop)
      (BuyingPencils : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1909.pencils_lib */

int package_cost(int n, int quantity, int price)
/*@ Require 1 <= n && n <= 10000 &&
            1 <= quantity && quantity <= 10000 &&
            1 <= price && price <= 10000
    Ensure PackageMinimum(n, quantity, price, __return)
*/
{
    int packs = (n + quantity - 1) / quantity;
    return packs * price;
}

int buy_pencils(int n, int q1, int p1, int q2, int p2, int q3, int p3)
/*@ Require 1 <= n && n <= 10000 &&
            1 <= q1 && q1 <= 10000 && 1 <= p1 && p1 <= 10000 &&
            1 <= q2 && q2 <= 10000 && 1 <= p2 && p2 <= 10000 &&
            1 <= q3 && q3 <= 10000 && 1 <= p3 && p3 <= 10000
    Ensure BuyingPencils(n, q1, p1, q2, p2, q3, p3, __return)
*/
{
    int best = package_cost(n, q1, p1);
    int second = package_cost(n, q2, p2);
    int third = package_cost(n, q3, p3);
    if (second < best) {
        best = second;
    }
    if (third < best) {
        best = third;
    }
    return best;
}
