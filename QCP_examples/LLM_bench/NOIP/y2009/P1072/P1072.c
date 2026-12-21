/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1072.p1072_lib */
/*@ Extern
  (Z::gcd : Z -> Z -> Z)
  (p1072_pre : Z -> Z -> Z -> Z -> Prop)
  (p1072_spec : Z -> Z -> Z -> Z -> Z -> Prop)
  (count_processed_hankson_divisors : Z -> Z -> Z -> Z -> Z -> Z)
  (hankson_solution_indicator : Z -> Z -> Z -> Z -> Z -> Z)
*/
int positive_gcd(int left, int right)
/*@ Require 1 <= left && left <= 2000000000 &&
            1 <= right && right <= 2000000000
    Ensure 1 <= __return && __return <= 2000000000 &&
           __return == Z::gcd(left@pre, right@pre)
*/
{
    /*@ Inv
        1 <= left && left <= 2000000000 &&
        0 <= right && right <= 2000000000 &&
        Z::gcd(left, right) == Z::gcd(left@pre, right@pre)
    */
    while (right != 0) {
        int remainder = left % right;
        left = right;
        right = remainder;
    }
    return left;
}
int is_hankson_solution(int candidate, int a0, int a1, int b0, int b1)
/*@ Require p1072_pre(a0,a1,b0,b1) &&
            1 <= candidate && candidate <= b1 && b1 % candidate == 0
    Ensure __return == hankson_solution_indicator(a0,a1,b0,b1,candidate) &&
           0 <= __return && __return <= 1
*/
{
    int first_gcd = positive_gcd(candidate, a0);
    if (first_gcd != a1) return 0;
    int second_gcd = positive_gcd(candidate, b0);
    /* lcm(candidate,b0)=b1 iff candidate/gcd(candidate,b0)=b1/b0.
       b0 divides b1 by the official input promise; no product is formed. */
    if (candidate / second_gcd == b1 / b0) return 1;
    return 0;
}
int count_hankson_solutions(int a0, int a1, int b0, int b1)
/*@ Require p1072_pre(a0,a1,b0,b1)
    Ensure p1072_spec(a0,a1,b0,b1,__return) && 0 <= __return && __return <= b1
*/
{
    int divisor = 1;
    int answer = 0;
    /*@ Inv
        a0 == a0@pre && a1 == a1@pre &&
        b0 == b0@pre && b1 == b1@pre &&
        p1072_pre(a0,a1,b0,b1) &&
        1 <= divisor && divisor <= 44722 &&
        (divisor - 1) * (divisor - 1) <= b1 &&
        0 <= answer && answer <= 2 * (divisor - 1) &&
        answer == count_processed_hankson_divisors(a0,a1,b0,b1,divisor)
    */
    while (divisor <= b1 / divisor) {
        if (b1 % divisor == 0) {
            int partner = b1 / divisor;
            int lower_match = is_hankson_solution(divisor,a0,a1,b0,b1);
            answer = answer + lower_match;
            if (partner != divisor) {
                int upper_match = is_hankson_solution(partner,a0,a1,b0,b1);
                answer = answer + upper_match;
            }
        }
        divisor = divisor + 1;
    }
    return answer;
}
