/*@ Extern
      (DecimalTwos : Z -> Z)
      (DigitStatistics : Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1179.digit_statistics_lib */
/* Logical declarations end here; function contracts follow. */

int count_twos(int x)
/*@ Require 0 <= x && x <= 100000
    Ensure __return == DecimalTwos(x) && 0 <= __return && __return <= 6
*/
{
    int count = 0;
    /*@ Inv Assert
        0 <= x && x <= 100000 && 0 <= count && count <= 6 &&
        count + DecimalTwos(x) == DecimalTwos(x@pre)
    */
    while (x > 0) {
        if (x % 10 == 2) {
            count = count + 1;
        }
        x = x / 10;
    }
    return count;
}

int digit_statistics(int left, int right)
/*@ Require 1 <= left && left <= right && right <= 100000
    Ensure DigitStatistics(left, right, __return)
*/
{
    int answer = 0;
    int value = left;
    /*@ Inv Assert
        left == left@pre && right == right@pre &&
        1 <= left && left <= right && right <= 100000 &&
        left <= value && value <= right + 1 &&
        0 <= answer && answer <= 6 * (value - left) &&
        DigitStatistics(left, value - 1, answer)
    */
    while (value <= right) {
        answer = answer + count_twos(value);
        value = value + 1;
    }
    return answer;
}
