/*@ Extern (Zabs : Z -> Z) (Zgcd : Z -> Z -> Z)
      (alignment : Z -> Z -> Z)
      (aligned_lcm : Z -> Z -> Z -> Z)
      (ChordMinimum : Z -> Z -> Z -> Prop)
      (ChordDivisorsCovered : Z -> Z -> Z -> Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18115.chord_lib */

int abs(int x)
/*@ Require INT_MIN < x && x <= INT_MAX
    Ensure __return == Zabs(x) */
{
    if (x < 0) {
        return -x;
    } else {
        return x;
    }
}

int gcd(int x, int y)
/*@ Require 0 <= x && x <= 1999999998 &&
            0 <= y && y <= 1999999998
    Ensure __return == Zgcd(x,y) */
{
    if (y == 0) {
        return abs(x);
    } else {
        return gcd(y, x % y);
    }
}

long long candidate_lcm(int a, int b, int divisor)
/*@ Require 1 <= a && a <= 1000000000 &&
            1 <= b && b <= 1000000000 &&
            1 <= divisor && divisor <= 999999999
    Ensure __return == aligned_lcm(a,b,divisor) &&
           1 <= __return && __return < 4000000000000000000 */
{
    int extra = (divisor - a % divisor) % divisor;
    int first = a + extra;
    int second = b + extra;
    return (long long)(first / gcd(first, second)) * second;
}

long long shortest_chord(int a, int b)
/*@ Require 1 <= a && a <= 1000000000 &&
            1 <= b && b <= 1000000000
    Ensure ChordMinimum(a,b,__return) */
{
    if (a == b) {
        return a;
    }
    int difference = abs(a - b);
    long long answer = (long long)(a / gcd(a, b)) * b;
    int divisor = 1;
    /*@ Inv Assert
        a == a@pre && b == b@pre &&
        1 <= a && a <= 1000000000 &&
        1 <= b && b <= 1000000000 && a != b &&
        difference == Zabs(a-b) &&
        1 <= difference && difference <= 999999999 &&
        1 <= divisor && divisor <= 31623 &&
        1 <= answer && answer <= 1000000000000000000 &&
        ChordDivisorsCovered(a,b,divisor,answer)
    */
    while ((long long)divisor * divisor <= difference) {
        if (difference % divisor == 0) {
            long long value = candidate_lcm(a, b, divisor);
            if (value < answer) {
                answer = value;
            }
            value = candidate_lcm(a, b, difference / divisor);
            if (value < answer) {
                answer = value;
            }
        }
        divisor = divisor + 1;
    }
    return answer;
}
