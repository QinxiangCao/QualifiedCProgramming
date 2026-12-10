/*@ Import Lean import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib */
/*@ Import Lean open SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1017.P1017_lib */
/*@ Extern Coq
    (NegBaseValue : Z -> list Z -> Z)
    (NegativeBaseRepresentation : Z -> Z -> list Z -> Prop)
    (NegBaseMagnitude : Z -> Z)
    (Z::pow : Z -> Z -> Z)
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::gt : Z -> Z -> Prop)
*/
int P1017(int n, int base, int *digits)
/*@ Require -37336 <= n && n <= 37336 && -20 <= base && base <= -2 &&
      IntArray::full_shape(digits, 32)
    Ensure exists contents,
      NegativeBaseRepresentation(n@pre, base, sublist(0, __return, contents)) &&
      IntArray::full(digits, 32, contents)
*/
{
    int len = 0;
    /*@ Inv Assert exists contents,
        base == base@pre && digits == digits@pre &&
        -20 <= base && base <= -2 &&
        -37336 <= n && n <= 37336 &&
        -37336 <= n@pre && n@pre <= 37336 &&
        0 <= len && len < 32 &&
        Z::pow(2, len) * NegBaseMagnitude(n) <= 112008 &&
        NegBaseValue(base, sublist(0, len, contents)) + Z::pow(base, len) * n == n@pre &&
        Forall(Z::le(0), sublist(0, len, contents)) &&
        Forall(Z::gt(-base), sublist(0, len, contents)) &&
        (n@pre == 0 => n == 0 && len <= 1) &&
        (0 < len && n == 0 && n@pre != 0 => contents[len - 1] != 0) &&
        IntArray::full(digits, 32, contents)
    */
    while (len == 0 || n != 0) {
        int rem = n % base;
        n = n / base;
        if (rem < 0) {
            rem -= base;
            ++n;
        }
        digits[len] = rem;
        ++len;
    }
    return len;
}