/* NOIP 2008 Junior, P1055. Caller-owned NUL-terminated ISBN string. */
/* CharArray predicates and strategies are built into the current verifier. */
/*@ Extern (ISBNResult : list Z -> list Z -> Prop) */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1055.isbn_lib */
/* Function contract follows; separate declarations from the C signature. */
char *isbn_correct(char *s)
/*@ With (l : list Z)
    Require
      Zlength(l) == 14 &&
      (forall (i : Z),
        0 <= i && i < 11 && i != 1 && i != 5 =>
        48 <= Znth(i, l, 0) && Znth(i, l, 0) <= 57) &&
      Znth(1, l, 0) == 45 && Znth(5, l, 0) == 45 &&
      Znth(11, l, 0) == 45 && Znth(13, l, 0) == 0 &&
      ((48 <= Znth(12, l, 0) && Znth(12, l, 0) <= 57) ||
       Znth(12, l, 0) == 88) &&
      CharArray::full(s, 14, l)
    Ensure exists out,
      __return == s && ISBNResult(l, out) && CharArray::full(s, 14, out)
*/
{
    int sum = (s[0] - 48) + 2 * (s[2] - 48) + 3 * (s[3] - 48)
            + 4 * (s[4] - 48) + 5 * (s[6] - 48) + 6 * (s[7] - 48)
            + 7 * (s[8] - 48) + 8 * (s[9] - 48) + 9 * (s[10] - 48);
    int check = sum % 11;
    int code;
    if (check == 10) code = 88;
    else code = 48 + check;
    if (s[12] == code) {
        s[0] = 82;
        s[1] = 105;
        s[2] = 103;
        s[3] = 104;
        s[4] = 116;
        s[5] = 0;
        return s;
    }
    s[12] = code;
    return s;
}
