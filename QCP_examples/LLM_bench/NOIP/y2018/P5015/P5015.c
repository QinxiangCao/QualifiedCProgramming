/*@ Import Coq Require Import SimpleC.StdLib.string_lib */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5015.title_lib */
/*@ Extern
      (store_string : Z -> list Z -> Assertion)
      (valid_string : list Z -> Prop)
      (TitleCount : list Z -> Z)
 */
/*@ include strategies "../../../stdlib/string.strategies" */

int count_title(const char title[])
/*@ With (s : list Z)
    Require 1 <= Zlength(s) && Zlength(s) <= 7 &&
            valid_string(s) &&
            (forall (k : Z), 0 <= k && k < Zlength(s) =>
              (48 <= Znth(k, s, 0) && Znth(k, s, 0) <= 57) ||
              (65 <= Znth(k, s, 0) && Znth(k, s, 0) <= 90) ||
              (97 <= Znth(k, s, 0) && Znth(k, s, 0) <= 122) ||
              Znth(k, s, 0) == 32 || Znth(k, s, 0) == 10 ||
              Znth(k, s, 0) == 13) &&
            store_string(title, s)
    Ensure __return == TitleCount(s) && store_string(title, s)
 */
{
    int count = 0;
    /*@ Inv Assert
          title == title@pre && valid_string(s) &&
          1 <= Zlength(s) && Zlength(s) <= 7 &&
          0 <= i && i <= Zlength(s) &&
          0 <= count && count <= i &&
          count == TitleCount(sublist(0, i, s)) &&
          store_string(title, s)
     */
    for (int i = 0; title[i]; ++i)
        if (title[i] != ' ' && title[i] != 10 && title[i] != 13)
            ++count;
    return count;
}
