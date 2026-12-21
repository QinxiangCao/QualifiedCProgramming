#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1051.p1051_lib */
/*@ Extern
    (scholarship : Z -> Z -> Z -> Z -> Z -> Z)
    (ScholarshipSummary : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
*/

int scholarship_amount(int final_score, int class_score, int is_cadre,
                       int is_western, int paper_count)
/*@ Require 0 <= final_score && final_score <= 100 &&
            0 <= class_score && class_score <= 100 &&
            0 <= is_cadre && is_cadre <= 1 &&
            0 <= is_western && is_western <= 1 &&
            0 <= paper_count && paper_count <= 10
    Ensure __return == scholarship(final_score, class_score, is_cadre, is_western, paper_count) &&
           0 <= __return && __return <= 15850
*/
{
    int amount = 0;
    if (final_score > 80 && paper_count > 0)
        amount += 8000;
    if (final_score > 85 && class_score > 80)
        amount += 4000;
    if (final_score > 90)
        amount += 2000;
    if (final_score > 85 && is_western == 1)
        amount += 1000;
    if (class_score > 80 && is_cadre == 1)
        amount += 850;
    return amount;
}

int scholarship_summary(int count, int records[][5], int *highest, int *total)
/*@ With (rows : list (list Z))
    Require 1 <= count && count <= 100 && Zlength(rows) == count &&
            (forall (k : Z), (0 <= k && k < count) =>
                Zlength(rows[k]) == 5 &&
                0 <= rows[k][0] && rows[k][0] <= 100 &&
                0 <= rows[k][1] && rows[k][1] <= 100 &&
                0 <= rows[k][2] && rows[k][2] <= 1 &&
                0 <= rows[k][3] && rows[k][3] <= 1 &&
                0 <= rows[k][4] && rows[k][4] <= 10) &&
            (exists (winner : Z), 0 <= winner && winner < count &&
                 0 < scholarship(rows[winner][0], rows[winner][1], rows[winner][2],
                                 rows[winner][3], rows[winner][4])) &&
            IntArray2::full(records, count, 5, rows) *
            undef_data_at(highest, int) * undef_data_at(total, int)
    Ensure exists highest_award total_award,
           ScholarshipSummary(rows, count, __return, highest_award, total_award) &&
           IntArray2::full(records, count, 5, rows) *
           store(highest, int, highest_award) * store(total, int, total_award)
*/
{
    int best_index = 0;
    int best_amount = 0;
    int total_amount = 0;

    /*@ Inv Assert
        count == count@pre && records == records@pre &&
        highest == highest@pre && total == total@pre &&
        1 <= count && count <= 100 && Zlength(rows) == count &&
        0 <= i && i <= count &&
        0 <= best_amount && best_amount <= 15850 &&
        0 <= total_amount && total_amount <= i * 15850 &&
        (forall (k : Z), (0 <= k && k < count) =>
                Zlength(rows[k]) == 5 &&
                0 <= rows[k][0] && rows[k][0] <= 100 &&
                0 <= rows[k][1] && rows[k][1] <= 100 &&
                0 <= rows[k][2] && rows[k][2] <= 1 &&
                0 <= rows[k][3] && rows[k][3] <= 1 &&
                0 <= rows[k][4] && rows[k][4] <= 10) &&
        ((i == 0 && best_index == 0 && best_amount == 0 && total_amount == 0) ||
         (0 < i && ScholarshipSummary(rows, i, best_index, best_amount, total_amount))) &&
        IntArray2::full(records, count, 5, rows) *
        undef_data_at(highest, int) * undef_data_at(total, int)
    */
    for (int i = 0; i < count; ++i) {
        int amount = scholarship_amount(records[i][0], records[i][1],
                                        records[i][2], records[i][3],
                                        records[i][4]);
        if (amount > best_amount) {
            best_amount = amount;
            best_index = i;
        }
        total_amount += amount;
    }
    *highest = best_amount;
    *total = total_amount;
    return best_index;
}
