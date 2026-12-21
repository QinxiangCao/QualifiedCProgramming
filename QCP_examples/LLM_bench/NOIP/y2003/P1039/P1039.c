/* Statements contain speaker, kind, and subject, in that order.
   Kinds 0/1 mean guilty/not guilty, and kind 2 means day equality.
   The input parser expands "I" to the speaker and drops unrelated lines. */

#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1039.P1039_lib */
/*@ Extern
    (FeasibleWorld : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (PossibleCulprit : list (list Z) -> Z -> Z -> Z -> Prop)
    (DetectiveResult : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (Said : list (list Z) -> Z -> Z -> Z -> Z -> bool)
    (ForcedCount : list (list Z) -> Z -> Z -> Z -> Z -> Z)
    (NoConflict : list (list Z) -> Z -> Z -> Z -> Prop)
    (DaysExcluded : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (Z::b2z : bool -> Z)
*/

int p1039_is_possible(int (*statements)[3], int statement_count,
                      int person_count, int liar_count, int guilty, int day)
/*@ With (rows : list (list Z))
    Require
        0 <= statement_count && statement_count <= 100 &&
        1 <= person_count && person_count <= 20 &&
        0 <= liar_count && liar_count <= person_count &&
        0 <= guilty && guilty < person_count && 0 <= day && day < 7 &&
        (forall (i : Z), (0 <= i && i < statement_count) =>
          (0 <= rows[i][0] && rows[i][0] < person_count &&
           0 <= rows[i][1] && rows[i][1] <= 2 &&
           0 <= rows[i][2] &&
           ((rows[i][1] == 2 && rows[i][2] < 7) ||
            (rows[i][1] != 2 && rows[i][2] < person_count)))) &&
        IntArray2::full(statements, statement_count, 3, rows)
    Ensure
        (__return == 1 &&
         FeasibleWorld(rows, person_count, liar_count, guilty, day) &&
         IntArray2::full(statements, statement_count, 3, rows)) ||
        (__return == 0 &&
         !FeasibleWorld(rows, person_count, liar_count, guilty, day) &&
         IntArray2::full(statements, statement_count, 3, rows))
*/
{
    int forced_liars = 0;
    int forced_truthful = 0;
    /*@ Inv Assert
        statements == statements@pre && statement_count == statement_count@pre &&
        person_count == person_count@pre && liar_count == liar_count@pre &&
        guilty == guilty@pre && day == day@pre &&
        0 <= statement_count && statement_count <= 100 &&
        1 <= person_count && person_count <= 20 &&
        0 <= person && person <= person_count &&
        0 <= forced_liars && forced_liars <= person &&
        0 <= forced_truthful && forced_truthful <= person &&
        ForcedCount(rows, guilty, day, person, 0) == forced_liars &&
        ForcedCount(rows, guilty, day, person, 1) == forced_truthful &&
        NoConflict(rows, guilty, day, person) &&
        (forall (i : Z), (0 <= i && i < statement_count) =>
          (0 <= rows[i][0] && rows[i][0] < person_count)) &&
        IntArray2::full(statements, statement_count, 3, rows)
    */
    for (int person = 0; person < person_count; ++person) {
        int said_true = 0;
        int said_false = 0;
        /*@ Inv Assert
            statements == statements@pre && statement_count == statement_count@pre &&
            person_count == person_count@pre && liar_count == liar_count@pre &&
            guilty == guilty@pre && day == day@pre &&
            0 <= statement_count && statement_count <= 100 &&
            1 <= person_count && person_count <= 20 &&
            0 <= person && person < person_count &&
            0 <= i && i <= statement_count &&
            0 <= forced_liars && forced_liars <= person &&
            0 <= forced_truthful && forced_truthful <= person &&
            ForcedCount(rows, guilty, day, person, 0) == forced_liars &&
            ForcedCount(rows, guilty, day, person, 1) == forced_truthful &&
            NoConflict(rows, guilty, day, person) &&
            said_true == Z::b2z(Said(sublist(0, i, rows), guilty, day, person, 1)) &&
            said_false == Z::b2z(Said(sublist(0, i, rows), guilty, day, person, 0)) &&
            0 <= said_true && said_true <= 1 && 0 <= said_false && said_false <= 1 &&
            (forall (j : Z), (0 <= j && j < statement_count) =>
              (0 <= rows[j][0] && rows[j][0] < person_count)) &&
            IntArray2::full(statements, statement_count, 3, rows)
        */
        for (int i = 0; i < statement_count; ++i) {
            if (statements[i][0] == person) {
                int kind = statements[i][1];
                int subject = statements[i][2];
                int holds;
                if (kind == 2) {
                    holds = subject == day;
                } else if (kind == 1) {
                    holds = subject != guilty;
                } else {
                    holds = subject == guilty;
                }
                if (holds) said_true = 1;
                else said_false = 1;
            }
        }
        if (said_true && said_false) return 0;
        forced_liars += said_false;
        forced_truthful += said_true;
    }
    return forced_liars <= liar_count && liar_count <= person_count - forced_truthful;
}

/* Person indices start at zero. -1 means impossible and -2 means ambiguous. */
int P1039(int (*statements)[3], int statement_count, int person_count, int liar_count)
/*@ With (rows : list (list Z))
    Require
        0 <= statement_count && statement_count <= 100 &&
        1 <= person_count && person_count <= 20 &&
        0 <= liar_count && liar_count <= person_count &&
        (forall (i : Z), (0 <= i && i < statement_count) =>
          (0 <= rows[i][0] && rows[i][0] < person_count &&
           0 <= rows[i][1] && rows[i][1] <= 2 &&
           0 <= rows[i][2] &&
           ((rows[i][1] == 2 && rows[i][2] < 7) ||
            (rows[i][1] != 2 && rows[i][2] < person_count)))) &&
        IntArray2::full(statements, statement_count, 3, rows)
    Ensure
        DetectiveResult(rows, person_count, liar_count, person_count, __return) &&
        IntArray2::full(statements, statement_count, 3, rows)
*/
{
    int result = -1;
    /*@ Inv Assert
        statements == statements@pre && statement_count == statement_count@pre &&
        person_count == person_count@pre && liar_count == liar_count@pre &&
        0 <= statement_count && statement_count <= 100 &&
        1 <= person_count && person_count <= 20 &&
        0 <= liar_count && liar_count <= person_count &&
        0 <= guilty && guilty <= person_count &&
        result != -2 && DetectiveResult(rows, person_count, liar_count, guilty, result) &&
        (forall (i : Z), (0 <= i && i < statement_count) =>
          (0 <= rows[i][0] && rows[i][0] < person_count &&
           0 <= rows[i][1] && rows[i][1] <= 2 &&
           0 <= rows[i][2] &&
           ((rows[i][1] == 2 && rows[i][2] < 7) ||
            (rows[i][1] != 2 && rows[i][2] < person_count)))) &&
        IntArray2::full(statements, statement_count, 3, rows)
    */
    for (int guilty = 0; guilty < person_count; ++guilty) {
        int day = 0;
        /*@ Inv Assert
            statements == statements@pre && statement_count == statement_count@pre &&
            person_count == person_count@pre && liar_count == liar_count@pre &&
            0 <= statement_count && statement_count <= 100 &&
            1 <= person_count && person_count <= 20 &&
            0 <= liar_count && liar_count <= person_count &&
            0 <= guilty && guilty < person_count && 0 <= day && day <= 7 &&
            result != -2 && DetectiveResult(rows, person_count, liar_count, guilty, result) &&
            DaysExcluded(rows, person_count, liar_count, guilty, day) &&
            (forall (i : Z), (0 <= i && i < statement_count) =>
              (0 <= rows[i][0] && rows[i][0] < person_count &&
               0 <= rows[i][1] && rows[i][1] <= 2 &&
               0 <= rows[i][2] &&
               ((rows[i][1] == 2 && rows[i][2] < 7) ||
                (rows[i][1] != 2 && rows[i][2] < person_count)))) &&
            IntArray2::full(statements, statement_count, 3, rows)
        */
        while (day < 7 &&
               !p1039_is_possible(statements, statement_count, person_count,
                                  liar_count, guilty, day)) {
            ++day;
        }
        if (day < 7) {
            if (result != -1) return -2;
            result = guilty;
        }
    }
    return result;
}
