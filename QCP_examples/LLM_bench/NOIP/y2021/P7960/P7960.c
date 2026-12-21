#include "int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7960.p7960_lib */
/*@ Extern
    (ContainsDecimalSeven : Z -> Prop)
    (RemainingDigitsContainSeven : Z -> Z -> Prop)
    (SieveAfterEarlierDivisors : list Z -> Z -> Prop)
    (SieveDuringMultiples : list Z -> Z -> Z -> Prop)
    (NextReportableNumber : Z -> Z -> Prop)
    (CompletedAnswerSuffix : list Z -> Z -> Prop)
    (NumberGameAnswer : Z -> Z -> Prop)
*/

int has_seven_digit(int value)
/*@
    Require 0 <= value && value <= 10000000
    Ensure (__return == 1 && ContainsDecimalSeven(value@pre)) ||
           (__return == 0 && !ContainsDecimalSeven(value@pre))
*/
{
    /*@ Inv Assert
        0 <= value && value <= 10000000 &&
        RemainingDigitsContainSeven(value@pre, value)
    */
    while (value > 0) {
        if (value % 10 == 7) {
            return 1;
        }
        value = value / 10;
    }
    return 0;
}

void build_number_answers(int *forbidden, int *answers)
/*@ With (before_flags before_answers : list Z)
    Require (forall (number : Z), (1 <= number && number <= 10000000) =>
                 Znth(number, before_flags, 0) == 0) &&
            IntArray::full(forbidden, 10000001, before_flags) *
            IntArray::full(answers, 10000001, before_answers)
    Ensure exists (after_flags after_answers : list Z),
           CompletedAnswerSuffix(after_answers, 0) &&
           IntArray::full(forbidden@pre, 10000001, after_flags) *
           IntArray::full(answers@pre, 10000001, after_answers)
*/
{
    int seed = 1;
    /*@ Inv Assert exists (flags : list Z),
        1 <= seed && seed <= 10000001 &&
        forbidden == forbidden@pre && answers == answers@pre &&
        SieveAfterEarlierDivisors(flags, seed) &&
        IntArray::full(forbidden, 10000001, flags) *
        IntArray::full(answers, 10000001, before_answers)
    */
    while (seed <= 10000000) {
        if (forbidden[seed] == 0) {
            if (has_seven_digit(seed) != 0) {
                int multiple = seed;
                /*@ Inv Assert exists (flags : list Z),
                    1 <= seed && seed <= 10000000 &&
                    seed <= multiple && multiple <= 10000000 + seed &&
                    multiple % seed == 0 &&
                    forbidden == forbidden@pre && answers == answers@pre &&
                    ContainsDecimalSeven(seed) &&
                    SieveDuringMultiples(flags, seed, multiple) &&
                    IntArray::full(forbidden, 10000001, flags) *
                    IntArray::full(answers, 10000001, before_answers)
                */
                while (multiple <= 10000000) {
                    forbidden[multiple] = 1;
                    multiple = multiple + seed;
                }
            }
        }
        seed = seed + 1;
    }

    int next_reportable = 10000001;
    int number = 10000000;
    /*@ Inv Assert exists (flags built_answers : list Z),
        0 <= number && number <= 10000000 &&
        forbidden == forbidden@pre && answers == answers@pre &&
        seed == 10000001 &&
        SieveAfterEarlierDivisors(flags, 10000001) &&
        NextReportableNumber(number, next_reportable) &&
        CompletedAnswerSuffix(built_answers, number) &&
        IntArray::full(forbidden, 10000001, flags) *
        IntArray::full(answers, 10000001, built_answers)
    */
    while (number >= 1) {
        if (forbidden[number] != 0) {
            answers[number] = -1;
        } else {
            answers[number] = next_reportable;
            next_reportable = number;
        }
        number = number - 1;
    }
}

int number_game_answer(int *answers, int number)
/*@ With (built_answers : list Z)
    Require 1 <= number && number <= 10000000 &&
            CompletedAnswerSuffix(built_answers, 0) &&
            IntArray::full(answers, 10000001, built_answers)
    Ensure NumberGameAnswer(number@pre, __return) &&
           IntArray::full(answers@pre, 10000001, built_answers)
*/
{
    return answers[number];
}
