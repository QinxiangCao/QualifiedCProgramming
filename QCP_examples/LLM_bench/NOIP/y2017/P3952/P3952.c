#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3952.p3952_lib */
/*@ Extern
    (p3952_contains : list Z -> Z -> Z -> Z)
    (p3952_result : list Z -> list Z -> list Z -> Z -> Z)
    (p3952_input : Z -> Z -> list Z -> list Z -> list Z -> Prop)
    (p3952_prefix :
        list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
int active_variable(int *stack_vars, int capacity, int depth, int key)
/*@ With values
    Require
        1 <= capacity && capacity <= 100 &&
        0 <= depth && depth <= capacity &&
        IntArray::full(stack_vars, capacity, values)
    Ensure
        __return == p3952_contains(values, depth, key) &&
        0 <= __return && __return <= 1 &&
        IntArray::full(stack_vars, capacity, values)
*/
{
    int scanned = 0;
    /*@ Inv
        stack_vars == stack_vars@pre && capacity == capacity@pre &&
        depth == depth@pre && key == key@pre &&
        1 <= capacity && capacity <= 100 &&
        0 <= depth && depth <= capacity &&
        0 <= scanned && scanned <= depth &&
        p3952_contains(values, scanned, key) == 0 &&
        IntArray::full(stack_vars, capacity, values)
    */
    while (scanned < depth) {
        if (stack_vars[scanned] == key)
            return 1;
        scanned = scanned + 1;
    }
    return 0;
}

int judge_complexity(int lines, int claimed, int *variables, int *lower, int *upper, int *stack_vars, int *stack_ranks)
/*@ With vs ls hs initial_vars initial_ranks
    Require
        p3952_input(lines, claimed, vs, ls, hs) &&
        IntArray::full(variables, lines, vs) *
        IntArray::full(lower, lines, ls) *
        IntArray::full(upper, lines, hs) *
        IntArray::full(stack_vars, lines, initial_vars) *
        IntArray::full(stack_ranks, lines, initial_ranks)
    Ensure
        __return == p3952_result(vs, ls, hs, claimed) &&
        exists out_vars out_ranks,
            IntArray::full(variables, lines, vs) *
            IntArray::full(lower, lines, ls) *
            IntArray::full(upper, lines, hs) *
            IntArray::full(stack_vars, lines, out_vars) *
            IntArray::full(stack_ranks, lines, out_ranks)
*/
{
    int done = 0;
    int depth = 0;
    int maximum = 0;
    /*@ Inv exists sv sr,
        lines == lines@pre && claimed == claimed@pre &&
        variables == variables@pre && lower == lower@pre && upper == upper@pre &&
        stack_vars == stack_vars@pre && stack_ranks == stack_ranks@pre &&
        p3952_input(lines, claimed, vs, ls, hs) &&

        1 <= lines && lines <= 100 &&
        0 <= done && done <= lines &&
        0 <= depth && depth <= done &&
        0 <= maximum && maximum <= done &&
        p3952_prefix(vs, ls, hs, sv, sr, done, depth, maximum) &&

        IntArray::full(variables, lines, vs) *
        IntArray::full(lower, lines, ls) *
        IntArray::full(upper, lines, hs) *
        IntArray::full(stack_vars, lines, sv) *
        IntArray::full(stack_ranks, lines, sr)
    */
    while (done < lines) {
        int variable = variables[done];
        if (variable == -1) {
            if (depth == 0)
                return -1;
            depth = depth - 1;
        } else {
            int duplicate = active_variable(stack_vars, lines, depth, variable);
            if (duplicate == 1)
                return -1;
            int rank = 0;
            if (depth > 0)
                rank = stack_ranks[depth - 1];
            int low = lower[done];
            int high = upper[done];
            if (rank < 0 || low > high)
                rank = -1;
            else if (low < 100 && high == 100)
                rank = rank + 1;
            stack_vars[depth] = variable;
            stack_ranks[depth] = rank;
            depth = depth + 1;
            if (rank > maximum)
                maximum = rank;
        }
        done = done + 1;
    }
    if (depth != 0)
        return -1;
    if (maximum == claimed)
        return 1;
    return 0;
}
