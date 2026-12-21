#include "int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9869.p9869_lib */
/*@ Extern
    (MinimumUnknownFixedPoint : Z -> Z -> list Z -> list Z -> Z -> Prop)
    (RepresentsAssignments : Z -> Z -> list Z -> list Z -> list Z -> Prop)
    (ClassifiedVariables : Z -> list Z -> list Z -> Prop)
    (ClassifiedUnknownCount : Z -> list Z -> Z)
    (CurrentDependencyWalk : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
    (UnwindingClassification : Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop)
*/

int minimum_unknown_count(
    int variable_count, int instruction_count, const int *destinations,
    const int *operands, int *expressions, int *states, int *path)
/*@ With (targets : list Z) (encoded : list Z)
        (initial_expressions : list Z) (initial_states : list Z) (initial_path : list Z)
    Require
        1 <= variable_count && variable_count <= 100000 &&
        1 <= instruction_count && instruction_count <= 100000 &&
        (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
            (1 <= targets[step_index] && targets[step_index] <= variable_count &&
             -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
        IntArray::full(destinations, instruction_count, targets) *
        IntArray::full(operands, instruction_count, encoded) *
        IntArray::full(expressions, variable_count + 1, initial_expressions) *
        IntArray::full(states, variable_count + 1, initial_states) *
        IntArray::full(path, variable_count, initial_path)
    Ensure exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
        MinimumUnknownFixedPoint(variable_count, instruction_count, targets, encoded, __return) &&
        IntArray::full(destinations, instruction_count, targets) *
        IntArray::full(operands, instruction_count, encoded) *
        IntArray::full(expressions, variable_count + 1, expr_values) *
        IntArray::full(states, variable_count + 1, state_values) *
        IntArray::full(path, variable_count, path_values)
*/
{
    int known_constant = variable_count + 1;
    /*@ Inv Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
        variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
        destinations == destinations@pre && operands == operands@pre &&
        expressions == expressions@pre && states == states@pre && path == path@pre &&
        known_constant == variable_count + 1 &&
        1 <= variable_count && variable_count <= 100000 &&
        1 <= instruction_count && instruction_count <= 100000 &&
        (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
            (1 <= targets[step_index] && targets[step_index] <= variable_count &&
            -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
        1 <= index && index <= variable_count + 1 &&
        (forall (node : Z), (1 <= node && node < index) =>
            (expr_values[node] == node && state_values[node] == -1)) &&
        IntArray::full(destinations, instruction_count, targets) *
        IntArray::full(operands, instruction_count, encoded) *
        IntArray::full(expressions, variable_count + 1, expr_values) *
        IntArray::full(states, variable_count + 1, state_values) *
        IntArray::full(path, variable_count, path_values)
    */
    for (int index = 1; index <= variable_count; ++index) {
        expressions[index] = index;
        states[index] = -1;
    }

    /*@ Inv Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
        variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
        destinations == destinations@pre && operands == operands@pre &&
        expressions == expressions@pre && states == states@pre && path == path@pre &&
        known_constant == variable_count + 1 &&
        1 <= variable_count && variable_count <= 100000 &&
        1 <= instruction_count && instruction_count <= 100000 &&
        (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
            (1 <= targets[step_index] && targets[step_index] <= variable_count &&
            -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
        0 <= step && step <= instruction_count &&
        (forall (node : Z), (1 <= node && node <= variable_count) =>
            (-known_constant <= expr_values[node] && expr_values[node] <= known_constant)) &&
        (forall (node : Z), (1 <= node && node <= variable_count) => state_values[node] == -1) &&
        RepresentsAssignments(variable_count, step, targets, encoded, expr_values) &&
        IntArray::full(destinations, instruction_count, targets) *
        IntArray::full(operands, instruction_count, encoded) *
        IntArray::full(expressions, variable_count + 1, expr_values) *
        IntArray::full(states, variable_count + 1, state_values) *
        IntArray::full(path, variable_count, path_values)
    */
    for (int step = 0; step < instruction_count; ++step) {
        int destination = destinations[step];
        int operand = operands[step];
        if (0 < operand && operand <= variable_count) {
            expressions[destination] = expressions[operand];
        } else if (-variable_count <= operand && operand < 0) {
            expressions[destination] = -expressions[-operand];
        } else {
            expressions[destination] = operand;
        }
    }

    int answer = 0;
    /*@ Inv Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
        variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
        destinations == destinations@pre && operands == operands@pre &&
        expressions == expressions@pre && states == states@pre && path == path@pre &&
        known_constant == variable_count + 1 &&
        1 <= variable_count && variable_count <= 100000 &&
        1 <= instruction_count && instruction_count <= 100000 &&
        (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
            (1 <= targets[step_index] && targets[step_index] <= variable_count &&
            -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
        1 <= start && start <= variable_count + 1 &&
        (forall (node : Z), (1 <= node && node < start) => 0 <= state_values[node]) &&
        (forall (node : Z), (1 <= node && node <= variable_count) =>
            (-known_constant <= expr_values[node] && expr_values[node] <= known_constant)) &&
        (forall (node : Z), (1 <= node && node <= variable_count) =>
            (-1 <= state_values[node] && state_values[node] <= 1)) &&
        RepresentsAssignments(variable_count, instruction_count, targets, encoded, expr_values) &&
        ClassifiedVariables(variable_count, expr_values, state_values) &&
        0 <= answer && answer <= variable_count &&
        answer == ClassifiedUnknownCount(variable_count, state_values) &&
        IntArray::full(destinations, instruction_count, targets) *
        IntArray::full(operands, instruction_count, encoded) *
        IntArray::full(expressions, variable_count + 1, expr_values) *
        IntArray::full(states, variable_count + 1, state_values) *
        IntArray::full(path, variable_count, path_values)
    */
    for (int start = 1; start <= variable_count; ++start) {
        if (states[start] == -1) {
            int vertex = start;
            int depth = 0;
            int parity = 0;
            /*@ Inv Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
                variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
                destinations == destinations@pre && operands == operands@pre &&
                expressions == expressions@pre && states == states@pre && path == path@pre &&
                known_constant == variable_count + 1 &&
                1 <= variable_count && variable_count <= 100000 &&
                1 <= instruction_count && instruction_count <= 100000 &&
                (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
                    (1 <= targets[step_index] && targets[step_index] <= variable_count &&
                    -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
                1 <= start && start <= variable_count &&
                (forall (node : Z), (1 <= node && node < start) => 0 <= state_values[node]) &&
                (forall (node : Z), (1 <= node && node <= variable_count) =>
                    (-known_constant <= expr_values[node] && expr_values[node] <= known_constant)) &&
                (forall (node : Z), (1 <= node && node <= variable_count) =>
                    (-3 <= state_values[node] && state_values[node] <= 1)) &&
                RepresentsAssignments(variable_count, instruction_count, targets, encoded, expr_values) &&
                ClassifiedVariables(variable_count, expr_values, state_values) &&
                0 <= answer && answer <= variable_count &&
                answer == ClassifiedUnknownCount(variable_count, state_values) &&
                0 <= vertex && vertex <= known_constant && 0 <= depth && depth <= variable_count &&
                0 <= parity && parity <= 1 &&
                CurrentDependencyWalk(variable_count, start, vertex, depth, parity,
                    expr_values, state_values, path_values) &&
                IntArray::full(destinations, instruction_count, targets) *
                IntArray::full(operands, instruction_count, encoded) *
                IntArray::full(expressions, variable_count + 1, expr_values) *
                IntArray::full(states, variable_count + 1, state_values) *
                IntArray::full(path, variable_count, path_values)
            */
            while (0 < vertex && vertex <= variable_count && states[vertex] == -1) {
                /*@ Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
                    variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
                    destinations == destinations@pre && operands == operands@pre &&
                    expressions == expressions@pre && states == states@pre && path == path@pre &&
                    known_constant == variable_count + 1 &&
                    1 <= variable_count && variable_count <= 100000 &&
                    1 <= instruction_count && instruction_count <= 100000 &&
                    (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
                        (1 <= targets[step_index] && targets[step_index] <= variable_count &&
                         -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
                    1 <= start && start <= variable_count &&
                    (forall (node : Z), (1 <= node && node < start) => 0 <= state_values[node]) &&
                    (forall (node : Z), (1 <= node && node <= variable_count) =>
                        (-known_constant <= expr_values[node] && expr_values[node] <= known_constant)) &&
                    (forall (node : Z), (1 <= node && node <= variable_count) =>
                        (-3 <= state_values[node] && state_values[node] <= 1)) &&
                    RepresentsAssignments(variable_count, instruction_count, targets, encoded, expr_values) &&
                    ClassifiedVariables(variable_count, expr_values, state_values) &&
                    0 <= answer && answer <= variable_count &&
                    answer == ClassifiedUnknownCount(variable_count, state_values) &&
                    0 <= vertex && vertex <= known_constant && 0 <= depth && depth <= variable_count &&
                    0 <= parity && parity <= 1 &&
                    CurrentDependencyWalk(variable_count, start, vertex, depth, parity,
                        expr_values, state_values, path_values) &&
                    1 <= vertex && vertex <= variable_count && state_values[vertex] == -1 && depth < variable_count &&
                    IntArray::full(destinations, instruction_count, targets) *
                    IntArray::full(operands, instruction_count, encoded) *
                    IntArray::full(expressions, variable_count + 1, expr_values) *
                    IntArray::full(states, variable_count + 1, state_values) *
                    IntArray::full(path, variable_count, path_values)
                */
                states[vertex] = -2 - parity;
                path[depth] = vertex;
                ++depth;

                int expression = expressions[vertex];
                if (expression < 0) {
                    parity = 1 - parity;
                    expression = -expression;
                }
                vertex = expression;
            }

            int forced_unknown = 0;
            if (vertex == 0) {
                forced_unknown = 1;
            } else if (vertex != known_constant) {
                int state = states[vertex];
                if (state == 1) {
                    forced_unknown = 1;
                } else if (state < -1 && state != -2 - parity) {
                    forced_unknown = 1;
                }
            }

            /*@ Inv Assert exists (expr_values : list Z) (state_values : list Z) (path_values : list Z),
                variable_count == variable_count@pre && instruction_count == instruction_count@pre &&
                destinations == destinations@pre && operands == operands@pre &&
                expressions == expressions@pre && states == states@pre && path == path@pre &&
                known_constant == variable_count + 1 &&
                1 <= variable_count && variable_count <= 100000 &&
                1 <= instruction_count && instruction_count <= 100000 &&
                (forall (step_index : Z), (0 <= step_index && step_index < instruction_count) =>
                    (1 <= targets[step_index] && targets[step_index] <= variable_count &&
                    -variable_count - 1 <= encoded[step_index] && encoded[step_index] <= variable_count + 1)) &&
                1 <= start && start <= variable_count &&
                (forall (node : Z), (1 <= node && node < start) => 0 <= state_values[node]) &&
                (forall (node : Z), (1 <= node && node <= variable_count) =>
                    (-known_constant <= expr_values[node] && expr_values[node] <= known_constant)) &&
                (forall (node : Z), (1 <= node && node <= variable_count) =>
                    (-3 <= state_values[node] && state_values[node] <= 1)) &&
                RepresentsAssignments(variable_count, instruction_count, targets, encoded, expr_values) &&
                ClassifiedVariables(variable_count, expr_values, state_values) &&
                0 <= answer && answer <= variable_count &&
                answer == ClassifiedUnknownCount(variable_count, state_values) &&
                0 <= depth && depth <= variable_count && 0 <= forced_unknown && forced_unknown <= 1 &&
                0 <= vertex && vertex <= known_constant && 0 <= parity && parity <= 1 &&
                (forall (slot : Z), (0 <= slot && slot < depth) =>
                    (1 <= path_values[slot] && path_values[slot] <= variable_count)) &&
                UnwindingClassification(variable_count, depth, forced_unknown,
                    expr_values, state_values, path_values) &&
                ((0 < depth && path_values[0] == start) ||
                    (0 <= state_values[start] && depth == 0)) &&
                IntArray::full(destinations, instruction_count, targets) *
                IntArray::full(operands, instruction_count, encoded) *
                IntArray::full(expressions, variable_count + 1, expr_values) *
                IntArray::full(states, variable_count + 1, state_values) *
                IntArray::full(path, variable_count, path_values)
            */
            while (0 < depth) {
                --depth;
                int path_vertex = path[depth];
                states[path_vertex] = forced_unknown;
                answer += forced_unknown;
            }
        }
    }
    return answer;
}
