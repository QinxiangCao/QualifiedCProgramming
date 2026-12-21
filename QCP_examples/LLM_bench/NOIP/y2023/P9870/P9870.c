#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9870.p9870_lib */
/*@ Extern
    (DirectedExtremum : list Z -> Z -> Z -> Z -> Prop)
    (LessPath : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (ConstantSignExpansion : list Z -> list Z -> Prop)
    (AlignmentFrontier : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/

int extreme_position(int *values, int length, int direction)
/*@ With (data : list Z)
    Require 1 <= length && length <= 500000 && direction * direction == 1 &&
        (forall (index : Z), (0 <= index && index < length) =>
            (0 <= Znth(index, data, 0) && Znth(index, data, 0) < 1000000000)) &&
        IntArray::full(values, length, data)
    Ensure 0 <= __return && __return < length &&
        DirectedExtremum(data, length, direction, __return) &&
        IntArray::full(values, length, data)
*/
{
    int selected = 0;
    int index = 1;
    /*@ Inv Assert
        values == values@pre && length == length@pre && direction == direction@pre &&
        1 <= index && index <= length && length <= 500000 && 0 <= selected && selected < index &&
        direction * direction == 1 && (forall (index : Z), (0 <= index && index < length) =>
            (0 <= Znth(index, data, 0) && Znth(index, data, 0) < 1000000000)) &&
        DirectedExtremum(data, index, direction, selected) &&
        IntArray::full(values, length, data)
    */
    while (index < length) {
        if (direction * (values[index] - values[selected]) > 0) {
            selected = index;
        }
        index++;
    }
    return selected;
}

int scan_less_path(int *smaller, int *larger, int smaller_length, int larger_length,
                   int first_row, int first_column, int last_row, int last_column, int step)
/*@ With (xs ys : list Z)
    Require 1 <= smaller_length && smaller_length <= 500000 && 1 <= larger_length && larger_length <= 500000 &&
        (forall (index : Z), (0 <= index && index < smaller_length) =>
            (0 <= Znth(index, xs, 0) && Znth(index, xs, 0) < 1000000000)) &&
        (forall (index : Z), (0 <= index && index < larger_length) =>
            (0 <= Znth(index, ys, 0) && Znth(index, ys, 0) < 1000000000)) &&
        0 <= first_row && first_row < smaller_length && 0 <= last_row && last_row < smaller_length &&
        0 <= first_column && first_column < larger_length && 0 <= last_column && last_column < larger_length &&
        step * step == 1 && 0 <= step * (last_row - first_row) && 0 <= step * (last_column - first_column) &&
        DirectedExtremum(xs, smaller_length, -1, last_row) &&
        IntArray::full(smaller, smaller_length, xs) * IntArray::full(larger, larger_length, ys)
    Ensure ((__return == 1 && LessPath(xs, ys, first_row, first_column, step, last_row, last_column)) || (__return == 0 && !LessPath(xs, ys, first_row, first_column, step, last_row, last_column))) &&
        IntArray::full(smaller, smaller_length, xs) * IntArray::full(larger, larger_length, ys)
*/
{
    int row = first_row;
    int column = first_column;
    int row_minimum = 1000000000;
    int column_maximum = -1;

    /*@ Inv Assert
        smaller == smaller@pre && larger == larger@pre &&
        smaller_length == smaller_length@pre && larger_length == larger_length@pre &&
        first_row == first_row@pre && first_column == first_column@pre &&
        last_row == last_row@pre && last_column == last_column@pre && step == step@pre &&
        1 <= smaller_length && smaller_length <= 500000 &&
        1 <= larger_length && larger_length <= 500000 &&
        (forall (index : Z), (0 <= index && index < smaller_length) =>
            (0 <= Znth(index, xs, 0) && Znth(index, xs, 0) < 1000000000)) &&
        (forall (index : Z), (0 <= index && index < larger_length) =>
            (0 <= Znth(index, ys, 0) && Znth(index, ys, 0) < 1000000000)) &&
        0 <= first_row && first_row < smaller_length && 0 <= last_row && last_row < smaller_length &&
        0 <= first_column && first_column < larger_length &&
        0 <= last_column && last_column < larger_length &&
        step * step == 1 && 0 <= step * (last_row - first_row) &&
        0 <= step * (last_column - first_column) &&
        DirectedExtremum(xs, smaller_length, -1, last_row) &&
        -1 <= row && row <= smaller_length && -1 <= column && column <= larger_length &&
        ((step == 1 &&
            first_row <= row && row <= last_row + 1 &&
            first_column <= column && column <= last_column + 1) ||
            (step == -1 &&
            first_row >= row && row >= last_row - 1 &&
            first_column >= column && column >= last_column - 1)) &&
        0 <= row_minimum && row_minimum <= 1000000000 &&
        -1 <= column_maximum && column_maximum < 1000000000 &&
        (row == first_row || column != first_column) &&
        (column == last_column + step || Znth(column, ys, 0) <= row_minimum) &&
        AlignmentFrontier(xs, ys, first_row, first_column, row, column, step,
            row_minimum, column_maximum) &&
        IntArray::full(smaller, smaller_length, xs) *
        IntArray::full(larger, larger_length, ys)
    */
    while (row != last_row + step) {
        int current = smaller[row];
        if (current < row_minimum) {
            row_minimum = current;
            /*@ Inv Assert
                smaller == smaller@pre && larger == larger@pre &&
                smaller_length == smaller_length@pre && larger_length == larger_length@pre &&
                first_row == first_row@pre && first_column == first_column@pre &&
                last_row == last_row@pre && last_column == last_column@pre && step == step@pre &&
                1 <= smaller_length && smaller_length <= 500000 &&
                1 <= larger_length && larger_length <= 500000 &&
                (forall (index : Z), (0 <= index && index < smaller_length) =>
                    (0 <= Znth(index, xs, 0) && Znth(index, xs, 0) < 1000000000)) &&
                (forall (index : Z), (0 <= index && index < larger_length) =>
                    (0 <= Znth(index, ys, 0) && Znth(index, ys, 0) < 1000000000)) &&
                0 <= first_row && first_row < smaller_length &&
                0 <= last_row && last_row < smaller_length &&
                0 <= first_column && first_column < larger_length &&
                0 <= last_column && last_column < larger_length &&
                step * step == 1 && 0 <= step * (last_row - first_row) &&
                0 <= step * (last_column - first_column) &&
                DirectedExtremum(xs, smaller_length, -1, last_row) &&
                -1 <= row && row <= smaller_length && -1 <= column && column <= larger_length &&
                ((step == 1 &&
                    first_row <= row && row <= last_row &&
                    first_column <= column && column <= last_column + 1) ||
                    (step == -1 &&
                    first_row >= row && row >= last_row &&
                    first_column >= column && column >= last_column - 1)) &&
                0 <= row && row < smaller_length &&
                row_minimum == current && current == Znth(row, xs, 0) &&
                0 <= current && current < 1000000000 &&
                ((column == first_column) => row == first_row) &&
                -1 <= column_maximum && column_maximum < 1000000000 &&
                AlignmentFrontier(xs, ys, first_row, first_column, row + step, column, step,
                    row_minimum, column_maximum) &&
                IntArray::full(smaller, smaller_length, xs) *
                IntArray::full(larger, larger_length, ys)
            */
            while (column != last_column + step && larger[column] > row_minimum) {
                int candidate = larger[column];
                if (candidate > column_maximum) {
                    column_maximum = candidate;
                }
                column += step;
            }
        }
        if (current >= column_maximum) {
            return 0;
        }
        row += step;
    }
    return column == last_column + step;
}

int ordered_expansion_exists(int *smaller, int *larger, int smaller_length, int larger_length)
/*@ With (xs ys : list Z)
    Require 1 <= smaller_length && smaller_length <= 500000 && 1 <= larger_length && larger_length <= 500000 &&
        (forall (index : Z), (0 <= index && index < smaller_length) =>
            (0 <= Znth(index, xs, 0) && Znth(index, xs, 0) < 1000000000)) &&
        (forall (index : Z), (0 <= index && index < larger_length) =>
            (0 <= Znth(index, ys, 0) && Znth(index, ys, 0) < 1000000000)) &&
        IntArray::full(smaller, smaller_length, xs) * IntArray::full(larger, larger_length, ys)
    Ensure ((__return == 1 && LessPath(xs, ys, 0, 0, 1, smaller_length - 1, larger_length - 1)) || (__return == 0 && !LessPath(xs, ys, 0, 0, 1, smaller_length - 1, larger_length - 1))) &&
        IntArray::full(smaller, smaller_length, xs) * IntArray::full(larger, larger_length, ys)
*/
{
    int minimum_position = extreme_position(smaller, smaller_length, -1);
    int maximum_position = extreme_position(larger, larger_length, 1);
    if (scan_less_path(smaller, larger, smaller_length, larger_length, 0, 0,
                       minimum_position, maximum_position, 1) == 0) {
        return 0;
    }
    return scan_less_path(smaller, larger, smaller_length, larger_length,
                          smaller_length - 1, larger_length - 1,
                          minimum_position, maximum_position, -1);
}

int expansion_exists(int *left, int *right, int left_length, int right_length)
/*@ With (xs ys : list Z)
    Require 1 <= left_length && left_length <= 500000 && 1 <= right_length && right_length <= 500000 &&
        (forall (index : Z), (0 <= index && index < left_length) =>
            (0 <= Znth(index, xs, 0) && Znth(index, xs, 0) < 1000000000)) &&
        (forall (index : Z), (0 <= index && index < right_length) =>
            (0 <= Znth(index, ys, 0) && Znth(index, ys, 0) < 1000000000)) &&
        IntArray::full(left, left_length, xs) * IntArray::full(right, right_length, ys)
    Ensure ((__return == 1 && ConstantSignExpansion(xs, ys)) || (__return == 0 && !ConstantSignExpansion(xs, ys))) &&
        IntArray::full(left, left_length, xs) * IntArray::full(right, right_length, ys)
*/
{
    if (left[0] < right[0]) {
        return ordered_expansion_exists(left, right, left_length, right_length);
    }
    if (right[0] < left[0]) {
        return ordered_expansion_exists(right, left, right_length, left_length);
    }
    return 0;
}
