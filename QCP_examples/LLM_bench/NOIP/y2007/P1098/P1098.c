#include "int_array_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1098.P1098_lib */
/*@ Extern
    (RangeExpandable : Z -> Z -> Prop)
    (InputASCII : Z -> Prop)
    (Forall : {A} -> (A -> Prop) -> list A -> Prop)
    (RenderRangeCharacter : Z -> Z -> Z)
    (RangeCode : Z -> Z -> Z -> Z -> Z)
    (RepeatASCII : Z -> Z -> list Z)
    (RangeFillPrefix : Z -> Z -> Z -> Z -> Z -> Z -> list Z)
    (ExpansionPrefix : Z -> Z -> Z -> list Z -> Z -> Z -> list Z)
*/

static int is_expandable_range(int left, int right)
/*@ Require emp
    Ensure (__return == 1 && RangeExpandable(left, right) &&
            48 <= left && left < right && right <= 122 && right - left <= 25 && emp) ||
           (__return == 0 && !RangeExpandable(left, right) && emp)
*/
{
    if (left >= right) {
        return 0;
    }
    if (48 <= left && right <= 57) {
        return 1;
    }
    if (97 <= left && right <= 122) {
        return 1;
    }
    return 0;
}

static int render_range_character(int style, int code)
/*@ Require 1 <= style && style <= 3 && 0 <= code && code <= 127 && emp
    Ensure __return == RenderRangeCharacter(style, code) &&
           0 <= __return && __return <= 127 && emp
*/
{
    if (style == 3) {
        return 42;
    }
    if (style == 2 && 97 <= code) {
        return code - 32;
    }
    return code;
}

static int append_expanded_range(int style, int repeats, int direction,
                                 int left, int right,
                                 int output[19201], int used)
/*@ With (prefix : list Z)
    Require 1 <= style && style <= 3 && 1 <= repeats && repeats <= 8 &&
      1 <= direction && direction <= 2 &&
      48 <= left && left < right && right <= 122 && right - left <= 25 &&
      0 <= used && used + 192 <= 19200 &&
      IntArray::full(output, used, prefix) * IntArray::undef_seg(output, used, 19201)
    Ensure __return == used + (right - left - 1) * repeats &&
      IntArray::full(output, __return,
        app(prefix, RangeFillPrefix(style, repeats, direction, left, right, right - left - 1))) *
      IntArray::undef_seg(output, __return, 19201)
*/
{
    int width = right - left - 1;
    /*@ Inv Assert
        style == style@pre && repeats == repeats@pre && direction == direction@pre &&
        left == left@pre && right == right@pre && output == output@pre &&
        1 <= style && style <= 3 && 1 <= repeats && repeats <= 8 &&
        1 <= direction && direction <= 2 &&
        48 <= left && left < right && right <= 122 &&
        width == right - left - 1 && 0 <= width && width <= 24 &&
        0 <= used@pre && used@pre + 192 <= 19200 &&
        0 <= offset && offset <= width && used == used@pre + offset * repeats &&
        IntArray::full(output, used,
          app(prefix, RangeFillPrefix(style, repeats, direction, left, right, offset))) *
        IntArray::undef_seg(output, used, 19201)
    */
    for (int offset = 0; offset < width; ++offset) {
        int code = left + 1 + offset;
        if (direction == 2) {
            code = right - 1 - offset;
        }
        code = render_range_character(style, code);
        /*@ Inv Assert
            style == style@pre && repeats == repeats@pre && direction == direction@pre &&
            left == left@pre && right == right@pre && output == output@pre &&
            1 <= style && style <= 3 && 1 <= repeats && repeats <= 8 &&
            1 <= direction && direction <= 2 &&
            48 <= left && left < right && right <= 122 &&
            width == right - left - 1 && 0 <= width && width <= 24 &&
            0 <= used@pre && used@pre + 192 <= 19200 &&
            0 <= offset && offset < width && 0 <= copy && copy <= repeats &&
            used == used@pre + offset * repeats + copy &&
            code == RenderRangeCharacter(style, RangeCode(direction, left, right, offset)) &&
            0 <= code && code <= 127 &&
            IntArray::full(output, used, app(app(
              prefix, RangeFillPrefix(style, repeats, direction, left, right, offset)),
              RepeatASCII(code, copy))) *
            IntArray::undef_seg(output, used, 19201)
        */
        for (int copy = 0; copy < repeats; ++copy) {
            output[used] = code;
            ++used;
        }
    }
    return used;
}

int expand_abbreviated_string(int style, int repeats, int direction,
                              const int input[100], int length,
                              int output[19201])
/*@ With (source : list Z)
    Require 1 <= style && style <= 3 && 1 <= repeats && repeats <= 8 &&
      1 <= direction && direction <= 2 && 0 <= length && length <= 100 &&
      Forall(InputASCII, sublist(0, length, source)) &&
      IntArray::full(input, 100, source) * IntArray::undef_seg(output, 0, 19201)
    Ensure IntArray::full(input, 100, source) *
      IntArray::full(output, __return + 1,
        app(ExpansionPrefix(style, repeats, direction, source, length, length), cons(0, nil))) *
      IntArray::undef_seg(output, __return + 1, 19201)
*/
{
    int used = 0;
    /*@ Inv Assert
        style == style@pre && repeats == repeats@pre && direction == direction@pre &&
        input == input@pre && length == length@pre && output == output@pre &&
        1 <= style && style <= 3 && 1 <= repeats && repeats <= 8 &&
        1 <= direction && direction <= 2 && 0 <= length && length <= 100 &&
        0 <= index && index <= length && 0 <= used && used <= 192 * index &&
        IntArray::full(input, 100, source) *
        IntArray::full(output, used, ExpansionPrefix(style, repeats, direction, source, length, index)) *
        IntArray::undef_seg(output, used, 19201)
    */
    for (int index = 0; index < length; ++index) {
        int code = input[index];
        if (code == 45 && 0 < index && index + 1 < length) {
            int left = input[index - 1];
            int right = input[index + 1];
            if (is_expandable_range(left, right)) {
                used = append_expanded_range(style, repeats, direction,
                                             left, right, output, used);
                continue;
            }
        }
        output[used] = code;
        ++used;
    }
    output[used] = 0;
    return used;
}
