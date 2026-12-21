#include "int_array_def.h"
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1969.p1969_lib */
/*@ Extern
 (p1969_input : Z -> list Z -> Prop)
 (p1969_spec : list Z -> Z -> Prop)
 (p1969_prefix_cost : list Z -> Z -> Z)
 (p1969_previous : list Z -> Z -> Z)
*/
int minimum_build_operations(int width, int *heights)
/*@ With values
    Require p1969_input(width,values) && IntArray::full(heights,width,values)
    Ensure p1969_spec(values,__return) &&
           __return == p1969_prefix_cost(values,width) &&
           0 <= __return && __return <= 1000000000 &&
           IntArray::full(heights,width,values)
*/
{
    int index = 0;
    int previous_height = 0;
    int operations = 0;
    /*@ Inv
        width == width@pre && heights == heights@pre &&
        p1969_input(width,values) &&
        1 <= width && width <= 100000 &&
        0 <= index && index <= width &&
        previous_height == p1969_previous(values,index) &&
        0 <= previous_height && previous_height <= 10000 &&
        operations == p1969_prefix_cost(values,index) &&
        0 <= operations && operations <= index * 10000 &&
        IntArray::full(heights,width,values)
    */
    while (index < width) {
        int current_height = heights[index];
        if (current_height > previous_height) {
            operations = operations + (current_height - previous_height);
        }
        previous_height = current_height;
        index = index + 1;
    }
    return operations;
}
