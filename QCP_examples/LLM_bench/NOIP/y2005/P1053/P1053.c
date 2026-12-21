#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1053.p1053_lib */
/*@ Extern
    (MinReseatingCost : list (list Z) -> Z -> Z -> Prop)
    (CyclePrefix : list (list Z) -> Z -> list Z -> Z -> Z -> Prop)
    (ReseatingTallies : Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
    (repeat_Z : {A} -> A -> Z -> list A)
*/

int min_reseating_cost(int count, int neighbors[][2], int *seen,
                       int *clockwise, int *counterclockwise)
/*@ With (rows : list (list Z))
    Require 3 <= count && count <= 50000 &&
      IntArray2::full(neighbors, count, 2, rows) *
      IntArray::undef_full(seen, count) *
      IntArray::undef_full(clockwise, count) *
      IntArray::undef_full(counterclockwise, count)
    Ensure MinReseatingCost(rows, count, __return) &&
      exists (seen_after : list Z) (forward_after : list Z) (backward_after : list Z),
      IntArray2::full(neighbors, count, 2, rows) *
      IntArray::full(seen, count, seen_after) *
      IntArray::full(clockwise, count, forward_after) *
      IntArray::full(counterclockwise, count, backward_after)
*/
{
    /*@ Inv Assert
      0 <= i && i <= count &&
      3 <= count && count <= 50000 &&
      count == count@pre && neighbors == neighbors@pre &&
      seen == seen@pre && clockwise == clockwise@pre &&
      counterclockwise == counterclockwise@pre &&
      IntArray2::full(neighbors, count, 2, rows) *
      IntArray::seg(seen, 0, i, repeat_Z(0, i)) *
      IntArray::undef_seg(seen, i, count) *
      IntArray::seg(clockwise, 0, i, repeat_Z(0, i)) *
      IntArray::undef_seg(clockwise, i, count) *
      IntArray::seg(counterclockwise, 0, i, repeat_Z(0, i)) *
      IntArray::undef_seg(counterclockwise, i, count)
    */
    for (int i = 0; i < count; ++i) {
        seen[i] = 0;
        clockwise[i] = 0;
        counterclockwise[i] = 0;
    }

    int previous = neighbors[0][1];
    int current = 0;
    int best = 0;
    /*@ Inv Assert exists (path : list Z) (visited : list Z)
                         (forward : list Z) (backward : list Z),
      0 <= position && position <= count &&
      3 <= count && count <= 50000 &&
      0 <= best && best <= position &&
      count == count@pre && neighbors == neighbors@pre &&
      seen == seen@pre && clockwise == clockwise@pre &&
      counterclockwise == counterclockwise@pre &&
      Zlength(path) == position &&
      CyclePrefix(rows, count, path, previous, current) &&
      ReseatingTallies(count, path, visited, forward, backward, best) &&
      (forall (j : Z), (0 <= j && j < count) =>
        (0 <= forward[j] && forward[j] <= position &&
         0 <= backward[j] && backward[j] <= position)) &&
      IntArray2::full(neighbors, count, 2, rows) *
      IntArray::full(seen, count, visited) *
      IntArray::full(clockwise, count, forward) *
      IntArray::full(counterclockwise, count, backward)
    */
    for (int position = 0; position < count; ++position) {
        if (current < 0 || current >= count || seen[current] != 0)
            return -1;
        seen[current] = 1;
        int left = neighbors[current][0];
        int right = neighbors[current][1];
        if (left == right)
            return -1;
        int next;
        if (left == previous)
            next = right;
        else if (right == previous)
            next = left;
        else
            return -1;

        int shift = current - position;
        if (shift < 0)
            shift += count;
        ++clockwise[shift];
        if (clockwise[shift] > best)
            best = clockwise[shift];

        shift = current + position;
        if (shift >= count)
            shift -= count;
        ++counterclockwise[shift];
        if (counterclockwise[shift] > best)
            best = counterclockwise[shift];

        previous = current;
        current = next;
    }
    if (current != 0 || previous != neighbors[0][1])
        return -1;
    return count - best;
}
