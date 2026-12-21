/*@ Extern
      (Spec : Z -> list Z -> list Z -> list Z -> Z -> Z -> Prop)
      (ToyInstructions : Z -> Z -> list Z -> list Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1563.toy_lib */

int toy_puzzle(int n, int m, int *orientation, int *direction, int *distance)
/*@ With (faces : list Z) (turns : list Z) (lengths : list Z)
    Require 1 <= n && n <= 100000 && 0 <= m && m <= 100000 &&
      (forall (j : Z), 0 <= j && j < n =>
        0 <= Znth(j, faces, 0) && Znth(j, faces, 0) <= 1) &&
      ToyInstructions(n, m, turns, lengths) &&
      IntArray::full(orientation, n, faces) *
      IntArray::full(direction, m, turns) *
      IntArray::full(distance, m, lengths)
    Ensure Spec(n, faces, turns, lengths, m, __return) &&
      IntArray::full(orientation, n, faces) *
      IntArray::full(direction, m, turns) *
      IntArray::full(distance, m, lengths)
*/
{
    int position = 0;
    int instruction = 0;
    /*@ Inv Assert
      n == n@pre && m == m@pre &&
      orientation == orientation@pre && direction == direction@pre &&
      distance == distance@pre &&
      1 <= n && n <= 100000 && 0 <= m && m <= 100000 &&
      0 <= position && position < n &&
      0 <= instruction && instruction <= m &&
      Spec(n, faces, turns, lengths, instruction, position) &&
      (forall (j : Z), 0 <= j && j < n =>
        0 <= Znth(j, faces, 0) && Znth(j, faces, 0) <= 1) &&
      ToyInstructions(n, m, turns, lengths) &&
      IntArray::full(orientation, n, faces) *
      IntArray::full(direction, m, turns) *
      IntArray::full(distance, m, lengths)
        by array_length
    */
    while (instruction < m) {
        int facing = orientation[position];
        int turn = direction[instruction];
        int steps = distance[instruction];
        if (facing == turn) {
            position = (position + n - steps) % n;
        } else {
            position = (position + steps) % n;
        }
        instruction = instruction + 1;
    }
    return position;
}
