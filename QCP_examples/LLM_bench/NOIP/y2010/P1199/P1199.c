#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
/*@ Extern
  (KingdomsMatrix : list Z -> Z -> Prop)
  (KingdomsSpec : list Z -> Z -> Z -> Prop)
  (KingdomsRowTopTwo : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
  (KingdomsRowsBest : list Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1199.kingdoms_lib */
/* Function contract boundary; */
int three_kingdoms(int *strength, int n)
/*@ With (a : list Z)
    Require 4 <= n && n <= 500 && (exists k, n == 2 * k) &&
      KingdomsMatrix(a, n) &&
      IntArray::full(strength, n * n, a)
    Ensure KingdomsSpec(a, n, __return) &&
      0 <= __return && __return <= 1000000000 &&
      IntArray::full(strength, n * n, a)
 */
{
    int answer = 0;
    int row = 0;
    /*@ Inv Assert
      strength == strength@pre && n == n@pre &&
      4 <= n && n <= 500 && (exists k, n == 2 * k) &&
      0 <= row && row <= n && 0 <= answer && answer <= 1000000000 &&
      KingdomsMatrix(a, n) &&
      KingdomsRowsBest(a, n, row, answer) &&
      IntArray::full(strength, n * n, a)
      by array_length
     */
    while (row < n) {
        int largest = 0;
        int second = 0;
        int column = 0;
        /*@ Inv Assert
          strength == strength@pre && n == n@pre &&
          4 <= n && n <= 500 && (exists k, n == 2 * k) &&
          0 <= row && row < n && 0 <= column && column <= n &&
          0 <= row * n + column &&
          (column < n => row * n + column < n * n) &&
          0 <= second && second <= largest && largest <= 1000000000 &&
          0 <= answer && answer <= 1000000000 &&
          KingdomsMatrix(a, n) &&
          KingdomsRowsBest(a, n, row, answer) &&
          KingdomsRowTopTwo(a, n, row, column, largest, second) &&
          IntArray::full(strength, n * n, a)
          by array_length
         */
        while (column < n) {
            if (column != row) {
                int value = strength[row * n + column];
                if (value > largest) {
                    second = largest;
                    largest = value;
                } else if (value > second) {
                    second = value;
                }
            }
            column = column + 1;
        }
        if (second > answer) {
            answer = second;
        }
        row = row + 1;
    }
    return answer /*@ by array_length */;
}
