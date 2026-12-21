#include "verification_stdlib.h"
#include "verification_list.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1096.P1096_lib */
/*@ Extern
      (Forall : {A} -> (A -> Prop) -> list A -> Prop)
      (Z::le : Z -> Z -> Prop)
      (Z::gt : Z -> Z -> Prop)
      (Z::pow : Z -> Z -> Z)
      (HanoiDecimalValue : list Z -> Z)
      (MinimumDoubleHanoiMoves : Z -> list Z -> Prop)
*/

void count_double_hanoi_moves(int n, int digits[61])
/*@ Require 1 <= n && n <= 200 && IntArray::undef_full(digits, 61)
    Ensure exists (result : list Z),
      MinimumDoubleHanoiMoves(n, result) &&
      Forall(Z::le(0), result) && Forall(Z::gt(10), result) &&
      IntArray::full(digits, 61, result)
*/
{
    /*@ Inv Assert
      exists (prefix : list Z),
        n == n@pre && digits == digits@pre &&
        1 <= n && n <= 200 && 0 <= position && position <= 61 &&
        HanoiDecimalValue(prefix) == 0 &&
        Forall(Z::le(0), prefix) && Forall(Z::gt(10), prefix) &&
        IntArray::seg(digits, 0, position, prefix) *
        IntArray::undef_seg(digits, position, 61)
    */
    for (int position = 0; position < 61; ++position) {
        digits[position] = 0;
    }

    /*@ Inv Assert
      exists (data : list Z),
        n == n@pre && digits == digits@pre &&
        1 <= n && n <= 200 && 0 <= level && level <= n &&
        HanoiDecimalValue(data) == Z::pow(2, level + 1) - 2 &&
        Forall(Z::le(0), data) && Forall(Z::gt(10), data) &&
        IntArray::full(digits, 61, data)
    */
    for (int level = 0; level < n; ++level) {
        int carry = 2;
        /*@ Inv Assert
          exists (data : list Z),
            n == n@pre && digits == digits@pre &&
            1 <= n && n <= 200 && 0 <= level && level < n &&
            0 <= position && position <= 61 &&
            0 <= carry && carry <= 2 &&
            HanoiDecimalValue(data) + Z::pow(10, position) *
              (carry + HanoiDecimalValue(sublist(position, 61, data))) ==
              Z::pow(2, level + 2) - 2 &&
            Forall(Z::le(0), data) && Forall(Z::gt(10), data) &&
            IntArray::full(digits, 61, data)
        */
        for (int position = 0; position < 61; ++position) {
            int total = 2 * digits[position] + carry;
            digits[position] = total % 10;
            carry = total / 10;
        }
    }
}
