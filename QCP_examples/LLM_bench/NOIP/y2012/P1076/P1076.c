#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/int_array_def.h"
#include "../../../../verification/array2_def.h"
/*@ Extern
 (sum : list Z -> Z)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (TreasureBuilding : Z -> Z -> list (list Z) -> list (list Z) -> Prop)
 (CircularStairCount : list Z -> Z -> Z -> Z -> Z)
 (TreasureJourney : list (list Z) -> list (list Z) -> Z -> Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1076.treasure_hunt_lib */
int treasure_hunt(int n, int m, int *stairs, int *signs, int start)
/*@ With (ss : list (list Z)) (xs : list (list Z))
    Require 0 <= start && start < m &&
      TreasureBuilding(n, m, ss, xs) &&
      IntArray2::full(stairs, n, m, ss) * IntArray2::full(signs, n, m, xs)
    Ensure (exists endpoint, TreasureJourney(ss, xs, m, start, n, endpoint, __return)) &&
      IntArray2::full(stairs, n, m, ss) * IntArray2::full(signs, n, m, xs)
 */
{
    int floor = 0;
    int pos = start;
    int answer = 0;
    /*@ Inv Assert
      n == n@pre && m == m@pre && stairs == stairs@pre && signs == signs@pre && start == start@pre &&
      0 <= start && start < m &&
      0 <= floor && floor <= n && 0 <= pos && pos < m && 0 <= answer && answer < 20123 &&
      TreasureJourney(ss, xs, m, start, floor, pos, answer) &&
      TreasureBuilding(n, m, ss, xs) &&
      IntArray2::full(stairs, n, m, ss) * IntArray2::full(signs, n, m, xs)
     */
    while (floor < n) {
        int base = floor * m;
        int count = 0;
        int j = 0;
        /*@ Inv Assert
          n == n@pre && m == m@pre && stairs == stairs@pre && signs == signs@pre && start == start@pre &&
          0 <= start && start < m &&
          0 <= floor && floor < n && base == floor * m &&
          0 <= pos && pos < m && 0 <= answer && answer < 20123 &&
          0 <= j && j <= m && 0 <= count && count <= j &&
          count == sum(sublist(0, j, Znth(floor, ss, nil))) &&
          TreasureJourney(ss, xs, m, start, floor, pos, answer) &&
          TreasureBuilding(n, m, ss, xs) &&
          IntArray2::missing_i(stairs, floor, 0, n, m, ss) *
          IntArray::seg(stairs, base, base + m, Znth(floor, ss, nil)) *
          IntArray2::missing_i(signs, floor, 0, n, m, xs) *
          IntArray::seg(signs, base, base + m, Znth(floor, xs, nil))
         */
        while (j < m) {
            count = count + stairs[base + j];
            j = j + 1;
        }
        int x = signs[base + pos];
        answer = (answer + x) % 20123;
        int need = (x - 1) % count + 1;
        int offset = 0;
        /*@ Inv Assert exists oldkey,
          n == n@pre && m == m@pre && stairs == stairs@pre && signs == signs@pre && start == start@pre &&
          0 <= start && start < m &&
          0 <= floor && floor < n && base == floor * m && 0 <= pos && pos < m &&
          0 <= oldkey && oldkey < 20123 && TreasureJourney(ss, xs, m, start, floor, pos, oldkey) &&
          1 <= x && x <= 1000000 && x == Znth(pos, Znth(floor, xs, nil), 0) &&
          answer == (oldkey + x) % 20123 && 0 <= answer && answer < 20123 &&
          j == m && count == sum(Znth(floor, ss, nil)) && 1 <= count && count <= m &&
          0 <= offset && offset <= m && 0 <= need && need <= count &&
          0 <= (pos + offset) % m && (pos + offset) % m < m &&
          need == (x - 1) % count + 1 - CircularStairCount(Znth(floor, ss, nil), m, pos, offset) &&
          (need == 0 => 1 <= offset && Znth((pos + offset - 1) % m, Znth(floor, ss, nil), 0) == 1) &&
          TreasureBuilding(n, m, ss, xs) &&
          IntArray2::missing_i(stairs, floor, 0, n, m, ss) *
          IntArray::seg(stairs, base, base + m, Znth(floor, ss, nil)) *
          IntArray2::missing_i(signs, floor, 0, n, m, xs) *
          IntArray::seg(signs, base, base + m, Znth(floor, xs, nil))
         */
        while (need > 0) {
            int room = (pos + offset) % m;
            if (stairs[base + room] == 1) {
                need = need - 1;
            }
            offset = offset + 1;
        }
        pos = (pos + offset - 1) % m;
        floor = floor + 1;
    }
    return answer;
}
