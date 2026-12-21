#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1064.P1064_lib */
/*@ Extern
      (ShoppingMaximum : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
      (ShoppingAttachments : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (ShoppingGroupMaximum : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (ShoppingTable : list (list Z) -> list (list Z) -> Z -> Z -> Z -> Z -> Prop)
 */

int maximize_shopping_value(int budget, int item_count,
                            const int items[60][3], int dp[61][3201])
/*@ With (data table : list (list Z))
    Require 1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
    Ensure exists (table_out : list (list Z)),
      ShoppingMaximum(data, item_count, item_count, budget, __return) &&
      IntArray2::full(items, 60, 3, data) *
      IntArray2::full(dp, 61, 3201, table_out)
 */
{
    int capacity = budget / 10;
    /*@ Inv Assert exists (table : list (list Z)),
      budget == budget@pre && item_count == item_count@pre &&
      items == items@pre && dp == dp@pre &&
      1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      capacity == budget / 10 && 0 <= capacity && capacity <= 3200 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      0 <= money && money <= capacity + 1 &&
      ShoppingTable(data, table, item_count, capacity, 0, money) &&
      (forall (r : Z) (m : Z),
        (0 <= r && r <= 0 && 0 <= m && m <= capacity &&
         (r < 0 || m < money)) =>
        (0 <= table[r][m] && table[r][m] <= 150000 * r)) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
     */
    for (int money = 0; money <= capacity; ++money) {
        dp[0][money] = 0;
    }

    /*@ Inv Assert exists (table : list (list Z)),
      budget == budget@pre && item_count == item_count@pre &&
      items == items@pre && dp == dp@pre &&
      1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      capacity == budget / 10 && 0 <= capacity && capacity <= 3200 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      0 <= item && item <= item_count &&
      ShoppingTable(data, table, item_count, capacity, item, capacity + 1) &&
      (forall (r : Z) (m : Z),
        (0 <= r && r <= item && 0 <= m && m <= capacity &&
         (r < item || m < capacity + 1)) =>
        (0 <= table[r][m] && table[r][m] <= 150000 * r)) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
     */
    for (int item = 0; item < item_count; ++item) {
        int main_cost = items[item][0] / 10;
        int main_value = items[item][0] * items[item][1];
        int first_cost = 3201;
        int first_value = 0;
        int second_cost = 3201;
        int second_value = 0;
        int has_main = items[item][2] == 0;
        if (has_main) {
            /*@ Inv Assert exists (table : list (list Z)),
      budget == budget@pre && item_count == item_count@pre &&
      items == items@pre && dp == dp@pre &&
      1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      capacity == budget / 10 && 0 <= capacity && capacity <= 3200 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      0 <= item && item < item_count && 0 <= attachment && attachment <= item_count &&
      has_main == 1 && data[item][2] == 0 &&
      main_cost == data[item][0] / 10 && 0 <= main_cost && main_cost <= 1000 &&
      main_value == data[item][0] * data[item][1] && 0 <= main_value && main_value <= 50000 &&
      0 <= first_cost && first_cost <= 3201 &&
      0 <= second_cost && second_cost <= 3201 &&
      0 <= first_value && first_value <= 50000 &&
      0 <= second_value && second_value <= 50000 &&
      ShoppingAttachments(data, item, attachment, first_cost, first_value, second_cost, second_value) &&
      ShoppingTable(data, table, item_count, capacity, item, capacity + 1) &&
      (forall (r : Z) (m : Z),
        (0 <= r && r <= item && 0 <= m && m <= capacity &&
         (r < item || m < capacity + 1)) =>
        (0 <= table[r][m] && table[r][m] <= 150000 * r)) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
     */
            for (int attachment = 0; attachment < item_count; ++attachment) {
                if (items[attachment][2] == item + 1) {
                    if (first_cost == 3201) {
                        first_cost = items[attachment][0] / 10;
                        first_value = items[attachment][0] * items[attachment][1];
                    } else {
                        second_cost = items[attachment][0] / 10;
                        second_value = items[attachment][0] * items[attachment][1];
                    }
                }
            }
        }

        /*@ Inv Assert exists (table : list (list Z)),
      budget == budget@pre && item_count == item_count@pre &&
      items == items@pre && dp == dp@pre &&
      1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      capacity == budget / 10 && 0 <= capacity && capacity <= 3200 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      0 <= item && item < item_count && 0 <= money && money <= capacity + 1 &&
      main_cost == data[item][0] / 10 && 0 <= main_cost && main_cost <= 1000 &&
      main_value == data[item][0] * data[item][1] && 0 <= main_value && main_value <= 50000 &&
      0 <= first_cost && first_cost <= 3201 &&
      0 <= second_cost && second_cost <= 3201 &&
      0 <= first_value && first_value <= 50000 &&
      0 <= second_value && second_value <= 50000 &&
      ((has_main == 0 && data[item][2] != 0) ||
        (has_main == 1 && data[item][2] == 0 &&
         ShoppingAttachments(data, item, item_count, first_cost, first_value, second_cost, second_value))) &&
      ShoppingTable(data, table, item_count, capacity, item + 1, money) &&
      (forall (r : Z) (m : Z),
        (0 <= r && r <= item + 1 && 0 <= m && m <= capacity &&
         (r < item + 1 || m < money)) =>
        (0 <= table[r][m] && table[r][m] <= 150000 * r)) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
     */
        for (int money = 0; money <= capacity; ++money) {
            int best = dp[item][money];
            if (has_main) {
                /*@ Inv Assert exists (table : list (list Z)),
      budget == budget@pre && item_count == item_count@pre &&
      items == items@pre && dp == dp@pre &&
      1 <= budget && budget <= 32000 && 1 <= item_count && item_count <= 60 &&
      capacity == budget / 10 && 0 <= capacity && capacity <= 3200 &&
      (forall (j : Z), (0 <= j && j < item_count) =>
        (0 <= data[j][0] && data[j][0] <= 10000 && data[j][0] % 10 == 0 &&
         1 <= data[j][1] && data[j][1] <= 5 &&
         0 <= data[j][2] && data[j][2] <= item_count &&
         (data[j][2] == 0 || data[data[j][2] - 1][2] == 0))) &&
      (forall (a : Z) (b : Z) (c : Z),
         (0 <= a && a < b && b < c && c < item_count &&
          data[a][2] == data[b][2] && data[b][2] == data[c][2]) =>
          data[a][2] == 0) &&
      0 <= item && item < item_count && 0 <= money && money <= capacity &&
      0 <= option && option <= 4 && 0 <= best && best <= 150000 * (item + 1) &&
      main_cost == data[item][0] / 10 && 0 <= main_cost && main_cost <= 1000 &&
      main_value == data[item][0] * data[item][1] && 0 <= main_value && main_value <= 50000 &&
      0 <= first_cost && first_cost <= 3201 &&
      0 <= second_cost && second_cost <= 3201 &&
      0 <= first_value && first_value <= 50000 &&
      0 <= second_value && second_value <= 50000 &&
      has_main == 1 && data[item][2] == 0 &&
      ShoppingAttachments(data, item, item_count, first_cost, first_value, second_cost, second_value) &&
      ShoppingGroupMaximum(table[item], money, option, main_cost, main_value, first_cost, first_value,
                           second_cost, second_value, best) &&
      ShoppingTable(data, table, item_count, capacity, item + 1, money) &&
      (forall (r : Z) (m : Z),
        (0 <= r && r <= item + 1 && 0 <= m && m <= capacity &&
         (r < item + 1 || m < money)) =>
        (0 <= table[r][m] && table[r][m] <= 150000 * r)) &&
      IntArray2::full(items, 60, 3, data) * IntArray2::full(dp, 61, 3201, table)
     */
                for (int option = 0; option < 4; ++option) {
                    int cost = main_cost;
                    int value = main_value;
                    if (option == 1 || option == 3) {
                        cost += first_cost;
                        value += first_value;
                    }
                    if (option == 2 || option == 3) {
                        cost += second_cost;
                        value += second_value;
                    }
                    if (cost <= money) {
                        int candidate = value + dp[item][money - cost];
                        if (candidate > best) {
                            best = candidate;
                        }
                    }
                }
            }
            dp[item + 1][money] = best;
        }
    }
    return dp[item_count][capacity];
}
