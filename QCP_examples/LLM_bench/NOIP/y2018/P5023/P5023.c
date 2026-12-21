#include "../../../../verification/verification_stdlib.h"
#include "../../../../verification/verification_list.h"
#include "../../../../verification/array3_def.h"
/*@ Extern
  (game_power : Z -> Z -> Z)
  (game_spec : Z -> Z -> Z -> Prop)
  (game_count : Z -> Z -> Z)
  (game_column_order : Z -> Z -> Z -> Z -> Z -> Prop)
  (game_transition : Z -> Z -> Z -> Z -> Z -> Prop)
  (game_table_prefix : Z -> Z -> Z -> Z -> list (list Z) -> list (list (list Z)) -> list (list (list Z)) -> Prop)
  (game_distribution : Z -> Z -> list (list Z) -> Prop)
  (game_accumulation : Z -> Z -> Z -> Z -> list (list Z) -> list (list Z) -> list (list Z) -> list (list (list Z)) -> list (list (list Z)) -> Prop)
  (game_partial_total : Z -> Z -> Z -> list (list Z) -> Z)
  (game_streak : Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5023.game_lib */

#define MOD 1000000007
static int edge_mask[8][256][256];
static int edge_equal[8][256][256];
static int degree[8][256];
static int current[8][256];
static int next_count[8][256];

long long power_mod(long long base, int exponent)
/*@ With b k
    Require base == b && exponent == k &&
            0 <= base && base < MOD && 0 <= exponent && exponent <= 1000000
    Ensure __return == game_power(b, k) && 0 <= __return && __return < MOD
*/
{
    long long answer = 1;
    /*@ Inv Assert
        0 <= base && base < MOD && 0 <= exponent && exponent <= 1000000 &&
        0 <= answer && answer < MOD &&
        answer * game_power(base, exponent) % MOD == game_power(b, k)
    */
    while (exponent) {
        if (exponent & 1) {
            answer = answer * base % MOD;
        }
        base = base * base % MOD;
        exponent = exponent >> 1;
    }
    return answer;
}

void build_transitions(int n)
/*@ With (de : list (list Z)) (em : list (list (list Z))) (ee : list (list (list Z)))
    Require 2 <= n && n <= 8 &&
      Zlength(de) == 8 &&
      (forall (r: Z), (0 <= r && r < 8) => Zlength(de[r]) == 256) &&
      Zlength(em) == 8 &&
      (forall (p: Z), (0 <= p && p < 8) =>
        (Zlength(em[p]) == 256 &&
         (forall (r: Z), (0 <= r && r < 256) => Zlength(em[p][r]) == 256))) &&
      Zlength(ee) == 8 &&
      (forall (p: Z), (0 <= p && p < 8) =>
        (Zlength(ee[p]) == 256 &&
         (forall (r: Z), (0 <= r && r < 256) => Zlength(ee[p][r]) == 256))) &&
      IntArray2::full(degree, 8, 256, de) *
      IntArray3::full(edge_mask, 8, 256, 256, em) *
      IntArray3::full(edge_equal, 8, 256, 256, ee)
    Ensure exists de1 em1 ee1,
      game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
      IntArray2::full(degree, 8, 256, de1) *
      IntArray3::full(edge_mask, 8, 256, 256, em1) *
      IntArray3::full(edge_equal, 8, 256, 256, ee1)
*/
{
    int masks = 1 << n;
    /*@ Inv Assert exists de1 em1 ee1,
        n == n@pre && 2 <= n && n <= 8 && masks == (1 << n) && 4 <= masks && masks <= 256 &&
        0 <= equal && equal <= n &&
        game_table_prefix(n, equal, 0, -1, de1, em1, ee1) &&
        IntArray2::full(degree, 8, 256, de1) *
        IntArray3::full(edge_mask, 8, 256, 256, em1) *
        IntArray3::full(edge_equal, 8, 256, 256, ee1)
    */
    for (int equal = 0; equal < n; equal = equal + 1)
        /*@ Inv Assert exists de1 em1 ee1,
            n == n@pre && 2 <= n && n <= 8 && masks == (1 << n) && 4 <= masks && masks <= 256 &&
            0 <= equal && equal < n && 0 <= old && old <= masks &&
            game_table_prefix(n, equal, old, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1)
        */
        for (int old = 0; old < masks; old = old + 1) {
            degree[equal][old] = 0;
            /*@ Inv Assert exists de1 em1 ee1,
                n == n@pre && 2 <= n && n <= 8 && masks == (1 << n) && 4 <= masks && masks <= 256 &&
                0 <= equal && equal < n && 0 <= old && old < masks &&
                0 <= column && column <= masks &&
                game_table_prefix(n, equal, old, column, de1, em1, ee1) &&
                0 <= de1[equal][old] && de1[equal][old] <= column &&
                IntArray2::full(degree, 8, 256, de1) *
                IntArray3::full(edge_mask, 8, 256, 256, em1) *
                IntArray3::full(edge_equal, 8, 256, 256, ee1)
            */
            for (int column = 0; column < masks; column = column + 1) {
                int valid = 1;
                /*@ Inv Assert exists de1 em1 ee1,
                    n == n@pre && 2 <= n && n <= 8 && masks == (1 << n) && 4 <= masks && masks <= 256 &&
                    0 <= equal && equal < n && 0 <= old && old < masks &&
                    0 <= column && column < masks && 0 <= row && row <= n - 1 && valid == 1 &&
                    game_column_order(n, old, equal, column, row) &&
                    game_table_prefix(n, equal, old, column, de1, em1, ee1) &&
                    0 <= de1[equal][old] && de1[equal][old] <= column &&
                    IntArray2::full(degree, 8, 256, de1) *
                    IntArray3::full(edge_mask, 8, 256, 256, em1) *
                    IntArray3::full(edge_equal, 8, 256, 256, ee1)
                */
                for (int row = 0; row + 1 < n; row = row + 1) {
                    int right = (old >> row) & 1;
                    int down = (column >> (row + 1)) & 1;
                    if (right > down || (right == down && row + 1 < n - 1 - equal)) {
                        valid = 0;
                        break;
                    }
                }
                if (!valid) {
                    continue;
                }
                int new_equal = 0;
                /*@ Inv Assert exists de1 em1 ee1,
                    n == n@pre && 2 <= n && n <= 8 && masks == (1 << n) && 4 <= masks && masks <= 256 &&
                    0 <= equal && equal < n && 0 <= old && old < masks &&
                    0 <= column && column < masks && valid == 1 &&
                    -1 <= row && row <= n - 2 && new_equal == n - 2 - row &&
                    0 <= new_equal && new_equal <= equal &&
                    game_column_order(n, old, equal, column, n - 1) &&
                    (forall (r: Z), (row < r && r < n - 1) =>
                      (((old >> r) & 1) == ((column >> (r + 1)) & 1))) &&
                    game_table_prefix(n, equal, old, column, de1, em1, ee1) &&
                    0 <= de1[equal][old] && de1[equal][old] <= column &&
                    IntArray2::full(degree, 8, 256, de1) *
                    IntArray3::full(edge_mask, 8, 256, 256, em1) *
                    IntArray3::full(edge_equal, 8, 256, 256, ee1)
                */
                for (int row = n - 2; row >= 0; row = row - 1) {
                    if (row < n - 1 - equal ||
                        ((old >> row) & 1) != ((column >> (row + 1)) & 1)) break;
                    new_equal = new_equal + 1;
                }
                edge_mask[equal][old][degree[equal][old]] = column;
                edge_equal[equal][old][degree[equal][old]] = new_equal;
                degree[equal][old] = degree[equal][old] + 1;
            }
        }
}

int count_fillings(int n, int m)
/*@ With n0 m0 (de: list (list Z)) (em: list (list (list Z)))
         (ee: list (list (list Z))) (cu: list (list Z)) (nx: list (list Z))
    Require n == n0 && m == m0 && 1 <= n && n <= 8 && 1 <= m && m <= 1000000 &&
      IntArray2::full(degree, 8, 256, de) *
      IntArray3::full(edge_mask, 8, 256, 256, em) *
      IntArray3::full(edge_equal, 8, 256, 256, ee) *
      IntArray2::full(current, 8, 256, cu) *
      IntArray2::full(next_count, 8, 256, nx)
    Ensure exists de1 em1 ee1 cu1 nx1,
      game_spec(n0, m0, __return) &&
      IntArray2::full(degree, 8, 256, de1) *
      IntArray3::full(edge_mask, 8, 256, 256, em1) *
      IntArray3::full(edge_equal, 8, 256, 256, ee1) *
      IntArray2::full(current, 8, 256, cu1) *
      IntArray2::full(next_count, 8, 256, nx1)
*/
{
    if (n > m) {
        int temporary = n;
        n = m;
        m = temporary;
    }
    if (n == 1) {
        return (int)power_mod(2, m);
    }
    int masks = 1 << n;
    int states = n * masks;
    build_transitions(n);
    /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            0 <= clear_equal && clear_equal <= 8 && (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256 && (r < clear_equal || (r == clear_equal && c < 0))) => cu1[r][c] == 0) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
    for (int clear_equal = 0; clear_equal < 8; clear_equal = clear_equal + 1) {
        /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            0 <= clear_equal && clear_equal < 8 && 0 <= clear_mask && clear_mask <= 256 && (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256 && (r < clear_equal || (r == clear_equal && c < clear_mask))) => cu1[r][c] == 0) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
        for (int clear_mask = 0; clear_mask < 256; clear_mask = clear_mask + 1) {
            current[clear_equal][clear_mask] = 0;
        }
    }
    /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            0 <= mask && mask <= masks &&
            (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256) =>
              ((r == n - 1 && c < mask => cu1[r][c] == 1) &&
               ((r != n - 1 || mask <= c) => cu1[r][c] == 0))) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
    for (int mask = 0; mask < masks; mask = mask + 1) {
        current[n - 1][mask] = 1;
    }
    int answer = masks;
    int streak = 0;
    /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m + 1 &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && game_distribution(n, width - 1, cu1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
    for (int width = 2; width <= m; width = width + 1) {
        /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && game_distribution(n, width - 1, cu1) &&
            0 <= clear_equal && clear_equal <= 8 && (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256 && (r < clear_equal || (r == clear_equal && c < 0))) => nx1[r][c] == 0) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
        for (int clear_equal = 0; clear_equal < 8; clear_equal = clear_equal + 1) {
            /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && game_distribution(n, width - 1, cu1) &&
            0 <= clear_equal && clear_equal < 8 && 0 <= clear_mask && clear_mask <= 256 &&
            (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256 && (r < clear_equal || (r == clear_equal && c < clear_mask))) => nx1[r][c] == 0) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
            for (int clear_mask = 0; clear_mask < 256; clear_mask = clear_mask + 1) {
                next_count[clear_equal][clear_mask] = 0;
            }
        }
        /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && 0 <= equal && equal <= n && game_distribution(n, width - 1, cu1) && game_accumulation(n, equal, 0, 0, cu1, nx1, de1, em1, ee1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
        for (int equal = 0; equal < n; equal = equal + 1) {
            /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && 0 <= equal && equal < n && 0 <= mask && mask <= masks &&
            game_distribution(n, width - 1, cu1) && game_accumulation(n, equal, mask, 0, cu1, nx1, de1, em1, ee1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
            for (int mask = 0; mask < masks; mask = mask + 1) {
                int ways = current[equal][mask];
                if (!ways) {
                    continue;
                }
                /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && 0 <= equal && equal < n && 0 <= mask && mask < masks &&
            0 <= j && j <= de1[equal][mask] && 0 <= de1[equal][mask] && de1[equal][mask] <= masks &&
            (j < de1[equal][mask] =>
              (0 <= em1[equal][mask][j] && em1[equal][mask][j] < masks &&
               0 <= ee1[equal][mask][j] && ee1[equal][mask][j] < n)) &&
            ways == cu1[equal][mask] && 0 < ways && ways < MOD &&
            game_distribution(n, width - 1, cu1) && game_accumulation(n, equal, mask, j, cu1, nx1, de1, em1, ee1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
                for (int j = 0; j < degree[equal][mask]; j = j + 1) {
                    int target_mask = edge_mask[equal][mask][j];
                    int target_equal = edge_equal[equal][mask][j];
                    int value = next_count[target_equal][target_mask] + ways;
                    if (value >= MOD) {
                        value = value - MOD;
                    }
                    next_count[target_equal][target_mask] = value;
                }
            }
        }
        int total = 0;
        /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && 0 <= equal && equal <= n && game_distribution(n, width, nx1) &&
            (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256) => (0 <= cu1[r][c] && cu1[r][c] < MOD)) &&
            (forall (r: Z) (c: Z), (0 <= r && r < n && 0 <= c && c < masks && (r < equal || (r == equal && c < 0))) => cu1[r][c] == nx1[r][c]) &&
            0 <= total && total < MOD && total == game_partial_total(n, equal, 0, nx1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
        for (int equal = 0; equal < n; equal = equal + 1)
            /*@ Inv Assert exists de1 em1 ee1 cu1 nx1,
            2 <= n && n <= 8 && n <= m && m <= 1000000 &&
            ((n == n0 && m == m0) || (n == m0 && m == n0)) &&
            masks == (1 << n) && 4 <= masks && masks <= 256 && states == n * masks &&
            2 <= width && width <= m &&
            0 <= answer && answer < MOD &&
            answer == game_count(n, width - 1) % MOD &&
            game_streak(n, width - 1, streak) && 0 <= streak && streak < states && 0 <= equal && equal < n && 0 <= mask && mask <= masks &&
            game_distribution(n, width, nx1) &&
            (forall (r: Z) (c: Z), (0 <= r && r < 8 && 0 <= c && c < 256) => (0 <= cu1[r][c] && cu1[r][c] < MOD)) &&
            (forall (r: Z) (c: Z), (0 <= r && r < n && 0 <= c && c < masks && (r < equal || (r == equal && c < mask))) => cu1[r][c] == nx1[r][c]) &&
            0 <= total && total < MOD && total == game_partial_total(n, equal, mask, nx1) &&
            game_table_prefix(n, n, 0, -1, de1, em1, ee1) &&
            IntArray2::full(degree, 8, 256, de1) *
            IntArray3::full(edge_mask, 8, 256, 256, em1) *
            IntArray3::full(edge_equal, 8, 256, 256, ee1) *
            IntArray2::full(current, 8, 256, cu1) *
            IntArray2::full(next_count, 8, 256, nx1)
        */
            for (int mask = 0; mask < masks; mask = mask + 1) {
                current[equal][mask] = next_count[equal][mask];
                total = total + current[equal][mask];
                if (total >= MOD) {
                    total = total - MOD;
                }
            }
        if (total == (long long)answer * 3 % MOD) {
            streak = streak + 1;
        } else {
            streak = 0;
        }
        answer = total;
        /* A linear system of this dimension needs this many consecutive zeros. */
        if (streak == states) {
            return (int)(answer * power_mod(3, m - width) % MOD);
        }
    }
    return answer;
}
