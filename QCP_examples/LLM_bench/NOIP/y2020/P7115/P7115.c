/*@ Extern
 (nil : {A} -> list A)
 (cons : {A} -> A -> list A -> list A)
 (app : {A} -> list A -> list A -> list A)
 (rev : {A} -> list A -> list A)
 (Zlength : {A} -> list A -> Z)
 (Znth : {A} -> Z -> list A -> A -> A)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (replace_Znth : {A} -> Z -> A -> list A -> list A)
 (sum : list Z -> Z)
 (zeros : Z -> list Z)
 (Z::min : Z -> Z -> Z)
 (IntArray::full : Z -> Z -> list Z -> Assertion)
 (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
 (IntArray::undef_full : Z -> Z -> Assertion)
 (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (IntArray2::full : Z -> Z -> Z -> list (list Z) -> Assertion)
 (IntArray2::missing_i : Z -> Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
 (BallLogCapacity : Z)
 (BallInitialHeights : Z -> Z -> list Z -> list Z)
 (BallStacks : list (list Z) -> list Z -> list (list Z))
 (BallMultiplicity : Z -> list Z -> Z)
 (BallContents : list Z -> list (list Z) -> list Z)
 (BallStorage : list (list Z) -> list Z -> Prop)
 (BallRegionHeights : Z -> list Z -> Z -> list Z -> Prop)
 (BallState : Z -> Z -> list (list Z) -> list Z -> Prop)
 (BallStep : Z -> Z -> list Z -> list (list Z) -> list (list Z) -> Prop)
 (BallLogIn : list Z -> list (list Z) -> Prop)
 (BallRun : Z -> Z -> list (list Z) -> list (list Z) -> list (list Z) -> Prop)
 (BallGameSpec : Z -> Z -> list (list Z) -> Z -> list (list Z) -> list (list Z) -> list Z -> Prop)
 (BallFrame : {A} -> list Z -> list A -> list A -> Prop)
 (BallRegion : Z -> Z -> Z -> list Z -> Z -> list (list Z) -> Prop)
 (BallRegionSolved : Z -> Z -> Z -> list Z -> Z -> list (list Z) -> Prop)
 (BallSortBudget : Z -> Z -> Z -> Z)
 (BallSide : Z -> Z -> list Z -> Prop)
 (BallSideCount : Z -> list Z -> Z)
 (BallChosenCount : Z -> Z -> list Z -> Z)
 (BallMarked : Z -> Z -> Z -> list Z -> list Z -> Prop)
 (BallMarkedPart : list Z -> list Z -> Z -> Z -> Z -> list Z)
 (BallSelection : Z -> Z -> Z -> list Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (BallBipartition : Z -> Z -> Z -> Z -> list Z -> list Z -> list Z -> Z -> list (list Z) -> Prop)
 (concat : {A} -> list (list A) -> list A)
 (BallPartition : Z -> Z -> Z -> Z -> list Z -> Z -> list Z -> list Z -> list Z -> Z -> list (list Z) -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7115.ball_lib */
/*@ include strategies "../../../../verification/builtin/common.strategies" */
/*@ include strategies "../../../../verification/builtin/int_array.strategies" */
/*@ include strategies "../../../../verification/array2.strategies" */

static int balls[52][400];
static int height[52];
static int moves[820000][2];
static int move_count;
static int capacity;
static int empty_pole;

void move_ball(int src, int dst)
/*@ With (m k e : Z) (b0 : list (list Z)) (h0 : list Z) (log0 : list (list Z))
    Require 2 <= m && m <= 400 &&
      1 <= src && src <= 50 + 1 && 1 <= dst && dst <= 50 + 1 && src != dst &&
      0 <= k && k < BallLogCapacity && BallStorage(b0, h0) &&
      0 < Znth(src, h0, 0) && Znth(src, h0, 0) <= m && 0 <= Znth(dst, h0, 0) && Znth(dst, h0, 0) < m &&

      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    Ensure exists b1 h1 log1,
      BallStorage(b1, h1) &&
      h1 == replace_Znth(dst, Znth(dst, h0, 0) + 1, replace_Znth(src, Znth(src, h0, 0) - 1, h0)) &&
      BallStep(50, m, cons(src, cons(dst, nil)), BallStacks(b0, h0), BallStacks(b1, h1)) &&
      sublist(0, k, log1) == sublist(0, k, log0) &&
      Znth(k, log1, nil) == cons(src, cons(dst, nil)) &&
      BallLogIn(cons(src, cons(dst, nil)), sublist(k, k + 1, log1)) &&


      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log1) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log1, nil)) == 2) &&
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k + 1) * IntArray2::full(balls, 52, 400, b1) *
        IntArray::full(height, 52, h1) * IntArray2::full(moves, BallLogCapacity, 2, log1)
*/
{
    height[src] = height[src] - 1;
    /*@ Assert src == src@pre && dst == dst@pre &&
      2 <= m && m <= 400 &&
      1 <= src && src <= 50 + 1 && 1 <= dst && dst <= 50 + 1 && src != dst &&
      0 <= k && k < BallLogCapacity && BallStorage(b0, h0) &&
      0 < Znth(src, h0, 0) && Znth(src, h0, 0) <= m && 0 <= Znth(dst, h0, 0) && Znth(dst, h0, 0) < m &&
      Znth(src, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) == Znth(src, h0, 0) - 1 &&
      Znth(dst, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) == Znth(dst, h0, 0) &&
      0 <= Znth(src, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) && Znth(src, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) < 400 &&
      0 <= Znth(dst, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) && Znth(dst, replace_Znth(src, Znth(src, h0, 0) - 1, h0), 0) < 400 &&

      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) * data_at(&move_count, int, k) *
      IntArray2::full(balls, 52, 400, b0) * IntArray::full(height, 52, replace_Znth(src, Znth(src, h0, 0) - 1, h0)) *
      IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    int color = balls[src][height[src]];
    balls[dst][height[dst]] = color;
    height[dst] = height[dst] + 1;
    moves[move_count][0] = src;
    moves[move_count][1] = dst;
    move_count = move_count + 1;
}

int separate_pair(int x, int y, int middle, int *is_left)
/*@ With (m k0 e : Z) (b0 : list (list Z)) (h0 : list Z) (log0 : list (list Z))
    Require 2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity &&
      1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 &&
      BallStorage(b0, h0) && Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      undef_data_at(is_left, int) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    Ensure exists b1 h1 log1 k1 side,
      k0 <= k1 && k1 <= k0 + 6 * m && BallStorage(b1, h1) &&
      h1 == replace_Znth(e, m, replace_Znth(y, 0, h0)) &&
      __return == e && (side == 0 || side == 1) &&
      Znth(x, h1, 0) == m && Znth(y, h1, 0) == 0 && Znth(e, h1, 0) == m &&
      BallSide(middle, side, Znth(e, BallStacks(b1, h1), nil)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b1, h1)) &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k1, log1), BallStacks(b1, h1)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k1, log1)) &&
      sublist(0, k0, log1) == sublist(0, k0, log0) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log1) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log1, nil)) == 2) &&
      data_at(is_left, int, side) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, y) *
        data_at(&move_count, int, k1) * IntArray2::full(balls, 52, 400, b1) *
        IntArray::full(height, 52, h1) * IntArray2::full(moves, BallLogCapacity, 2, log1)
*/
{
    int marked_x[400];
    int marked_y[400];
    /*@ Inv Assert x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 &&
      BallStorage(b0, h0) && Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= i && i <= 400 && Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      undef_data_at(is_left, int) *
      IntArray::seg(marked_x, 0, i, zeros(i)) * IntArray::undef_seg(marked_x, i, 400) *
      IntArray::seg(marked_y, 0, i, zeros(i)) * IntArray::undef_seg(marked_y, i, 400) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    for (int i = 0; i < 400; i = i + 1) {
        marked_x[i] = 0;
        marked_y[i] = 0;
    }
    int left_count = 0;
    /*@ Inv Assert x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 &&
      BallStorage(b0, h0) && Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= i && i <= m &&
      left_count == BallSideCount(middle, sublist(0, i, Znth(x, BallStacks(b0, h0), nil))) + BallSideCount(middle, sublist(0, i, Znth(y, BallStacks(b0, h0), nil))) &&
      0 <= left_count && left_count <= 2 * i && Zlength(log0) == BallLogCapacity &&
      (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      undef_data_at(is_left, int) *
      IntArray::full(marked_x, 400, zeros(400)) * IntArray::full(marked_y, 400, zeros(400)) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    for (int i = 0; i < capacity; i = i + 1) {
        if (balls[x][i] <= middle) {
            left_count = left_count + 1;
        }
        if (balls[y][i] <= middle) {
            left_count = left_count + 1;
        }
    }
    if (left_count >= capacity) {
        *is_left = 1;
    } else {
        *is_left = 0;
    }
    int selected = 0;
    int count_x = 0;
    /*@ Inv Assert exists mx side,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 &&
      BallStorage(b0, h0) && Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 && 0 <= side && side <= 1 &&
      left_count == BallSideCount(middle, Znth(x, BallStacks(b0, h0), nil)) + BallSideCount(middle, Znth(y, BallStacks(b0, h0), nil)) &&
      ((side == 1 && m <= left_count) || (side == 0 && left_count < m)) &&
      m <= BallChosenCount(middle, side, app(Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil))) &&
      0 <= i && i <= m && 0 <= selected && selected <= m && count_x == selected &&
      selected == sum(mx) && selected == Z::min(m, BallChosenCount(middle, side, sublist(0, i, Znth(x, BallStacks(b0, h0), nil)))) &&
      BallMarked(middle, side, i, Znth(x, BallStacks(b0, h0), nil), mx) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, zeros(400)) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    for (int i = 0; i < capacity && selected < capacity; i = i + 1) {
        if ((balls[x][i] <= middle) == *is_left) {
            marked_x[i] = 1;
            selected = selected + 1;
            count_x = count_x + 1;
        }
    }
    /*@ Inv Assert exists mx my side,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 &&
      BallStorage(b0, h0) && Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 && 0 <= side && side <= 1 &&
      left_count == BallSideCount(middle, Znth(x, BallStacks(b0, h0), nil)) + BallSideCount(middle, Znth(y, BallStacks(b0, h0), nil)) &&
      ((side == 1 && m <= left_count) || (side == 0 && left_count < m)) &&
      m <= BallChosenCount(middle, side, app(Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil))) &&
      0 <= i && i <= m && 0 <= count_x && count_x <= selected && selected <= m &&
      count_x == sum(mx) && count_x == Z::min(m, BallChosenCount(middle, side, Znth(x, BallStacks(b0, h0), nil))) &&
      selected == count_x + sum(my) && sum(my) == Z::min(m - count_x, BallChosenCount(middle, side, sublist(0, i, Znth(y, BallStacks(b0, h0), nil)))) &&
      BallMarked(middle, side, m, Znth(x, BallStacks(b0, h0), nil), mx) && BallMarked(middle, side, i, Znth(y, BallStacks(b0, h0), nil), my) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    for (int i = 0; i < capacity && selected < capacity; i = i + 1) {
        if ((balls[y][i] <= middle) == *is_left) {
            marked_y[i] = 1;
            selected = selected + 1;
        }
    }
    int auxiliary = empty_pole;
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      0 <= i && i <= count_x && k == k0 + i &&
      Znth(x, BallStacks(b, h), nil) == Znth(x, BallStacks(b0, h0), nil) && Znth(y, BallStacks(b, h), nil) == sublist(0, m - i, Znth(y, BallStacks(b0, h0), nil)) &&
      Znth(e, BallStacks(b, h), nil) == rev(sublist(m - i, m, Znth(y, BallStacks(b0, h0), nil))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 0; i < count_x; i = i + 1) {
        move_ball(y, auxiliary);
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      -1 <= i && i < m && k == k0 + count_x + m - 1 - i &&
      Znth(x, BallStacks(b, h), nil) == sublist(0, i + 1, Znth(x, BallStacks(b0, h0), nil)) &&
      Znth(y, BallStacks(b, h), nil) == app(sublist(0, m - count_x, Znth(y, BallStacks(b0, h0), nil)), rev(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, i + 1, m, 1))) &&
      Znth(e, BallStacks(b, h), nil) == app(rev(sublist(m - count_x, m, Znth(y, BallStacks(b0, h0), nil))), rev(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, i + 1, m, 0))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = capacity - 1; i >= 0; i = i - 1) {
        if (marked_x[i]) {
            move_ball(x, y);
        } else {
            move_ball(x, auxiliary);
        }
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      0 <= i && i <= m - count_x && k == k0 + count_x + m + i &&
      Znth(x, BallStacks(b, h), nil) == sublist(0, i, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0)) &&
      Znth(y, BallStacks(b, h), nil) == app(sublist(0, m - count_x, Znth(y, BallStacks(b0, h0), nil)), rev(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1))) &&
      Znth(e, BallStacks(b, h), nil) == app(rev(sublist(m - count_x, m, Znth(y, BallStacks(b0, h0), nil))), rev(sublist(i, m - count_x, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0)))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 0; i < capacity - count_x; i = i + 1) {
        move_ball(auxiliary, x);
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      0 <= i && i <= count_x && k == k0 + 2 * m + i &&
      Znth(x, BallStacks(b, h), nil) == app(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0), sublist(0, i, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1))) &&
      Znth(y, BallStacks(b, h), nil) == app(sublist(0, m - count_x, Znth(y, BallStacks(b0, h0), nil)), rev(sublist(i, count_x, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1)))) &&
      Znth(e, BallStacks(b, h), nil) == rev(sublist(m - count_x, m, Znth(y, BallStacks(b0, h0), nil))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 0; i < count_x; i = i + 1) {
        move_ball(y, x);
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      0 <= i && i <= count_x && k == k0 + 2 * m + count_x + i &&
      Znth(x, BallStacks(b, h), nil) == app(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0), BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1)) &&
      Znth(y, BallStacks(b, h), nil) == app(sublist(0, m - count_x, Znth(y, BallStacks(b0, h0), nil)), sublist(0, i, sublist(m - count_x, m, Znth(y, BallStacks(b0, h0), nil)))) &&
      Znth(e, BallStacks(b, h), nil) == rev(sublist(i, count_x, sublist(m - count_x, m, Znth(y, BallStacks(b0, h0), nil)))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 0; i < count_x; i = i + 1) {
        move_ball(auxiliary, y);
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      0 <= i && i <= count_x && k == k0 + 2 * m + 2 * count_x + i &&
      Znth(x, BallStacks(b, h), nil) == app(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0), sublist(0, count_x - i, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1))) &&
      Znth(y, BallStacks(b, h), nil) == Znth(y, BallStacks(b0, h0), nil) && Znth(e, BallStacks(b, h), nil) == rev(sublist(count_x - i, count_x, BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 0; i < count_x; i = i + 1) {
        move_ball(x, auxiliary);
    }
    /*@ Inv Assert exists b h log mx my side k,
      x == x@pre && y == y@pre && middle == middle@pre && is_left == is_left@pre &&
      2 <= m && m <= 400 && 0 <= k0 && k0 + 6 * m <= BallLogCapacity && 1 <= x && x <= 50 + 1 && 1 <= y && y <= 50 + 1 && 1 <= e && e <= 50 + 1 &&
      x != y && x != e && y != e && 1 <= middle && middle < 50 && auxiliary == e &&
      BallSelection(middle, side, m, Znth(x, BallStacks(b0, h0), nil), Znth(y, BallStacks(b0, h0), nil), mx, my, count_x) &&
      selected == m && 0 <= count_x && count_x <= m && 0 <= left_count && left_count <= 2 * m &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      Znth(x, h0, 0) == m && Znth(y, h0, 0) == m && Znth(e, h0, 0) == 0 &&
      0 <= Znth(x, h, 0) && Znth(x, h, 0) <= m &&
      0 <= Znth(y, h, 0) && Znth(y, h, 0) <= m &&
      0 <= Znth(e, h, 0) && Znth(e, h, 0) <= m &&
      BallFrame(cons(x, cons(y, cons(e, nil))), h0, h) && k0 <= k && k <= k0 + 6 * m &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(cons(x, cons(y, cons(e, nil))), sublist(k0, k, log)) &&
      BallFrame(cons(x, cons(y, cons(e, nil))), BallStacks(b0, h0), BallStacks(b, h)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      -1 <= i && i < m && k == k0 + 2 * m + 3 * count_x + m - 1 - i &&
      Znth(x, BallStacks(b, h), nil) == app(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 0), rev(BallMarkedPart(Znth(y, BallStacks(b0, h0), nil), my, i + 1, m, 0))) &&
      Znth(y, BallStacks(b, h), nil) == sublist(0, i + 1, Znth(y, BallStacks(b0, h0), nil)) &&
      Znth(e, BallStacks(b, h), nil) == app(rev(BallMarkedPart(Znth(x, BallStacks(b0, h0), nil), mx, 0, m, 1)), rev(BallMarkedPart(Znth(y, BallStacks(b0, h0), nil), my, i + 1, m, 1))) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      data_at(is_left, int, side) * IntArray::full(marked_x, 400, mx) *
      IntArray::full(marked_y, 400, my) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = capacity - 1; i >= 0; i = i - 1) {
        if (marked_y[i]) {
            move_ball(y, auxiliary);
        } else {
            move_ball(y, x);
        }
    }
    empty_pole = y;
    return auxiliary;
}

void sort_colors(int low, int high, const int poles[])
/*@ With (m k0 e0 : Z) (ps h0 : list Z) (b0 log0 : list (list Z))
    Require 2 <= m && m <= 400 &&
      1 <= low && low <= high && high <= 50 &&
      0 <= k0 && k0 + BallSortBudget(m, low, high) <= BallLogCapacity &&
      1 <= e0 && e0 <= 50 + 1 && Zlength(ps) == high - low + 1 &&
      (forall (j: Z), 0 <= j && j < high - low + 1 => 1 <= Znth(j, ps, 0) && Znth(j, ps, 0) <= 50 + 1) &&
      BallStorage(b0, h0) && BallRegionHeights(m, app(ps, cons(e0, nil)), e0, h0) && BallRegion(m, low, high, app(ps, cons(e0, nil)), e0, BallStacks(b0, h0)) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      IntArray::full(poles, high - low + 1, ps) * IntArray::undef_seg(poles, high - low + 1, 50) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e0) *
        data_at(&move_count, int, k0) * IntArray2::full(balls, 52, 400, b0) *
        IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    Ensure exists b1 h1 log1 k1 e1,
      k0 <= k1 && k1 <= k0 + BallSortBudget(m, low, high) && 1 <= e1 && e1 <= 50 + 1 &&
      BallStorage(b1, h1) && BallRegionHeights(m, app(ps, cons(e0, nil)), e1, h1) &&
      BallFrame(app(ps, cons(e0, nil)), h0, h1) && BallRegionSolved(m, low, high, app(ps, cons(e0, nil)), e1, BallStacks(b1, h1)) &&
      BallFrame(app(ps, cons(e0, nil)), BallStacks(b0, h0), BallStacks(b1, h1)) &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k1, log1), BallStacks(b1, h1)) &&
      BallLogIn(app(ps, cons(e0, nil)), sublist(k0, k1, log1)) &&
      sublist(0, k0, log1) == sublist(0, k0, log0) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log1) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log1, nil)) == 2) &&
      IntArray::undef_full(poles, 50) *

      data_at(&capacity, int, m) * data_at(&empty_pole, int, e1) *
        data_at(&move_count, int, k1) * IntArray2::full(balls, 52, 400, b1) *
        IntArray::full(height, 52, h1) * IntArray2::full(moves, BallLogCapacity, 2, log1)
*/
{
    if (low == high) {
        return;
    }
    int middle = (low + high) / 2;
    int left[50];
    int right[50];
    int left_size = 0;
    int right_size = 0;
    int carry = poles[0];
    /*@ Inv Assert exists b h log lp rp k e,
      low == low@pre && high == high@pre && poles == poles@pre &&
      2 <= m && m <= 400 && 1 <= low && low <= high && high <= 50 &&
      0 <= k0 && k0 + BallSortBudget(m, low, high) <= BallLogCapacity &&
      1 <= e0 && e0 <= 50 + 1 && Zlength(ps) == high - low + 1 &&
      (forall (j: Z), 0 <= j && j < high - low + 1 => 1 <= Znth(j, ps, 0) && Znth(j, ps, 0) <= 50 + 1) &&
      low < high && middle == (low + high) / 2 && low <= middle && middle < high &&
      1 <= i && i <= high - low + 1 && carry == Znth(0, ps, 0) && 1 <= carry && carry <= 50 + 1 &&
      0 <= left_size && 0 <= right_size && left_size + right_size == i - 1 &&
      Zlength(lp) == left_size && Zlength(rp) == right_size &&
      k0 <= k && k <= k0 + 6 * m * (i - 1) && 1 <= e && e <= 50 + 1 &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      BallRegionHeights(m, app(ps, cons(e0, nil)), e, h) && BallFrame(app(ps, cons(e0, nil)), h0, h) &&
      BallPartition(m, low, high, middle, app(ps, cons(e0, nil)), carry, lp, rp, sublist(i, high - low + 1, ps), e, BallStacks(b, h)) &&
      BallFrame(app(ps, cons(e0, nil)), BallStacks(b0, h0), BallStacks(b, h)) &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(app(ps, cons(e0, nil)), sublist(k0, k, log)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      IntArray::full(poles, high - low + 1, ps) * IntArray::undef_seg(poles, high - low + 1, 50) *
      IntArray::seg(left, 0, left_size, lp) * IntArray::undef_seg(left, left_size, 50) *
      IntArray::seg(right, 0, right_size, rp) * IntArray::undef_seg(right, right_size, 50) *


      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    for (int i = 1; i <= high - low; i = i + 1) {
        int is_left;
        int pure = separate_pair(carry, poles[i], middle, &is_left);
        if (is_left) {
            left[left_size] = pure;
            left_size = left_size + 1;
        } else {
            right[right_size] = pure;
            right_size = right_size + 1;
        }
    }
    if (balls[carry][0] <= middle) {
        left[left_size] = carry;
        left_size = left_size + 1;
    } else {
        right[right_size] = carry;
        right_size = right_size + 1;
    }
    /*@ Assert exists b h log lp rp k e,
      low == low@pre && high == high@pre && poles == poles@pre &&
      2 <= m && m <= 400 && 1 <= low && low <= high && high <= 50 &&
      0 <= k0 && k0 + BallSortBudget(m, low, high) <= BallLogCapacity &&
      1 <= e0 && e0 <= 50 + 1 && Zlength(ps) == high - low + 1 &&
      (forall (j: Z), 0 <= j && j < high - low + 1 => 1 <= Znth(j, ps, 0) && Znth(j, ps, 0) <= 50 + 1) &&
      low < high && middle == (low + high) / 2 && low <= middle && middle < high &&
      left_size == middle - low + 1 && right_size == high - middle &&
      carry == Znth(0, ps, 0) && 1 <= carry && carry <= 51 &&
      k0 <= k && k <= k0 + 6 * m * (high - low) && 1 <= e && e <= 50 + 1 &&
      BallStorage(b0, h0) && BallStorage(b, h) &&
      BallRegionHeights(m, app(ps, cons(e0, nil)), e, h) && BallFrame(app(ps, cons(e0, nil)), h0, h) &&
      BallBipartition(m, low, high, middle, app(ps, cons(e0, nil)), lp, rp, e, BallStacks(b, h)) &&
      BallFrame(app(ps, cons(e0, nil)), BallStacks(b0, h0), BallStacks(b, h)) &&
      BallRun(50, m, BallStacks(b0, h0), sublist(k0, k, log), BallStacks(b, h)) &&
      BallLogIn(app(ps, cons(e0, nil)), sublist(k0, k, log)) &&
      sublist(0, k0, log) == sublist(0, k0, log0) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log, nil)) == 2) &&
      IntArray::full(poles, high - low + 1, ps) * IntArray::undef_seg(poles, high - low + 1, 50) *
      IntArray::seg(left, 0, (low + high) / 2 - low + 1, lp) * IntArray::undef_seg(left, (low + high) / 2 - low + 1, 50) *
      IntArray::seg(right, 0, high - ((low + high) / 2 + 1) + 1, rp) * IntArray::undef_seg(right, high - ((low + high) / 2 + 1) + 1, 50) *


      data_at(&capacity, int, m) * data_at(&empty_pole, int, e) *
        data_at(&move_count, int, k) * IntArray2::full(balls, 52, 400, b) *
        IntArray::full(height, 52, h) * IntArray2::full(moves, BallLogCapacity, 2, log)
    */
    sort_colors(low, middle, (int *)&left);
    sort_colors(middle + 1, high, (int *)&right);
}

int solve_ball_game(int n, int m)
/*@ With (b0 log0 : list (list Z)) (h0 : list Z) (old_capacity old_empty old_count : Z)
    Require 2 <= n && n <= 50 && 2 <= m && m <= 400 &&
      Zlength(b0) == 52 && Zlength(h0) == 52 &&
      (forall (p: Z), 0 <= p && p < 52 => Zlength(Znth(p, b0, nil)) == 400) &&
      (forall (p: Z) (j: Z), 1 <= p && p <= n && 0 <= j && j < m =>
        1 <= Znth(j, Znth(p, b0, nil), 0) && Znth(j, Znth(p, b0, nil), 0) <= n) &&
      (forall (c: Z), 1 <= c && c <= n => BallMultiplicity(c, concat(sublist(1, n + 1, BallStacks(b0, BallInitialHeights(n, m, h0))))) == m) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      data_at(&capacity, int, old_capacity) * data_at(&empty_pole, int, old_empty) *
      data_at(&move_count, int, old_count) * IntArray2::full(balls, 52, 400, b0) *
      IntArray::full(height, 52, h0) * IntArray2::full(moves, BallLogCapacity, 2, log0)
    Ensure exists b1 h1 log1 e1,
      BallGameSpec(n, m, BallStacks(b0, BallInitialHeights(n, m, h0)), __return, log1, b1, h1) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      Zlength(log1) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log1, nil)) == 2) &&
      data_at(&capacity, int, m) * data_at(&empty_pole, int, e1) *
      data_at(&move_count, int, __return) * IntArray2::full(balls, 52, 400, b1) *
      IntArray::full(height, 52, h1) * IntArray2::full(moves, BallLogCapacity, 2, log1)
*/
{
    int poles[50];
    capacity = m;
    empty_pole = n + 1;
    move_count = 0;
    /*@ Inv Assert exists ps hcur,
      n == n@pre && m == m@pre && 2 <= n && n <= 50 && 2 <= m && m <= 400 &&
      1 <= i && i <= n + 1 && Zlength(ps) == i - 1 && Zlength(hcur) == 52 &&
      Zlength(b0) == 52 && Zlength(h0) == 52 &&
      (forall (p: Z), 0 <= p && p < 52 => Zlength(Znth(p, b0, nil)) == 400) &&
      (forall (p: Z) (j: Z), 1 <= p && p <= n && 0 <= j && j < m =>
        1 <= Znth(j, Znth(p, b0, nil), 0) && Znth(j, Znth(p, b0, nil), 0) <= n) &&
      (forall (c: Z), 1 <= c && c <= n => BallMultiplicity(c, concat(sublist(1, n + 1, BallStacks(b0, BallInitialHeights(n, m, h0))))) == m) &&
      (forall (p: Z), 1 <= p && p < i => Znth(p, hcur, 0) == m) &&
      (forall (p: Z), 0 <= p && p < 52 && (p < 1 || i <= p) => Znth(p, hcur, 0) == Znth(p, h0, 0)) &&
      (forall (j: Z), 0 <= j && j < i - 1 => Znth(j, ps, 0) == j + 1) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      IntArray::seg(poles, 0, i - 1, ps) * IntArray::undef_seg(poles, i - 1, 50) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, n + 1) * data_at(&move_count, int, 0) *
      IntArray2::full(balls, 52, 400, b0) * IntArray::full(height, 52, hcur) *
      IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    for (int i = 1; i <= n; i = i + 1) {
        height[i] = m;
        poles[i - 1] = i;
    }
    height[n + 1] = 0;
    /*@ Assert exists ps,
      n == n@pre && m == m@pre && 2 <= n && n <= 50 && 2 <= m && m <= 400 &&
      Zlength(ps) == n && (forall (j: Z), 0 <= j && j < n => Znth(j, ps, 0) == j + 1) &&
      Zlength(b0) == 52 && Zlength(h0) == 52 &&
      (forall (p: Z), 0 <= p && p < 52 => Zlength(Znth(p, b0, nil)) == 400) &&
      BallState(n, m, b0, BallInitialHeights(n, m, h0)) &&
      (forall (p: Z), 1 <= p && p <= n => Znth(p, BallInitialHeights(n, m, h0), 0) == m) && Znth(n + 1, BallInitialHeights(n, m, h0), 0) == 0 &&
      (forall (c: Z), 1 <= c && c <= n => BallMultiplicity(c, concat(sublist(1, n + 1, BallStacks(b0, BallInitialHeights(n, m, h0))))) == m) &&
      Zlength(log0) == BallLogCapacity && (forall (jj: Z), 0 <= jj && jj < BallLogCapacity => Zlength(Znth(jj, log0, nil)) == 2) &&
      IntArray::seg(poles, 0, n - 1 + 1, ps) * IntArray::undef_seg(poles, n - 1 + 1, 50) *
      data_at(&capacity, int, m) * data_at(&empty_pole, int, n + 1) * data_at(&move_count, int, 0) *
      IntArray2::full(balls, 52, 400, b0) * IntArray::full(height, 52, BallInitialHeights(n, m, h0)) *
      IntArray2::full(moves, BallLogCapacity, 2, log0)
    */
    sort_colors(1, n, (int *)&poles);
    return move_count;
}
