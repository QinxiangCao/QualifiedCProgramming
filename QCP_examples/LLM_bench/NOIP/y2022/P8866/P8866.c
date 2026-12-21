/* Core array declarations copied without semantic changes from the eligible
   2026-09-15 QCP_demos_LLM headers; no quoted C include is needed. */
/*@ Extern
 (IntArray::full : Z -> Z -> list Z -> Assertion)
 (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_full : Z -> Z -> Assertion)
 (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
 (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
 (IntArray::undef_missing_i : Z -> Z -> Z -> Z -> Assertion)
 (IntArray2::full : Z -> Z -> Z -> list (list Z) -> Assertion)
 (IntArray2::missing_i : Z -> Z -> Z -> Z -> Z -> list (list Z) -> Assertion)
 (Znth : {A} -> Z -> list A -> A -> A)
 (Zlength : {A} -> list A -> Z)
 (replace_Znth : {A} -> Z -> A -> list A -> list A)
 (sublist : {A} -> Z -> Z -> list A -> list A)
 (sum : list Z -> Z)
 (MeowRows : list (list Z) -> Z -> Z -> Prop)
 (MeowEvenCards : list Z -> Prop)
 (MeowSpec : list Z -> Z -> Z -> list (list Z) -> Prop)
 (MeowTrace : list Z -> Z -> list (list Z) -> Z -> list (list Z) -> Prop)
 (MeowBoard : list (list Z) -> list Z -> Z -> list (list Z))
 (MeowNextAt : list Z -> Z -> Z -> Z -> Prop)
 (MeowNextTable : list Z -> Z -> Z -> list Z -> Prop)
 (MeowLocations : Z -> Z -> list (list Z) -> list Z -> list Z -> Prop)
 (MeowWanted : Z -> Z -> list Z -> Z)
 (MeowAvailable : Z -> list Z -> list Z -> list Z -> Z -> Prop)
 (MeowPackages : Z -> list (list Z) -> list Z -> Z -> list Z -> Prop)
 (MeowPushUpdate : Z -> Z -> list Z -> list (list Z) -> list Z -> list Z -> list (list Z) -> list Z -> Prop)
 (MeowBottomUpdate : Z -> Z -> Z -> list Z -> list (list Z) -> list Z -> list Z -> list (list Z) -> list Z -> Prop)
*/
/*@ include strategies "int_array.strategies" */
/*@ include strategies "array2.strategies" */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2022.P8866.meow_lib */

#define LIMIT 2000000
static int next_occurrence[LIMIT], next_color[602], location[602];
static int stacks[301][3], size[301], spare;
static int previous[301], following[301], available[301], first;
static int operations[3000000][3], operation_count;

void refresh(int stack)
/*@ With (sp: Z) (h: Z) (sz: list Z) (pv: list Z) (nx: list Z) (av: list Z)
 Require
      Zlength(sz) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      1 <= stack && stack <= 300 &&
   1 <= sp && sp <= 300 && 0 <= Znth(stack, sz, 0) && Znth(stack, sz, 0) <= 3 &&
   MeowAvailable(300, pv, nx, av, h) &&
   data_at(&spare, int, sp) * data_at(&first, int, h) *
   IntArray::full(size, 301, sz) * IntArray::full(previous, 301, pv) *
   IntArray::full(following, 301, nx) * IntArray::full(available, 301, av)
 Ensure exists pv1 nx1 h1,
      Zlength(sz) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      Zlength(pv1) == 301 &&
      Zlength(nx1) == 301 &&
      Zlength(replace_Znth(stack, MeowWanted(stack, sp, sz), av)) == 301 &&
      MeowAvailable(300, pv1, nx1, replace_Znth(stack, MeowWanted(stack, sp, sz), av), h1) &&
   data_at(&spare, int, sp) * data_at(&first, int, h1) *
   IntArray::full(size, 301, sz) * IntArray::full(previous, 301, pv1) *
   IntArray::full(following, 301, nx1) *
   IntArray::full(available, 301, replace_Znth(stack, MeowWanted(stack, sp, sz), av))
*/
{
    int wanted = stack != spare && size[stack] < 2;
    /*@ Assert
      Zlength(sz) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      stack == stack@pre && 1 <= stack && stack <= 300 &&
      1 <= sp && sp <= 300 && 0 <= Znth(stack, sz, 0) && Znth(stack, sz, 0) <= 3 &&
      wanted == MeowWanted(stack, sp, sz) && 0 <= wanted && wanted <= 1 &&
      0 <= h && h <= 300 &&
      (Znth(stack, av, 0) == 0 || Znth(stack, av, 0) == 1) &&
      (Znth(stack, av, 0) == 1 =>
        (0 <= Znth(stack, pv, 0) && Znth(stack, pv, 0) <= 300 &&
         0 <= Znth(stack, nx, 0) && Znth(stack, nx, 0) <= 300)) &&
      (Znth(stack, av, 0) == 1 =>
        Znth(stack, replace_Znth(Znth(stack, pv, 0), Znth(stack, nx, 0), nx), 0) ==
          Znth(stack, nx, 0)) &&
      MeowAvailable(300, pv, nx, av, h) &&
      data_at(&spare, int, sp) * data_at(&first, int, h) *
      IntArray::full(size, 301, sz) * IntArray::full(previous, 301, pv) *
      IntArray::full(following, 301, nx) * IntArray::full(available, 301, av)
    */
    if (wanted == available[stack]) return;
    if (wanted) {
        previous[stack] = 0;
        following[stack] = first;
        if (first) previous[first] = stack;
        first = stack;
    } else {
        if (previous[stack]) following[previous[stack]] = following[stack];
        else first = following[stack];
        if (following[stack]) previous[following[stack]] = previous[stack];
    }
    available[stack] = wanted;
}

void record_push(int stack, int color)
/*@ With (sp: Z) (h: Z) (cnt: Z)
 (sz: list Z) (tb: list (list Z)) (lc: list Z) (pv: list Z) (nx: list Z)
 (av: list Z) (log: list (list Z))
 Require
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      1 <= stack && stack <= 300 &&
   1 <= color && color <= 601 && 1 <= sp && sp <= 300 &&
   0 <= cnt && cnt < 3000000 &&
   0 <= sz[stack] && sz[stack] <= 3 &&
   (sz[stack] == 3 => tb[stack][2] == color) &&
   MeowAvailable(300, pv, nx, av, h) &&
   data_at(&spare, int, sp) * data_at(&first, int, h) *
   data_at(&operation_count, int, cnt) *
   IntArray::full(size, 301, sz) * IntArray2::full(stacks, 301, 3, tb) *
   IntArray::full(location, 602, lc) * IntArray::full(previous, 301, pv) *
   IntArray::full(following, 301, nx) * IntArray::full(available, 301, av) *
   IntArray2::full(operations, 3000000, 3, log)
 Ensure exists sz1 tb1 lc1 pv1 nx1 h1,
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      Zlength(sz1) == 301 &&
      Zlength(lc1) == 602 &&
      Zlength(pv1) == 301 &&
      Zlength(nx1) == 301 &&
      Zlength(replace_Znth(stack, MeowWanted(stack, sp, sz1), av)) == 301 &&
      MeowRows(tb1, 301, 3) &&
      MeowRows(replace_Znth(cnt, cons(1, cons(stack, cons(0, nil))), log), 3000000, 3) &&
      MeowPushUpdate(stack, color, sz, tb, lc, sz1, tb1, lc1) &&
   MeowAvailable(300, pv1, nx1, replace_Znth(stack, MeowWanted(stack, sp, sz1), av), h1) &&
   data_at(&spare, int, sp) * data_at(&first, int, h1) *
   data_at(&operation_count, int, cnt + 1) *
   IntArray::full(size, 301, sz1) * IntArray2::full(stacks, 301, 3, tb1) *
   IntArray::full(location, 602, lc1) * IntArray::full(previous, 301, pv1) *
   IntArray::full(following, 301, nx1) *
   IntArray::full(available, 301, replace_Znth(stack, MeowWanted(stack, sp, sz1), av)) *
   IntArray2::full(operations, 3000000, 3,
     replace_Znth(cnt, cons(1, cons(stack, cons(0, nil))), log))
*/
{
    operations[operation_count][0] = 1;
    operations[operation_count][1] = stack;
    operations[operation_count][2] = 0;
    operation_count = operation_count + 1;
    /*@ Assert
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      MeowRows(replace_Znth(cnt, cons(1, cons(stack, cons(0, nil))), log), 3000000, 3) &&
      stack == stack@pre && color == color@pre &&
      1 <= stack && stack <= 300 &&
      1 <= color && color <= 601 && 1 <= sp && sp <= 300 &&
      0 <= cnt && cnt < 3000000 && 0 <= sz[stack] && sz[stack] <= 3 &&
      (sz[stack] != 0 => (0 <= sz[stack] - 1 && sz[stack] - 1 < 3)) &&
      (sz[stack] == 3 => tb[stack][2] == color) &&
      (sz[stack] != 0 && Znth(sz[stack] - 1, tb[stack], 0) != color => sz[stack] < 3) &&
      MeowAvailable(300, pv, nx, av, h) &&
      data_at(&spare, int, sp) * data_at(&first, int, h) *
      data_at(&operation_count, int, cnt + 1) *
      IntArray::full(size, 301, sz) * IntArray2::full(stacks, 301, 3, tb) *
      IntArray::full(location, 602, lc) * IntArray::full(previous, 301, pv) *
      IntArray::full(following, 301, nx) * IntArray::full(available, 301, av) *
      IntArray2::full(operations, 3000000, 3,
        replace_Znth(cnt, cons(1, cons(stack, cons(0, nil))), log))
    */
    if (size[stack] && stacks[stack][size[stack] - 1] == color) {
        size[stack] = size[stack] - 1;
        location[color] = 0;
    } else {
        stacks[stack][size[stack]] = color;
        size[stack] = size[stack] + 1;
        location[color] = stack;
    }
    refresh(stack);
}

void remove_bottom(int stack, int color)
/*@ With (sp: Z) (h: Z) (cnt: Z)
 (sz: list Z) (tb: list (list Z)) (lc: list Z) (pv: list Z) (nx: list Z)
 (av: list Z) (log: list (list Z))
 Require
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      1 <= stack && stack <= 300 &&
   1 <= color && color <= 601 && 1 <= sp && sp <= 300 && stack != sp &&
   0 <= cnt && cnt + 2 <= 3000000 &&
   2 <= Znth(stack, sz, 0) && Znth(stack, sz, 0) <= 3 &&
   Znth(sp, sz, 0) == 0 && Znth(0, Znth(stack, tb, nil), 0) == color &&
   MeowAvailable(300, pv, nx, av, h) &&
   data_at(&spare, int, sp) * data_at(&first, int, h) *
   data_at(&operation_count, int, cnt) *
   IntArray::full(size, 301, sz) * IntArray2::full(stacks, 301, 3, tb) *
   IntArray::full(location, 602, lc) * IntArray::full(previous, 301, pv) *
   IntArray::full(following, 301, nx) * IntArray::full(available, 301, av) *
   IntArray2::full(operations, 3000000, 3, log)
 Ensure exists sz1 tb1 lc1 pv1 nx1 h1,
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      Zlength(sz1) == 301 &&
      Zlength(lc1) == 602 &&
      Zlength(pv1) == 301 &&
      Zlength(nx1) == 301 &&
      Zlength(replace_Znth(sp, 0, replace_Znth(stack, MeowWanted(stack, sp, sz1), av))) == 301 &&
      MeowRows(tb1, 301, 3) &&
      MeowRows(replace_Znth(cnt + 1, cons(2, cons(stack, cons(sp, nil))),
       replace_Znth(cnt, cons(1, cons(sp, cons(0, nil))), log)), 3000000, 3) &&
      MeowBottomUpdate(stack, sp, color, sz, tb, lc, sz1, tb1, lc1) &&
   MeowAvailable(300, pv1, nx1,
     replace_Znth(sp, 0, replace_Znth(stack, MeowWanted(stack, sp, sz1), av)), h1) &&
   data_at(&spare, int, sp) * data_at(&first, int, h1) *
   data_at(&operation_count, int, cnt + 2) *
   IntArray::full(size, 301, sz1) * IntArray2::full(stacks, 301, 3, tb1) *
   IntArray::full(location, 602, lc1) * IntArray::full(previous, 301, pv1) *
   IntArray::full(following, 301, nx1) *
   IntArray::full(available, 301,
     replace_Znth(sp, 0, replace_Znth(stack, MeowWanted(stack, sp, sz1), av))) *
   IntArray2::full(operations, 3000000, 3,
     replace_Znth(cnt + 1, cons(2, cons(stack, cons(sp, nil))),
       replace_Znth(cnt, cons(1, cons(sp, cons(0, nil))), log)))
*/
{
    int auxiliary = spare;
    record_push(auxiliary, color);
    operations[operation_count][0] = 2;
    operations[operation_count][1] = stack;
    operations[operation_count][2] = auxiliary;
    operation_count = operation_count + 1;
    /*@ Inv Assert exists tc pc nc hc,
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(av) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      Zlength(replace_Znth(sp, 1, sz)) == 301 &&
      Zlength(replace_Znth(color, sp, lc)) == 602 &&
      Zlength(pc) == 301 &&
      Zlength(nc) == 301 &&
      Zlength(replace_Znth(sp, 0, av)) == 301 &&
      MeowRows(tc, 301, 3) &&
      MeowRows(replace_Znth(cnt + 1, cons(2, cons(stack, cons(sp, nil))),
          replace_Znth(cnt, cons(1, cons(sp, cons(0, nil))), log)), 3000000, 3) &&
      stack == stack@pre && color == color@pre && auxiliary == sp &&
      1 <= stack && stack <= 300 &&
      1 <= color && color <= 601 && 1 <= sp && sp <= 300 && stack != sp &&
      0 <= cnt && cnt + 2 <= 3000000 &&
      2 <= Znth(stack, sz, 0) && Znth(stack, sz, 0) <= 3 &&
      Znth(sp, sz, 0) == 0 && Znth(0, Znth(stack, tb, nil), 0) == color &&
      1 <= j && j <= Znth(stack, sz, 0) &&
      replace_Znth(sp, 1, sz)[stack] == Znth(stack, sz, 0) &&
      2 <= replace_Znth(sp, 1, sz)[stack] && replace_Znth(sp, 1, sz)[stack] <= 3 &&
      replace_Znth(sp, 1, sz)[sp] == 1 &&
      (forall (t: Z) (q: Z), (0 <= t && t < 301 && 0 <= q && q < 3) =>
        ((t == sp && q == 0 => Znth(q, Znth(t, tc, nil), 0) == color) &&
         (t == stack && q < j - 1 =>
           Znth(q, Znth(t, tc, nil), 0) == Znth(q + 1, Znth(t, tb, nil), 0)) &&
         ((t != sp || q != 0) && (t != stack || j - 1 <= q) =>
           Znth(q, Znth(t, tc, nil), 0) == Znth(q, Znth(t, tb, nil), 0)))) &&
      MeowAvailable(300, pc, nc, replace_Znth(sp, 0, av), hc) &&
      data_at(&spare, int, sp) * data_at(&first, int, hc) *
      data_at(&operation_count, int, cnt + 2) *
      IntArray::full(size, 301, replace_Znth(sp, 1, sz)) *
      IntArray2::full(stacks, 301, 3, tc) *
      IntArray::full(location, 602, replace_Znth(color, sp, lc)) *
      IntArray::full(previous, 301, pc) * IntArray::full(following, 301, nc) *
      IntArray::full(available, 301, replace_Znth(sp, 0, av)) *
      IntArray2::full(operations, 3000000, 3,
        replace_Znth(cnt + 1, cons(2, cons(stack, cons(sp, nil))),
          replace_Znth(cnt, cons(1, cons(sp, cons(0, nil))), log)))
    */
    for (int j = 1; j < size[stack]; j = j + 1) stacks[stack][j - 1] = stacks[stack][j];
    size[stack] = size[stack] - 1;
    size[auxiliary] = size[auxiliary] - 1;
    location[color] = 0;
    refresh(stack);
    refresh(auxiliary);
}

int eliminate_cards(int n, int m, int k, int *cards)
/*@ With (deck: list Z) (no0: list Z) (nc0: list Z) (tb0: list (list Z))
 (pv0: list Z) (nx0: list Z) (log0: list (list Z))
 Require
      Zlength(deck) == m &&
      Zlength(no0) == 2000000 &&
      Zlength(nc0) == 602 &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
   1 <= k && k <= 2 * n - 1 &&
   (forall (q: Z), (0 <= q && q < m) =>
     (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
   MeowEvenCards(deck) &&
   IntArray::full(cards, m, deck) * IntArray::full(next_occurrence, 2000000, no0) *
   IntArray::full(next_color, 602, nc0) * IntArray::undef_full(size, 301) *
   IntArray::undef_full(location, 602) * IntArray::undef_full(available, 301) *
   IntArray2::full(stacks, 301, 3, tb0) *
   IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
   IntArray2::full(operations, 3000000, 3, log0) *
   undef_data_at(&spare, int) * undef_data_at(&first, int) *
   undef_data_at(&operation_count, int)
 Ensure exists no nc sz lc tb pv nx av log sp h,
      Zlength(deck) == m &&
      Zlength(no) == 2000000 &&
      Zlength(nc) == 602 &&
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(av) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      MeowSpec(deck, n, __return, log) &&
   IntArray::full(cards, m, deck) * IntArray::full(next_occurrence, 2000000, no) *
   IntArray::full(next_color, 602, nc) * IntArray::full(size, 301, sz) *
   IntArray::full(location, 602, lc) * IntArray::full(available, 301, av) *
   IntArray2::full(stacks, 301, 3, tb) *
   IntArray::full(previous, 301, pv) * IntArray::full(following, 301, nx) *
   IntArray2::full(operations, 3000000, 3, log) *
   data_at(&spare, int, sp) * data_at(&first, int, h) *
   data_at(&operation_count, int, __return)
*/
{
    /*@ Inv Assert exists zs,
      Zlength(no0) == 2000000 &&
      Zlength(nc0) == 602 &&
      Zlength(deck) == m &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      Zlength(zs) == reset &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && 0 <= reset && reset <= 301 &&
      (forall (q: Z), (0 <= q && q < reset) => Znth(q, zs, 0) == 0) &&
      IntArray::seg(size, 0, reset, zs) * IntArray::undef_seg(size, reset, 301) *
      IntArray::undef_full(location, 602) * IntArray::undef_full(available, 301) *
      IntArray::full(next_occurrence, 2000000, no0) * IntArray::full(next_color, 602, nc0) *
      IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) *
      IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
      IntArray2::full(operations, 3000000, 3, log0) * undef_data_at(&spare, int) * undef_data_at(&first, int) *
      undef_data_at(&operation_count, int)
    */
    for (int reset = 0; reset < 301; reset = reset + 1) size[reset] = 0;
    /*@ Inv Assert exists zs zl,
      Zlength(zs) == 301 &&
      Zlength(no0) == 2000000 &&
      Zlength(nc0) == 602 &&
      Zlength(deck) == m &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      Zlength(zl) == reset &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && 0 <= reset && reset <= 602 &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, zs, 0) == 0) && (forall (q: Z), (0 <= q && q < reset) => Znth(q, zl, 0) == 0) &&
      IntArray::full(size, 301, zs) *
      IntArray::seg(location, 0, reset, zl) * IntArray::undef_seg(location, reset, 602) *
      IntArray::undef_full(available, 301) *
      IntArray::full(next_occurrence, 2000000, no0) * IntArray::full(next_color, 602, nc0) *
      IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) *
      IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
      IntArray2::full(operations, 3000000, 3, log0) * undef_data_at(&spare, int) * undef_data_at(&first, int) *
      undef_data_at(&operation_count, int)
    */
    for (int reset = 0; reset < 602; reset = reset + 1) location[reset] = 0;
    /*@ Inv Assert exists zs zl za,
      Zlength(zs) == 301 &&
      Zlength(zl) == 602 &&
      Zlength(no0) == 2000000 &&
      Zlength(nc0) == 602 &&
      Zlength(deck) == m &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      Zlength(za) == reset &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && 0 <= reset && reset <= 301 &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, zs, 0) == 0) && (forall (q: Z), (0 <= q && q < 602) => Znth(q, zl, 0) == 0) &&
      (forall (q: Z), (0 <= q && q < reset) => Znth(q, za, 0) == 0) &&
      IntArray::full(size, 301, zs) * IntArray::full(location, 602, zl) *
      IntArray::seg(available, 0, reset, za) * IntArray::undef_seg(available, reset, 301) *
      IntArray::full(next_occurrence, 2000000, no0) * IntArray::full(next_color, 602, nc0) *
      IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) *
      IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
      IntArray2::full(operations, 3000000, 3, log0) * undef_data_at(&spare, int) * undef_data_at(&first, int) *
      undef_data_at(&operation_count, int)
    */
    for (int reset = 0; reset < 301; reset = reset + 1) available[reset] = 0;
    /*@ Inv Assert exists zs zl za nc,
      Zlength(zs) == 301 &&
      Zlength(zl) == 602 &&
      Zlength(za) == 301 &&
      Zlength(nc) == 602 &&
      Zlength(no0) == 2000000 &&
      Zlength(deck) == m &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && 1 <= color && color <= k + 1 &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, zs, 0) == 0) &&
      (forall (q: Z), (0 <= q && q < 602) => Znth(q, zl, 0) == 0) &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, za, 0) == 0) &&
      (forall (q: Z), (1 <= q && q < color) => Znth(q, nc, 0) == m) &&
      IntArray::full(size, 301, zs) * IntArray::full(location, 602, zl) *
      IntArray::full(available, 301, za) * IntArray::full(next_color, 602, nc) *
      IntArray::full(next_occurrence, 2000000, no0) *
      IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) *
      IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
      IntArray2::full(operations, 3000000, 3, log0) * undef_data_at(&spare, int) * undef_data_at(&first, int) *
      undef_data_at(&operation_count, int)
    */
    for (int color = 1; color <= k; color = color + 1) next_color[color] = m;
    /*@ Inv Assert exists zs zl za nc no,
      Zlength(zs) == 301 &&
      Zlength(zl) == 602 &&
      Zlength(za) == 301 &&
      Zlength(nc) == 602 &&
      Zlength(no) == 2000000 &&
      Zlength(deck) == m &&
      Zlength(pv0) == 301 &&
      Zlength(nx0) == 301 &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && -1 <= i && i < m &&
      (0 <= i => (1 <= deck[i] && deck[i] <= k)) &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, zs, 0) == 0) &&
      (forall (q: Z), (0 <= q && q < 602) => Znth(q, zl, 0) == 0) &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, za, 0) == 0) && MeowNextTable(deck, i + 1, k, nc) &&
      (forall (q: Z), (i < q && q < m) =>
        MeowNextAt(deck, q + 1, Znth(q, deck, 0), Znth(q, no, 0))) &&
      IntArray::full(size, 301, zs) * IntArray::full(location, 602, zl) *
      IntArray::full(available, 301, za) * IntArray::full(next_color, 602, nc) *
      IntArray::full(next_occurrence, 2000000, no) *
      IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) *
      IntArray::full(previous, 301, pv0) * IntArray::full(following, 301, nx0) *
      IntArray2::full(operations, 3000000, 3, log0) * undef_data_at(&spare, int) * undef_data_at(&first, int) *
      undef_data_at(&operation_count, int)
    */
    for (int i = m - 1; i >= 0; i = i - 1) {
        next_occurrence[i] = next_color[cards[i]];
        next_color[cards[i]] = i;
    }
    spare = n;
    first = 0;
    operation_count = 0;
    /*@ Inv Assert exists zs zl av pv nx h nc no,
      Zlength(zs) == 301 &&
      Zlength(zl) == 602 &&
      Zlength(av) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      Zlength(deck) == m &&
      Zlength(nc) == 602 &&
      Zlength(no) == 2000000 &&
      MeowRows(tb0, 301, 3) &&
      MeowRows(log0, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && 1 <= stack && stack <= n + 1 &&
      (forall (q: Z), (0 <= q && q < 301) => Znth(q, zs, 0) == 0) && (forall (q: Z), (0 <= q && q < 602) => Znth(q, zl, 0) == 0) &&
      MeowNextTable(deck, 0, k, nc) && (forall (q: Z), (0 <= q && q < m) =>
        MeowNextAt(deck, q + 1, Znth(q, deck, 0), Znth(q, no, 0))) &&
      MeowAvailable(300, pv, nx, av, h) &&
      (forall (q: Z), (n < q && q <= 300) => av[q] == 0) &&
      (forall (q: Z), (1 <= q && q <= n) =>
        ((q < stack && q != n => Znth(q, av, 0) == 1) &&
         (stack <= q || q == n => Znth(q, av, 0) == 0))) &&
      IntArray::full(size, 301, zs) * IntArray::full(location, 602, zl) *
      IntArray::full(available, 301, av) * IntArray::full(previous, 301, pv) *
      IntArray::full(following, 301, nx) * IntArray::full(cards, m, deck) *
      IntArray2::full(stacks, 301, 3, tb0) * IntArray2::full(operations, 3000000, 3, log0) *
      IntArray::full(next_color, 602, nc) * IntArray::full(next_occurrence, 2000000, no) *
      data_at(&spare, int, n) * data_at(&first, int, h) * data_at(&operation_count, int, 0)
    */
    for (int stack = 1; stack <= n; stack = stack + 1) refresh(stack);
    /*@ Inv Assert exists sz lc av pv nx tb log nc no sp h cnt,
      Zlength(deck) == m &&
      Zlength(nc) == 602 &&
      Zlength(no) == 2000000 &&
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(av) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) &&
      1 <= sp && sp <= n && 0 <= h && h <= n && 0 <= i && i <= m &&
      (i < m => (1 <= deck[i] && deck[i] <= k &&
        0 <= lc[deck[i]] && lc[deck[i]] <= n &&
        (lc[deck[i]] != 0 =>
          (1 <= sz[lc[deck[i]]] && sz[lc[deck[i]]] <= 3 &&
           0 <= sz[lc[deck[i]]] - 1 && sz[lc[deck[i]]] - 1 < 3)))) &&
      i <= cnt && cnt <= 2 * i && cnt <= 3000000 && cnt <= Zlength(log) &&
      2 * cnt + sum(sublist(1, n + 1, sz)) <= 3 * i &&
      MeowLocations(n, k, tb, sz, lc) && MeowPackages(n, tb, sz, sp, nc) &&
      MeowAvailable(300, pv, nx, av, h) &&
      (forall (q: Z), (n < q && q <= 300) => av[q] == 0) &&
      (forall (q: Z), (1 <= q && q <= n) => Znth(q, av, 0) == MeowWanted(q, sp, sz)) &&
      MeowTrace(deck, n, sublist(0, cnt, log), i, MeowBoard(tb, sz, n)) &&
      MeowNextTable(deck, i, k, nc) && (forall (q: Z), (0 <= q && q < m) =>
        MeowNextAt(deck, q + 1, Znth(q, deck, 0), Znth(q, no, 0))) &&
      IntArray::full(cards, m, deck) * IntArray::full(next_color, 602, nc) *
      IntArray::full(next_occurrence, 2000000, no) * IntArray::full(size, 301, sz) *
      IntArray::full(location, 602, lc) * IntArray::full(available, 301, av) *
      IntArray::full(previous, 301, pv) * IntArray::full(following, 301, nx) *
      IntArray2::full(stacks, 301, 3, tb) * IntArray2::full(operations, 3000000, 3, log) *
      data_at(&spare, int, sp) * data_at(&first, int, h) * data_at(&operation_count, int, cnt)
    */
    for (int i = 0; i < m; i = i + 1) {
        int color = cards[i], stack = location[color];
        next_color[color] = next_occurrence[i];
        if (stack) {
            if (stacks[stack][size[stack] - 1] == color) record_push(stack, color);
            else remove_bottom(stack, color);
        } else if (first) {
            record_push(first, color);
        } else {
            int event = i + 1;
            /*@ Inv Assert exists sz lc av pv nx tb log nc no sp h cnt,
      Zlength(deck) == m &&
      Zlength(nc) == 602 &&
      Zlength(no) == 2000000 &&
      Zlength(sz) == 301 &&
      Zlength(lc) == 602 &&
      Zlength(av) == 301 &&
      Zlength(pv) == 301 &&
      Zlength(nx) == 301 &&
      MeowRows(tb, 301, 3) &&
      MeowRows(log, 3000000, 3) &&
      n == n@pre && m == m@pre && k == k@pre && cards == cards@pre &&
      1 <= n && n <= 300 && 1 <= m && m <= 2000000 &&
      1 <= k && k <= 2 * n - 1 &&
      (forall (q: Z), (0 <= q && q < m) =>
        (1 <= Znth(q, deck, 0) && Znth(q, deck, 0) <= k)) &&
      MeowEvenCards(deck) && i < m &&
      1 <= sp && sp <= n && 0 <= h && h <= n && 0 <= i && i <= m &&
      (i < m => (1 <= deck[i] && deck[i] <= k &&
        0 <= lc[deck[i]] && lc[deck[i]] <= n &&
        (lc[deck[i]] != 0 =>
          (1 <= sz[lc[deck[i]]] && sz[lc[deck[i]]] <= 3 &&
           0 <= sz[lc[deck[i]]] - 1 && sz[lc[deck[i]]] - 1 < 3)))) &&
      i <= cnt && cnt <= 2 * i && cnt <= 3000000 && cnt <= Zlength(log) &&
      2 * cnt + sum(sublist(1, n + 1, sz)) <= 3 * i &&
      MeowLocations(n, k, tb, sz, lc) && MeowPackages(n, tb, sz, sp, nc) &&
      MeowAvailable(300, pv, nx, av, h) &&
      (forall (q: Z), (n < q && q <= 300) => av[q] == 0) &&
      (forall (q: Z), (1 <= q && q <= n) => Znth(q, av, 0) == MeowWanted(q, sp, sz)) &&
      MeowTrace(deck, n, sublist(0, cnt, log), i, MeowBoard(tb, sz, n)) && MeowNextTable(deck, i + 1, k, nc) && (forall (q: Z), (0 <= q && q < m) =>
        MeowNextAt(deck, q + 1, Znth(q, deck, 0), Znth(q, no, 0))) &&
      color == Znth(i, deck, 0) && 1 <= color && color <= k &&
      stack == 0 && Znth(color, lc, 0) == 0 && h == 0 &&
      Znth(sp, sz, 0) == 0 &&
      (forall (q: Z), (1 <= q && q <= n && q != sp) => Znth(q, sz, 0) == 2) &&
      i + 1 <= event && event <= Znth(color, nc, 0) && event < m &&
      1 <= deck[event] && deck[event] <= k &&
      0 <= lc[deck[event]] && lc[deck[event]] <= n &&
      (lc[deck[event]] != 0 =>
        (1 <= Znth(1, tb[lc[deck[event]]], 0) &&
         Znth(1, tb[lc[deck[event]]], 0) <= k)) &&
      (forall (q: Z), (i + 1 <= q && q < event) =>
        (Znth(q, deck, 0) != color &&
         (Znth(Znth(q, deck, 0), lc, 0) == 0 ||
          Znth(0, Znth(Znth(Znth(q, deck, 0), lc, 0), tb, nil), 0) != Znth(q, deck, 0)))) &&
      IntArray::full(cards, m, deck) * IntArray::full(next_color, 602, nc) *
      IntArray::full(next_occurrence, 2000000, no) * IntArray::full(size, 301, sz) *
      IntArray::full(location, 602, lc) * IntArray::full(available, 301, av) *
      IntArray::full(previous, 301, pv) * IntArray::full(following, 301, nx) *
      IntArray2::full(stacks, 301, 3, tb) * IntArray2::full(operations, 3000000, 3, log) *
      data_at(&spare, int, sp) * data_at(&first, int, h) * data_at(&operation_count, int, cnt)
            */
            while (cards[event] != color) {
                int other = location[cards[event]];
                if (other && stacks[other][0] == cards[event]) break;
                event = event + 1;
            }
            if (cards[event] == color) {
                record_push(spare, color);
            } else {
                stack = location[cards[event]];
                int top = stacks[stack][1];
                if (event < next_color[top]) record_push(stack, color);
                else {
                    int old_spare = spare;
                    record_push(old_spare, color);
                    spare = stack;
                    refresh(old_spare);
                    refresh(spare);
                }
            }
        }
    }
    return operation_count;
}
