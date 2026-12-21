/*@ Extern
      (CardFrequency : list Z -> Z -> Z)
      (CardsAdmissible : list Z -> Z -> Prop)
      (TurtleCellShape : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtleInstance : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtleLayout : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtleCoordinates : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtlePredecessorsBounded : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtleOptimal : list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtleTablePrefix : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Prop)
      (TurtlePredecessorMaximum : list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
 */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1541.turtle_lib */

void count_cards(int *cards, int m, int *counts)
/*@ With (cards_l : list Z)
    Require
      1 <= m && m <= 120 &&
      CardsAdmissible(cards_l, m) &&
      IntArray::full(cards, m, cards_l) * IntArray::undef_full(counts, 4)
    Ensure exists counts_l,
      (forall (k : Z), 1 <= k && k <= 4 =>
        Znth(k - 1, counts_l, 0) == CardFrequency(cards_l, k)) &&
      IntArray::full(cards, m, cards_l) * IntArray::full(counts, 4, counts_l)
 */
{
    int kind = 0;
    /*@ Inv Assert exists counts_l,
      cards == cards@pre && m == m@pre && counts == counts@pre &&
      1 <= m && m <= 120 &&
      CardsAdmissible(cards_l, m) &&
      0 <= kind && kind <= 4 &&
      (forall (i : Z), 0 <= i && i < kind => Znth(i, counts_l, 0) == 0) &&
      IntArray::full(cards, m, cards_l) *
      IntArray::seg(counts, 0, kind, counts_l) * IntArray::undef_seg(counts, kind, 4)
      by array_length */
    while (kind < 4) {
        counts[kind] = 0;
        kind = kind + 1;
    }
    int card = 0;
    /*@ Inv Assert exists counts_l,
      cards == cards@pre && m == m@pre && counts == counts@pre &&
      1 <= m && m <= 120 &&
      CardsAdmissible(cards_l, m) &&
      kind == 4 &&
      Zlength(cards_l) == m &&
      0 <= card && card <= m &&
      (forall (k : Z), 1 <= k && k <= 4 =>
        Znth(k - 1, counts_l, 0) == CardFrequency(sublist(0, card, cards_l), k) &&
        0 <= Znth(k - 1, counts_l, 0) &&
        Znth(k - 1, counts_l, 0) <= CardFrequency(cards_l, k)) &&
      IntArray::full(cards, m, cards_l) * IntArray::full(counts, 4, counts_l)
      by array_length */
    while (card < m) {
        int value = cards[card];
        /*@ Assert exists counts_l,
          cards == cards@pre && m == m@pre && counts == counts@pre &&
          1 <= m && m <= 120 &&
          CardsAdmissible(cards_l, m) &&
          kind == 4 &&
          Zlength(cards_l) == m &&
          0 <= card && card < m &&
          value == Znth(card, cards_l, 0) && 1 <= value && value <= 4 &&
          (forall (k : Z), 1 <= k && k <= 4 =>
            Znth(k - 1, counts_l, 0) == CardFrequency(sublist(0, card, cards_l), k) &&
            0 <= Znth(k - 1, counts_l, 0) &&
            Znth(k - 1, counts_l, 0) <= CardFrequency(cards_l, k)) &&
          IntArray::full(cards, m, cards_l) * IntArray::full(counts, 4, counts_l)
          by array_length */
        counts[value - 1] = counts[value - 1] + 1;
        card = card + 1;
    }
}

int turtle_predecessor(int *table, int total, int index, int stride, int count)
/*@ With (values : list Z)
    Require
      1 <= total && total <= 2825761 && 0 <= index && index < total &&
      1 <= stride && stride <= 68921 && 0 <= count && count <= 40 &&
      (0 < count => 0 <= index-stride && index-stride < index) &&
      IntArray::full(table, total, values)
    Ensure
      (0 < count => __return == Znth(index-stride, values, 0)) &&
      (count == 0 => __return == 0) &&
      IntArray::full(table, total, values)
 */
{
    if (count > 0) {
        return table[index-stride] /*@ by array_length */;
    }
    return 0;
}

int turtle_cell(int *table, int total, int index,
               int stride1, int stride2, int stride3,
               int a, int b, int c, int d, int score)
/*@ With (values : list Z)
    Require
      1 <= total && total <= 2825761 && 0 <= index && index < total &&
      TurtleCellShape(stride1, stride2, stride3, a, b, c, d) &&
      index == a*stride1+b*stride2+c*stride3+d &&
      0 <= score && score <= 100 &&
      TurtlePredecessorsBounded(values, index, stride1, stride2, stride3, a, b, c, d) &&
      IntArray::full(table, total, values)
    Ensure exists best,
      TurtlePredecessorMaximum(values, stride1, stride2, stride3, a, b, c, d, 4, best) &&
      __return == best+score && 0 <= __return && __return <= 100*(a+b+c+d+1) &&
      IntArray::full(table, total, values)
 */
{
    int best = 0;
    int candidate = turtle_predecessor(table, total, index, stride1, a);
    if (candidate > best) {
        best = candidate;
    }
    candidate = turtle_predecessor(table, total, index, stride2, b);
    if (candidate > best) {
        best = candidate;
    }
    candidate = turtle_predecessor(table, total, index, stride3, c);
    if (candidate > best) {
        best = candidate;
    }
    candidate = turtle_predecessor(table, total, index, 1, d);
    if (candidate > best) {
        best = candidate;
    }
    return best+score;
}

int turtle_chess(int *board, int n, int c1, int c2, int c3, int c4, int *table)
/*@ With (board_l : list Z)
    Require
      TurtleInstance(board_l, n, c1, c2, c3, c4) &&
      IntArray::full(board, n, board_l) *
      IntArray::undef_full(table, (c1+1)*((c2+1)*((c3+1)*(c4+1))))
    Ensure exists values,
      TurtleOptimal(board_l, c1, c2, c3, c4, __return) &&
      IntArray::full(board, n, board_l) *
      IntArray::full(table, (c1+1)*((c2+1)*((c3+1)*(c4+1))), values)
 */
{
    int stride3 = c4 + 1;
    int stride2 = (c3 + 1) * stride3;
    int stride1 = (c2 + 1) * stride2;
    int total = (c1 + 1) * stride1;
    int index = 0;
    /*@ Inv Assert exists values,
      board == board@pre && n == n@pre && table == table@pre &&
      c1 == c1@pre && c2 == c2@pre && c3 == c3@pre && c4 == c4@pre &&
      TurtleInstance(board_l, n, c1, c2, c3, c4) &&
      TurtleLayout(c1, c2, c3, c4, stride1, stride2, stride3, total) &&
      1 <= total && total <= 2825761 &&
      0 <= index && index <= total &&
      IntArray::full(board, n, board_l) *
      IntArray::seg(table, 0, index, values) * IntArray::undef_seg(table, index, total)
      by array_length */
    while (index < total) {
        table[index] = 0;
        index = index + 1;
    }
    index = 0;
    /*@ Inv Assert exists values,
      board == board@pre && n == n@pre && table == table@pre &&
      c1 == c1@pre && c2 == c2@pre && c3 == c3@pre && c4 == c4@pre &&
      TurtleInstance(board_l, n, c1, c2, c3, c4) &&
      TurtleLayout(c1, c2, c3, c4, stride1, stride2, stride3, total) &&
      1 <= total && total <= 2825761 &&
      0 <= index && index <= total &&
      TurtleTablePrefix(board_l, values, c1, c2, c3, c4, index) &&
      IntArray::full(board, n, board_l) *
      IntArray::full(table, total, values)
      by array_length */
    while (index < total) {
        int a = index / stride1;
        int b = (index / stride2) % (c2 + 1);
        int c = (index / stride3) % (c3 + 1);
        int d = index % stride3;
        /*@ Assert exists values,
          board == board@pre && n == n@pre && table == table@pre &&
          c1 == c1@pre && c2 == c2@pre && c3 == c3@pre && c4 == c4@pre &&
          TurtleInstance(board_l, n, c1, c2, c3, c4) &&
          TurtleLayout(c1, c2, c3, c4, stride1, stride2, stride3, total) &&
          1 <= total && total <= 2825761 &&
          0 <= index && index < total &&
          TurtleCoordinates(n, c1, c2, c3, c4, stride1, stride2, stride3, index, a, b, c, d) &&
          0 <= a+2*b+3*c+4*d && a+2*b+3*c+4*d < n &&
          TurtlePredecessorsBounded(values, index, stride1, stride2, stride3, a, b, c, d) &&
          TurtleTablePrefix(board_l, values, c1, c2, c3, c4, index) &&
          IntArray::full(board, n, board_l) *
          IntArray::full(table, total, values)
          by array_length */
        int position = a + 2*b + 3*c + 4*d;
        int score = board[position];
        int value = turtle_cell(table, total, index, stride1, stride2, stride3, a, b, c, d, score);
        table[index] = value;
        index = index + 1;
    }
    return table[total - 1] /*@ by array_length */;
}
