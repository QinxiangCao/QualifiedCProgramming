/*@ Extern
    (decimal_value : list Z -> Z)
    (DecimalRep : Z -> list Z -> Z -> Prop)
    (MinisterPermutation : list Z -> list Z -> list Z -> list Z -> Prop)
    (MinisterHandsBounded : Z -> list Z -> list Z -> Prop)
    (hand_products : list Z -> list Z -> list Z)
    (left_product : list Z -> Z -> Z)
    (RewardMaximum : Z -> list Z -> list Z -> Z -> Z -> Prop)
    (KingsGameSpec : Z -> list Z -> list Z -> Z -> Prop)
    (increasing : list Z -> Prop)
    (Z::pow : Z -> Z -> Z)
    (Z::max : Z -> Z -> Z)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1080.kings_game_lib */

void sort_ministers(int n, int *left, int *right)
/*@ With (left0 : list Z) (right0 : list Z)
    Require 1 <= n && n <= 1000 &&
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterHandsBounded(n, left0, right0) &&
      IntArray::full(left, n, left0) * IntArray::full(right, n, right0)
    Ensure exists l r,
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterPermutation(left0, right0, l, r) && increasing(hand_products(l, r)) &&
      MinisterHandsBounded(n, l, r) &&
      IntArray::full(left, n, l) * IntArray::full(right, n, r)
*/
{
    int i = 0;
    /*@ Inv Assert exists l r,
      n == n@pre && left == left@pre && right == right@pre &&
      1 <= n && n <= 1000 && 0 <= i && i <= n &&
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterPermutation(left0, right0, l, r) &&
      increasing(sublist(0, i, hand_products(l, r))) &&
      (forall k h, 0 <= k && k < i && i <= h && h < n =>
        Znth(k, l, 0) * Znth(k, r, 0) <= Znth(h, l, 0) * Znth(h, r, 0)) &&
      MinisterHandsBounded(n, l, r) &&
      IntArray::full(left, n, l) * IntArray::full(right, n, r)
    */
    while (i < n) {
        int pick = i;
        int j = i + 1;
        /*@ Inv Assert exists l r,
          n == n@pre && left == left@pre && right == right@pre &&
          1 <= n && n <= 1000 && 0 <= i && i < n &&
          i + 1 <= j && j <= n && i <= pick && pick < j &&
          Zlength(left0) == n && Zlength(right0) == n &&
          MinisterPermutation(left0, right0, l, r) &&
          increasing(sublist(0, i, hand_products(l, r))) &&
          (forall k h, 0 <= k && k < i && i <= h && h < n =>
            Znth(k, l, 0) * Znth(k, r, 0) <= Znth(h, l, 0) * Znth(h, r, 0)) &&
          (forall k, i <= k && k < j =>
            Znth(pick, l, 0) * Znth(pick, r, 0) <= Znth(k, l, 0) * Znth(k, r, 0)) &&
          MinisterHandsBounded(n, l, r) &&
          IntArray::full(left, n, l) * IntArray::full(right, n, r)
        */
        while (j < n) {
            if (left[j] * right[j] < left[pick] * right[pick]) {
                pick = j;
            }
            j = j + 1;
        }
        int a = left[i];
        int b = right[i];
        left[i] = left[pick];
        right[i] = right[pick];
        left[pick] = a;
        right[pick] = b;
        i = i + 1;
    }
}

void big_multiply(int digits, int *value, int factor)
/*@ With (input : list Z)
    Require 1 <= digits && digits <= 4004 && 1 <= factor && factor <= 9999 &&
      DecimalRep(digits, input, decimal_value(input)) && decimal_value(input) * factor < Z::pow(10, digits) &&
      IntArray::full(value, digits, input)
    Ensure exists output,
      DecimalRep(digits, input, decimal_value(input)) &&
      DecimalRep(digits, output, decimal_value(input) * factor) && IntArray::full(value, digits, output)
*/
{
    int i = 0;
    int carry = 0;
    /*@ Inv Assert exists output v,
      digits == digits@pre && value == value@pre && factor == factor@pre &&
      1 <= digits && digits <= 4004 && 1 <= factor && factor <= 9999 &&
      0 <= i && i <= digits && 0 <= carry && carry < factor &&
      DecimalRep(digits, input, decimal_value(input)) && decimal_value(input) * factor < Z::pow(10, digits) &&
      DecimalRep(digits, output, v) &&
      sublist(i, digits, output) == sublist(i, digits, input) &&
      decimal_value(sublist(0, i, output)) + Z::pow(10, i) * carry ==
        factor * decimal_value(sublist(0, i, input)) &&
      IntArray::full(value, digits, output)
    */
    while (i < digits) {
        int current = value[i] * factor + carry;
        value[i] = current % 10;
        carry = current / 10;
        i = i + 1;
    }
}

void big_divide(int digits, int *value, int divisor, int *quotient)
/*@ With (input : list Z) (oldq : list Z)
    Require 1 <= digits && digits <= 4004 && 1 <= divisor && divisor <= 9999 &&
      DecimalRep(digits, input, decimal_value(input)) &&
      IntArray::full(value, digits, input) * IntArray::full(quotient, digits, oldq)
    Ensure exists output,
      DecimalRep(digits, input, decimal_value(input)) &&
      DecimalRep(digits, output, decimal_value(input) / divisor) &&
      IntArray::full(value, digits, input) * IntArray::full(quotient, digits, output)
*/
{
    int i = digits - 1;
    int remainder = 0;
    /*@ Inv Assert exists high q,
      digits == digits@pre && value == value@pre && divisor == divisor@pre && quotient == quotient@pre &&
      1 <= digits && digits <= 4004 && 1 <= divisor && divisor <= 9999 &&
      -1 <= i && i < digits && 0 <= remainder && remainder < divisor &&
      DecimalRep(digits, input, decimal_value(input)) && DecimalRep(digits - i - 1, high, q) &&
      decimal_value(sublist(i + 1, digits, input)) == divisor * q + remainder &&
      IntArray::full(value, digits, input) *
      IntArray::seg(quotient, 0, i + 1, sublist(0, i + 1, oldq)) *
      IntArray::seg(quotient, i + 1, digits, high)
    */
    while (i >= 0) {
        int current = remainder * 10 + value[i];
        quotient[i] = current / divisor;
        remainder = current % divisor;
        i = i - 1;
    }
}

void big_update_max(int digits, int *candidate, int *best)
/*@ With (c : list Z) (b : list Z)
    Require 1 <= digits && digits <= 4004 &&
      DecimalRep(digits, c, decimal_value(c)) && DecimalRep(digits, b, decimal_value(b)) &&
      IntArray::full(candidate, digits, c) * IntArray::full(best, digits, b)
    Ensure exists output,
      DecimalRep(digits, c, decimal_value(c)) && DecimalRep(digits, b, decimal_value(b)) &&
      DecimalRep(digits, output, Z::max(decimal_value(c), decimal_value(b))) &&
      IntArray::full(candidate, digits, c) * IntArray::full(best, digits, output)
*/
{
    int i = digits - 1;
    /*@ Inv Assert
      digits == digits@pre && candidate == candidate@pre && best == best@pre &&
      1 <= digits && digits <= 4004 && -1 <= i && i < digits &&
      DecimalRep(digits, c, decimal_value(c)) && DecimalRep(digits, b, decimal_value(b)) &&
      sublist(i + 1, digits, c) == sublist(i + 1, digits, b) &&
      IntArray::full(candidate, digits, c) * IntArray::full(best, digits, b)
    */
    while (i >= 0 && candidate[i] == best[i]) {
        i = i - 1;
    }
    if (i >= 0) {
        if (candidate[i] > best[i]) {
            int j = 0;
            /*@ Inv Assert
              digits == digits@pre && candidate == candidate@pre && best == best@pre &&
              1 <= digits && digits <= 4004 && 0 <= i && i < digits &&
              0 <= j && j <= digits &&
              DecimalRep(digits, c, decimal_value(c)) && DecimalRep(digits, b, decimal_value(b)) &&
              sublist(i + 1, digits, c) == sublist(i + 1, digits, b) &&
              Znth(i, c, 0) > Znth(i, b, 0) &&
              IntArray::full(candidate, digits, c) *
              IntArray::full(best, digits, app(sublist(0, j, c), sublist(j, digits, b)))
            */
            while (j < digits) {
                best[j] = candidate[j];
                j = j + 1;
            }
        }
    }
}

void kings_game(int n, int king, int *left, int *right,
                int *product, int *quotient, int *best)
/*@ With (left0 : list Z) (right0 : list Z)
    Require 1 <= n && n <= 1000 && 1 <= king && king <= 9999 &&
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterHandsBounded(n, left0, right0) &&
      IntArray::full(left, n, left0) * IntArray::full(right, n, right0) *
      IntArray::undef_full(product, 4 * (n + 1)) *
      IntArray::undef_full(quotient, 4 * (n + 1)) * IntArray::undef_full(best, 4 * (n + 1))
    Ensure exists l r p q b answer,
      Zlength(left0) == n && Zlength(right0) == n &&
      KingsGameSpec(king, left0, right0, answer) && DecimalRep(4 * (n + 1), b, answer) &&
      IntArray::full(left, n, l) * IntArray::full(right, n, r) *
      IntArray::full(product, 4 * (n + 1), p) *
      IntArray::full(quotient, 4 * (n + 1), q) * IntArray::full(best, 4 * (n + 1), b)
*/
{
    int digits = 4 * (n + 1);
    sort_ministers(n, left, right);
    int i = 0;
    /*@ Inv Assert exists l r p q b,
      n == n@pre && king == king@pre && left == left@pre && right == right@pre &&
      product == product@pre && quotient == quotient@pre && best == best@pre &&
      1 <= n && n <= 1000 && 1 <= king && king <= 9999 &&
      digits == 4 * (n + 1) && 0 <= i && i <= digits &&
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterPermutation(left0, right0, l, r) && increasing(hand_products(l, r)) &&
      MinisterHandsBounded(n, l, r) &&
      DecimalRep(i, p, 0) && DecimalRep(i, q, 0) && DecimalRep(i, b, 0) &&
      IntArray::full(left, n, l) * IntArray::full(right, n, r) *
      IntArray::seg(product, 0, i, p) * IntArray::undef_seg(product, i, digits) *
      IntArray::seg(quotient, 0, i, q) * IntArray::undef_seg(quotient, i, digits) *
      IntArray::seg(best, 0, i, b) * IntArray::undef_seg(best, i, digits)
    */
    while (i < digits) {
        product[i] = 0;
        quotient[i] = 0;
        best[i] = 0;
        i = i + 1;
    }
    product[0] = king % 10;
    product[1] = (king / 10) % 10;
    product[2] = (king / 100) % 10;
    product[3] = king / 1000;
    i = 0;
    /*@ Inv Assert exists l r p q b answer,
      n == n@pre && king == king@pre && left == left@pre && right == right@pre &&
      product == product@pre && quotient == quotient@pre && best == best@pre &&
      1 <= n && n <= 1000 && 1 <= king && king <= 9999 &&
      digits == 4 * (n + 1) && 0 <= i && i <= n &&
      Zlength(left0) == n && Zlength(right0) == n &&
      MinisterPermutation(left0, right0, l, r) && increasing(hand_products(l, r)) &&
      MinisterHandsBounded(n, l, r) &&
      DecimalRep(digits, p, king * left_product(l, i)) &&
      king * left_product(l, i) < Z::pow(10, 4 * (i + 1)) &&
      DecimalRep(digits, b, answer) && RewardMaximum(king, l, r, i, answer) &&
      IntArray::full(left, n, l) * IntArray::full(right, n, r) *
      IntArray::full(product, digits, p) * IntArray::full(quotient, digits, q) *
      IntArray::full(best, digits, b)
    */
    while (i < n) {
        int a = left[i];
        int b = right[i];
        big_divide(digits, product, b, quotient);
        big_update_max(digits, quotient, best);
        big_multiply(digits, product, a);
        i = i + 1;
    }
}
