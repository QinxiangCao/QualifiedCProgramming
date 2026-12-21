#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1066.P1066_lib */
/*@ Extern
  (Zlength : {A} -> list A -> Z)
  (sublist : {A} -> Z -> Z -> list A -> list A)
  (Forall : {A} -> (A -> Prop) -> list A -> Prop)
  (Z::le : Z -> Z -> Prop)
  (Z::ge : Z -> Z -> Prop)
  (Z::pow : Z -> Z -> Z)
  (P1066LimbValue : list Z -> Z)
  (P1066Count : Z -> Z -> Z)
  (P1066BinomialPrefix : Z -> Z -> list (list Z) -> Prop)
  (P1066FullLengths : Z -> Z -> Z)
  (LucasBinomialCoefficient : Z -> Z -> Z)
 */
static void build_binomial_row(int available, int limit, int choose[512][27])
/*@ With (start : list (list Z))
    Require 0 <= available && available <= 511 && 0 <= limit && limit <= 511 && IntArray2::full(choose, 512, 27, start)
    Ensure exists (rows : list (list Z)), P1066BinomialPrefix(available, limit, rows) && IntArray2::full(choose, 512, 27, rows)
 */
{
    /*@ Inv Assert
    exists (rows : list (list Z)), available == available@pre && limit == limit@pre && choose == choose@pre &&
    0 <= available && available <= 511 && 0 <= limit && limit <= 511 &&
    0 <= limb && limb <= 27 &&
    Forall(Z::ge(0), sublist(0, limb, rows[0])) &&
    Forall(Z::le(0), sublist(0, limb, rows[0])) && IntArray2::full(choose, 512, 27, rows)
 */
    for (int limb = 0; limb < 27; ++limb) {
        choose[0][limb] = 0;
    }
    choose[0][0] = 1;
    /*@ Inv Assert
    exists (rows : list (list Z)), available == available@pre && limit == limit@pre && choose == choose@pre &&
    0 <= available && available <= 511 && 0 <= limit && limit <= 511 &&
    1 <= length && length <= limit + 1 &&
    P1066BinomialPrefix(available, length - 1, rows) && IntArray2::full(choose, 512, 27, rows)
 */
    for (int length = 1; length <= limit; ++length) {
        int factor = available - length + 1;
        if (factor < 0) {
            factor = 0;
        }
        int carry = 0;
        /*@ Inv Assert
    exists (rows : list (list Z)), available == available@pre && limit == limit@pre && choose == choose@pre &&
    0 <= available && available <= 511 && 0 <= limit && limit <= 511 && 1 <= length && length <= limit && P1066BinomialPrefix(available, length - 1, rows) &&
    0 <= factor && factor <= 511 &&
    ((available < length && factor == 0) ||
     (available >= length && factor == available - length + 1)) && 0 <= limb && limb <= 27 && 0 <= carry && carry <= 511 &&
    Forall(Z::le(0), rows[length - 1]) && Forall(Z::ge(999999), rows[length - 1]) &&
    Forall(Z::le(0), sublist(0, limb, rows[length])) && Forall(Z::ge(999999), sublist(0, limb, rows[length])) &&
    P1066LimbValue(sublist(0, limb, rows[length])) + Z::pow(1000000, limb) * carry ==
      P1066LimbValue(sublist(0, limb, rows[length - 1])) * factor &&
    IntArray2::full(choose, 512, 27, rows)
 */
        for (int limb = 0; limb < 27; ++limb) {
            int product = choose[length - 1][limb] * factor + carry;
            choose[length][limb] = product % 1000000;
            carry = product / 1000000;
        }
        int remainder = 0;
        /*@ Inv Assert
    exists (rows : list (list Z)) (product : list Z), available == available@pre && limit == limit@pre && choose == choose@pre &&
    0 <= available && available <= 511 && 0 <= limit && limit <= 511 && 1 <= length && length <= limit && P1066BinomialPrefix(available, length - 1, rows) &&
    0 <= factor && factor <= 511 &&
    ((available < length && factor == 0) ||
     (available >= length && factor == available - length + 1)) && carry == 0 && -1 <= limb && limb <= 26 && 0 <= remainder && remainder < length &&
    Forall(Z::le(0), rows[length]) && Forall(Z::ge(999999), rows[length]) &&
    Zlength(product) == 27 &&
    sublist(0, limb + 1, rows[length]) == sublist(0, limb + 1, product) &&
    P1066LimbValue(sublist(limb + 1, 27, rows[length])) * length + remainder == P1066LimbValue(sublist(limb + 1, 27, product)) &&
    P1066LimbValue(product) == length * LucasBinomialCoefficient(available, length) &&
    IntArray2::full(choose, 512, 27, rows)
 */
        for (int limb = 26; limb >= 0; --limb) {
            int dividend = remainder * 1000000 + choose[length][limb];
            choose[length][limb] = dividend / length;
            remainder = dividend % length;
        }
    }
}

static void add_binomial(int answer[27], const int choose[512][27], int length)
/*@ With (input : list Z) (rows : list (list Z))
    Require 0 <= length && length < 512 &&
    Forall(Z::le(0), input) && Forall(Z::ge(999999), input) && Forall(Z::le(0), rows[length]) && Forall(Z::ge(999999), rows[length]) &&
    0 <= P1066LimbValue(input) + P1066LimbValue(rows[length]) &&
    P1066LimbValue(input) + P1066LimbValue(rows[length]) < Z::pow(1000000, 27) &&
    IntArray::full(answer, 27, input) * IntArray2::full(choose, 512, 27, rows)
    Ensure exists (result : list Z),
    Forall(Z::le(0), result) && Forall(Z::ge(999999), result) &&
    P1066LimbValue(result) == P1066LimbValue(input) + P1066LimbValue(rows[length]) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows)
 */
{
    int carry = 0;
    /*@ Inv Assert
    exists (result : list Z),
    answer == answer@pre && choose == choose@pre && length == length@pre &&
    0 <= length && length < 512 && 0 <= limb && limb <= 27 &&
    0 <= carry && carry <= 1 &&
    Forall(Z::le(0), input) && Forall(Z::ge(999999), input) && Forall(Z::le(0), rows[length]) && Forall(Z::ge(999999), rows[length]) &&
    Forall(Z::le(0), sublist(0, limb, result)) && Forall(Z::ge(999999), sublist(0, limb, result)) &&
    sublist(limb, 27, result) == sublist(limb, 27, input) &&
    0 <= P1066LimbValue(input) + P1066LimbValue(rows[length]) &&
    P1066LimbValue(input) + P1066LimbValue(rows[length]) < Z::pow(1000000, 27) &&
    P1066LimbValue(sublist(0, limb, result)) + Z::pow(1000000, limb) * carry ==
    P1066LimbValue(sublist(0, limb, input)) + P1066LimbValue(sublist(0, limb, rows[length])) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows)
 */
    for (int limb = 0; limb < 27; ++limb) {
        int sum = answer[limb] + choose[length][limb] + carry;
        answer[limb] = sum % 1000000;
        carry = sum / 1000000;
    }
}

static void subtract_binomial(int answer[27], const int choose[512][27], int length)
/*@ With (input : list Z) (rows : list (list Z))
    Require 0 <= length && length < 512 &&
    Forall(Z::le(0), input) && Forall(Z::ge(999999), input) && Forall(Z::le(0), rows[length]) && Forall(Z::ge(999999), rows[length]) &&
    0 <= P1066LimbValue(input) - P1066LimbValue(rows[length]) &&
    P1066LimbValue(input) - P1066LimbValue(rows[length]) < Z::pow(1000000, 27) &&
    IntArray::full(answer, 27, input) * IntArray2::full(choose, 512, 27, rows)
    Ensure exists (result : list Z),
    Forall(Z::le(0), result) && Forall(Z::ge(999999), result) &&
    P1066LimbValue(result) == P1066LimbValue(input) - P1066LimbValue(rows[length]) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows)
 */
{
    int borrow = 0;
    /*@ Inv Assert
    exists (result : list Z),
    answer == answer@pre && choose == choose@pre && length == length@pre &&
    0 <= length && length < 512 && 0 <= limb && limb <= 27 &&
    0 <= borrow && borrow <= 1 &&
    Forall(Z::le(0), input) && Forall(Z::ge(999999), input) && Forall(Z::le(0), rows[length]) && Forall(Z::ge(999999), rows[length]) &&
    Forall(Z::le(0), sublist(0, limb, result)) && Forall(Z::ge(999999), sublist(0, limb, result)) &&
    sublist(limb, 27, result) == sublist(limb, 27, input) &&
    0 <= P1066LimbValue(input) - P1066LimbValue(rows[length]) &&
    P1066LimbValue(input) - P1066LimbValue(rows[length]) < Z::pow(1000000, 27) &&
    P1066LimbValue(sublist(0, limb, result)) - Z::pow(1000000, limb) * borrow ==
    P1066LimbValue(sublist(0, limb, input)) - P1066LimbValue(sublist(0, limb, rows[length])) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows)
 */
    for (int limb = 0; limb < 27; ++limb) {
        int difference = answer[limb] - choose[length][limb] - borrow;
        borrow = 0;
        if (difference < 0) {
            difference += 1000000;
            borrow = 1;
        }
        answer[limb] = difference;
    }
}

void count_increasing_radix_numbers(int k, int w, int answer[27],
                                    int choose[512][27], int restricted[512][27])
/*@ With (output : list Z) (initial : list (list Z)) (extra : list (list Z))
    Require 1 <= k && k <= 9 && 1 <= w && w <= 30000 &&
    IntArray::full(answer, 27, output) * IntArray2::full(choose, 512, 27, initial) * IntArray2::full(restricted, 512, 27, extra)
    Ensure exists (result : list Z) (rows : list (list Z)) (rest : list (list Z)),
    Forall(Z::le(0), result) && Forall(Z::ge(999999), result) && P1066LimbValue(result) == P1066Count(k, w) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows) * IntArray2::full(restricted, 512, 27, rest)
 */
{
    int radix = 1;
    /*@ Inv Assert
    k == k@pre && w == w@pre && answer == answer@pre &&
    choose == choose@pre && restricted == restricted@pre &&
    1 <= k && k <= 9 && 1 <= w && w <= 30000 && 0 <= bit && bit <= k && 1 <= radix && radix <= 512 &&
    radix == Z::pow(2, bit) &&
    IntArray::full(answer, 27, output) * IntArray2::full(choose, 512, 27, initial) * IntArray2::full(restricted, 512, 27, extra)
 */
    for (int bit = 0; bit < k; ++bit) {
        radix *= 2;
    }
    int available = radix - 1;
    int full = w / k;
    int spare = w % k;
    int limit = full;
    if (limit < available && spare > 0) {
        ++limit;
    }
    if (limit > available) {
        limit = available;
    }
    build_binomial_row(available, limit, choose);
    /*@ Inv Assert
    exists (result : list Z) (rows : list (list Z)),
    k == k@pre && w == w@pre && answer == answer@pre &&
    choose == choose@pre && restricted == restricted@pre &&
    1 <= k && k <= 9 && 1 <= w && w <= 30000 &&
    radix == available + 1 && available == Z::pow(2, k) - 1 && 1 <= available && available <= 511 &&
    full == w / k && 0 <= full && full <= 30000 &&
    spare == w % k && 0 <= spare && spare < k &&
    0 <= limit && limit <= available &&
    ((available <= full && limit == available) ||
     (full < available && ((spare == 0 && limit == full) || (spare > 0 && limit == full + 1)))) &&
    P1066BinomialPrefix(available, limit, rows) && 0 <= limb && limb <= 27 &&
    Forall(Z::le(0), sublist(0, limb, result)) &&
    Forall(Z::ge(0), sublist(0, limb, result)) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows) * IntArray2::full(restricted, 512, 27, extra)
 */
    for (int limb = 0; limb < 27; ++limb) {
        answer[limb] = 0;
    }
    /*@ Inv Assert
    exists (result : list Z) (rows : list (list Z)),
    k == k@pre && w == w@pre && answer == answer@pre &&
    choose == choose@pre && restricted == restricted@pre &&
    1 <= k && k <= 9 && 1 <= w && w <= 30000 &&
    radix == available + 1 && available == Z::pow(2, k) - 1 && 1 <= available && available <= 511 &&
    full == w / k && 0 <= full && full <= 30000 &&
    spare == w % k && 0 <= spare && spare < k &&
    0 <= limit && limit <= available &&
    ((available <= full && limit == available) ||
     (full < available && ((spare == 0 && limit == full) || (spare > 0 && limit == full + 1)))) &&
    P1066BinomialPrefix(available, limit, rows) && 2 <= length &&
    ((full < 2 && length == 2) || (full >= 2 && length <= full + 1)) &&
    length <= available + 1 &&
    Forall(Z::le(0), result) && Forall(Z::ge(999999), result) && P1066LimbValue(result) == P1066FullLengths(available, length) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows) * IntArray2::full(restricted, 512, 27, extra)
 */
    for (int length = 2; length <= full && length <= available; ++length) {
        add_binomial(answer, choose, length);
    }
    if (spare > 0 && 1 <= full && full < available) {
        int high = 1;
        /*@ Inv Assert
    exists (result : list Z) (rows : list (list Z)),
    k == k@pre && w == w@pre && answer == answer@pre &&
    choose == choose@pre && restricted == restricted@pre &&
    1 <= k && k <= 9 && 1 <= w && w <= 30000 &&
    radix == available + 1 && available == Z::pow(2, k) - 1 && 1 <= available && available <= 511 &&
    full == w / k && 0 <= full && full <= 30000 &&
    spare == w % k && 0 <= spare && spare < k &&
    0 <= limit && limit <= available &&
    ((available <= full && limit == available) ||
     (full < available && ((spare == 0 && limit == full) || (spare > 0 && limit == full + 1)))) &&
    P1066BinomialPrefix(available, limit, rows) && 0 < spare && 1 <= full && full < available &&
    0 <= bit && bit <= spare && 1 <= high && high <= available + 1 &&
    high == Z::pow(2, bit) &&
    Forall(Z::le(0), result) && Forall(Z::ge(999999), result) && P1066LimbValue(result) == P1066FullLengths(available, full + 1) &&
    IntArray::full(answer, 27, result) * IntArray2::full(choose, 512, 27, rows) * IntArray2::full(restricted, 512, 27, extra)
 */
        for (int bit = 0; bit < spare; ++bit) {
            high *= 2;
        }
        add_binomial(answer, choose, full + 1);
        build_binomial_row(available - high + 1, full + 1, restricted);
        subtract_binomial(answer, restricted, full + 1);
    }
}
