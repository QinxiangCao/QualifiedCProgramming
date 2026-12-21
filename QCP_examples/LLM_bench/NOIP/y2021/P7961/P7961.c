#include "array3_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7961.p7961_lib */
/*@ Extern
    (ValidSequenceWeight : Z -> Z -> Z -> list Z -> Z)
    (BinomialTablePrefix : list (list Z) -> Z -> Z -> Prop)
    (WeightPowerTablePrefix : list (list Z) -> list Z -> Z -> Z -> Z -> Prop)
    (WeightPowerTableConsistent : list (list Z) -> Z -> Z -> Prop)
    (EvaluationWeights : list (list Z) -> Z -> list Z)
    (SequenceEvaluation : Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z)
    (EvaluationTableProgress : list (list (list Z)) -> Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Prop)
    (ChoiceSumPrefix : Z -> Z -> Z -> list Z -> Z -> Z -> Z -> Z -> Z)
    (CarryBitsEvaluation : Z -> Z -> Z)
    (CarryEvaluationProgress : Z -> Z -> Z -> Z -> Prop)
    (DegreeFilterPrefix : Z -> Z -> Z)
    (ForwardRootPower : Z -> Z)
    (InverseRootPower : Z -> Z)
    (RootFilterPrefix : Z -> Z -> Z -> list Z -> Z -> Z)
    (ModPower : Z -> Z -> Z)
*/

int modular_product(int first, int second)
/*@ Require 0 <= first && first < 998244353 && 0 <= second && second < 998244353
    Ensure __return == (first * second) % 998244353 && 0 <= __return && __return < 998244353
*/
{
    return (int)((long long)first * second % 998244353);
}

int modular_sum(int first, int second)
/*@ Require 0 <= first && first < 998244353 && 0 <= second && second < 998244353
    Ensure __return == (first + second) % 998244353 && 0 <= __return && __return < 998244353
*/
{
    int sum = first + second;
    if (sum >= 998244353) {
        sum = sum - 998244353;
    }
    return sum;
}

void build_binomial_table(int count, int choose[31][31])
/*@ With (coefficients : list (list Z))
    Require 1 <= count && count <= 30 && IntArray2::full(choose, 31, 31, coefficients)
    Ensure exists (coefficients : list (list Z)),
      BinomialTablePrefix(coefficients, count + 1, 0) && IntArray2::full(choose, 31, 31, coefficients)
*/
{
    /*@ Inv Assert exists (coefficients : list (list Z)),
        count == count@pre && choose == choose@pre && 1 <= count && count <= 30 &&
        0 <= total && total <= count + 1 && BinomialTablePrefix(coefficients, total, 0) &&
        IntArray2::full(choose, 31, 31, coefficients)
    */
    for (int total = 0; total <= count; ++total) {
        choose[total][0] = 1;
        /*@ Inv Assert exists (coefficients : list (list Z)),
            count == count@pre && choose == choose@pre && 1 <= count && count <= 30 &&
            0 <= total && total <= count && 1 <= picked && picked <= total + 1 &&
            BinomialTablePrefix(coefficients, total, picked) &&
            IntArray2::full(choose, 31, 31, coefficients)
        */
        for (int picked = 1; picked < total; ++picked) {
            choose[total][picked] = modular_sum(choose[total - 1][picked - 1],
                                                choose[total - 1][picked]);
        }
        choose[total][total] = 1;
    }
}

void build_weight_powers(int last_exponent, int count, int *weights,
                         int powers[101][31])
/*@ With (values : list Z) (power_values : list (list Z))
    Require 1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
      (forall (position : Z), (0 <= position && position <= last_exponent) =>
          (1 <= values[position] && values[position] < 998244353)) && IntArray::full(weights, last_exponent + 1, values) * IntArray2::full(powers, 101, 31, power_values)
    Ensure exists (power_values : list (list Z)),
      WeightPowerTablePrefix(power_values, values, count, last_exponent + 1, 0) && IntArray::full(weights, last_exponent + 1, values) * IntArray2::full(powers, 101, 31, power_values)
*/
{
    /*@ Inv Assert exists (power_values : list (list Z)),
        last_exponent == last_exponent@pre && count == count@pre && weights == weights@pre &&
        powers == powers@pre &&
        0 <= last_exponent && last_exponent <= 100 && 1 <= count && count <= 30 &&
        (forall (position : Z), (0 <= position && position <= last_exponent) =>
            (1 <= values[position] && values[position] < 998244353)) &&
        0 <= exponent && exponent <= last_exponent + 1 &&
        WeightPowerTablePrefix(power_values, values, count, exponent, 0) &&
        IntArray::full(weights, last_exponent + 1, values) *
        IntArray2::full(powers, 101, 31, power_values)
    */
    for (int exponent = 0; exponent <= last_exponent; ++exponent) {
        int weight = weights[exponent];
        powers[exponent][0] = 1;
        /*@ Inv Assert exists (power_values : list (list Z)),
            last_exponent == last_exponent@pre && count == count@pre && weights == weights@pre &&
            powers == powers@pre &&
            0 <= last_exponent && last_exponent <= 100 && 1 <= count && count <= 30 &&
            (forall (position : Z), (0 <= position && position <= last_exponent) =>
                (1 <= values[position] && values[position] < 998244353)) &&
            0 <= exponent && exponent <= last_exponent && 1 <= picked && picked <= count + 1 &&
            weight == values[exponent] && 1 <= weight && weight < 998244353 &&
            WeightPowerTablePrefix(power_values, values, count, exponent, picked) &&
            IntArray::full(weights, last_exponent + 1, values) *
            IntArray2::full(powers, 101, 31, power_values)
        */
        for (int picked = 1; picked <= count; ++picked) {
            powers[exponent][picked] = modular_product(powers[exponent][picked - 1],
                                                       weight);
        }
    }
}

int evaluate_carry_bits(int carry, int point)
/*@ Require 0 <= carry && carry <= 15 && 0 <= point && point < 998244353
    Ensure __return == CarryBitsEvaluation(carry@pre, point) && 0 <= __return && __return < 998244353
*/
{
    int value = 1;
    /*@ Inv Assert
        point == point@pre && 0 <= carry && carry <= carry@pre && carry@pre <= 15 &&
        0 <= point && point < 998244353 && 0 <= value && value < 998244353 &&
        CarryEvaluationProgress(carry@pre, carry, point, value)
    */
    while (carry > 0) {
        if (carry % 2 != 0) {
            value = modular_product(value, point);
        }
        carry = carry / 2;
    }
    return value;
}

int evaluate_sequence_polynomial(int count, int last_exponent, int point,
                                 int choose[31][31], int powers[101][31],
                                 int evaluations[102][31][31])
/*@ With (coefficients : list (list Z)) (power_values : list (list Z)) (table : list (list (list Z)))
    Require 1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 && 0 <= point && point < 998244353 &&
      BinomialTablePrefix(coefficients, count + 1, 0) &&
      WeightPowerTableConsistent(power_values, last_exponent, count) &&
      IntArray2::full(choose, 31, 31, coefficients) * IntArray2::full(powers, 101, 31, power_values) * IntArray3::full(evaluations, 102, 31, 31, table)
    Ensure exists (table : list (list (list Z))),
      __return == SequenceEvaluation(count, last_exponent, point, EvaluationWeights(power_values, last_exponent), 0, 0, 0) &&
      0 <= __return && __return < 998244353 && IntArray2::full(choose, 31, 31, coefficients) * IntArray2::full(powers, 101, 31, power_values) * IntArray3::full(evaluations, 102, 31, 31, table)
*/
{
    int terminal = last_exponent + 1;
    /*@ Inv Assert exists (table : list (list (list Z))),
        count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
        choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
        1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
        0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
        1 <= terminal && terminal <= 101 &&
        BinomialTablePrefix(coefficients, count + 1, 0) &&
        WeightPowerTableConsistent(power_values, last_exponent, count) &&
        0 <= used && used <= count + 1 &&
        EvaluationTableProgress(table, count, last_exponent, point,
            EvaluationWeights(power_values, last_exponent), terminal, used, 0) &&
        IntArray2::full(choose, 31, 31, coefficients) *
        IntArray2::full(powers, 101, 31, power_values) *
        IntArray3::full(evaluations, 102, 31, 31, table)
    */
    for (int used = 0; used <= count; ++used) {
        /*@ Inv Assert exists (table : list (list (list Z))),
            count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
            choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
            1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
            0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
            1 <= terminal && terminal <= 101 &&
            BinomialTablePrefix(coefficients, count + 1, 0) &&
            WeightPowerTableConsistent(power_values, last_exponent, count) &&
            0 <= used && used <= count && 0 <= carry && carry <= used / 2 + 1 && carry <= 16 &&
            EvaluationTableProgress(table, count, last_exponent, point,
                EvaluationWeights(power_values, last_exponent), terminal, used, carry) &&
            IntArray2::full(choose, 31, 31, coefficients) *
            IntArray2::full(powers, 101, 31, power_values) *
            IntArray3::full(evaluations, 102, 31, 31, table)
        */
        for (int carry = 0; carry <= used / 2; ++carry) {
            int value = 0;
            if (used == count) {
                value = evaluate_carry_bits(carry, point);
            }
            evaluations[terminal][used][carry] = value;
        }
    }

    /*@ Inv Assert exists (table : list (list (list Z))),
        count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
        choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
        1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
        0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
        1 <= terminal && terminal <= 101 &&
        BinomialTablePrefix(coefficients, count + 1, 0) &&
        WeightPowerTableConsistent(power_values, last_exponent, count) &&
        -1 <= exponent && exponent <= last_exponent &&
        EvaluationTableProgress(table, count, last_exponent, point,
            EvaluationWeights(power_values, last_exponent), exponent, 0, 0) &&
        IntArray2::full(choose, 31, 31, coefficients) *
        IntArray2::full(powers, 101, 31, power_values) *
        IntArray3::full(evaluations, 102, 31, 31, table)
    */
    for (int exponent = last_exponent; exponent >= 0; --exponent) {
        /*@ Inv Assert exists (table : list (list (list Z))),
            count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
            choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
            1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
            0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
            1 <= terminal && terminal <= 101 &&
            BinomialTablePrefix(coefficients, count + 1, 0) &&
            WeightPowerTableConsistent(power_values, last_exponent, count) &&
            0 <= exponent && exponent <= last_exponent && 0 <= used && used <= count + 1 &&
            EvaluationTableProgress(table, count, last_exponent, point,
                EvaluationWeights(power_values, last_exponent), exponent, used, 0) &&
            IntArray2::full(choose, 31, 31, coefficients) *
            IntArray2::full(powers, 101, 31, power_values) *
            IntArray3::full(evaluations, 102, 31, 31, table)
        */
        for (int used = 0; used <= count; ++used) {
            /*@ Inv Assert exists (table : list (list (list Z))),
                count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
                choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
                1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
                0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
                1 <= terminal && terminal <= 101 &&
                BinomialTablePrefix(coefficients, count + 1, 0) &&
                WeightPowerTableConsistent(power_values, last_exponent, count) &&
                0 <= exponent && exponent <= last_exponent && 0 <= used && used <= count &&
                0 <= carry && carry <= used / 2 + 1 && carry <= 16 &&
                EvaluationTableProgress(table, count, last_exponent, point,
                    EvaluationWeights(power_values, last_exponent), exponent, used, carry) &&
                IntArray2::full(choose, 31, 31, coefficients) *
                IntArray2::full(powers, 101, 31, power_values) *
                IntArray3::full(evaluations, 102, 31, 31, table)
            */
            for (int carry = 0; carry <= used / 2; ++carry) {
                int value = 0;
                /*@ Inv Assert exists (table : list (list (list Z))),
                    count == count@pre && last_exponent == last_exponent@pre && point == point@pre &&
                    choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
                    1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
                    0 <= point && point < 998244353 && terminal == last_exponent + 1 &&
                    1 <= terminal && terminal <= 101 &&
                    BinomialTablePrefix(coefficients, count + 1, 0) &&
                    WeightPowerTableConsistent(power_values, last_exponent, count) &&
                    0 <= exponent && exponent <= last_exponent && 0 <= used && used <= count &&
                    0 <= carry && carry <= used / 2 && carry <= 15 &&
                    0 <= picked && picked <= count - used + 1 &&
                    0 <= value && value < 998244353 &&
                    value == ChoiceSumPrefix(count, last_exponent, point,
                        EvaluationWeights(power_values, last_exponent),
                        exponent, used, carry, picked) &&
                    EvaluationTableProgress(table, count, last_exponent, point,
                        EvaluationWeights(power_values, last_exponent), exponent, used, carry) &&
                    IntArray2::full(choose, 31, 31, coefficients) *
                    IntArray2::full(powers, 101, 31, power_values) *
                    IntArray3::full(evaluations, 102, 31, 31, table)
                */
                for (int picked = 0; picked <= count - used; ++picked) {
                    int bits = carry + picked;
                    int next_carry = bits / 2;
                    /*@ Assert exists (table : list (list (list Z))),
                        count == count@pre && last_exponent == last_exponent@pre && point == point@pre && choose == choose@pre && powers == powers@pre && evaluations == evaluations@pre &&
                        1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 && 0 <= point && point < 998244353 && terminal == last_exponent + 1 && 1 <= terminal && terminal <= 101 &&
                        BinomialTablePrefix(coefficients, count + 1, 0) &&
                        WeightPowerTableConsistent(power_values, last_exponent, count) &&
                        0 <= exponent && exponent <= last_exponent && 0 <= used && used <= count &&
                        0 <= carry && carry <= used / 2 && carry <= 15 && 0 <= picked && picked <= count - used &&
                        bits == carry + picked && next_carry == bits / 2 &&
                        0 <= next_carry && next_carry <= (used + picked) / 2 && next_carry <= 15 &&
                        0 <= value && value < 998244353 &&
                        value == ChoiceSumPrefix(count, last_exponent, point, EvaluationWeights(power_values, last_exponent),
                                                exponent, used, carry, picked) &&
                        EvaluationTableProgress(table, count, last_exponent, point,
                            EvaluationWeights(power_values, last_exponent), exponent, used, carry) &&
                        IntArray2::full(choose, 31, 31, coefficients) * IntArray2::full(powers, 101, 31, power_values) * IntArray3::full(evaluations, 102, 31, 31, table)
                    */
                    int factor = modular_product(choose[count - used][picked],
                                                 powers[exponent][picked]);
                    int contribution = modular_product(
                        factor, evaluations[exponent + 1][used + picked][next_carry]);
                    if (bits % 2 != 0) {
                        contribution = modular_product(contribution, point);
                    }
                    value = modular_sum(value, contribution);
                }
                evaluations[exponent][used][carry] = value;
            }
        }
    }
    return evaluations[0][0][0];
}

int evaluate_degree_filter(int limit, int inverse_point)
/*@ Require 1 <= limit && limit <= 30 && 0 <= inverse_point && inverse_point < 998244353
    Ensure __return == DegreeFilterPrefix(limit + 1, inverse_point) && 0 <= __return && __return < 998244353
*/
{
    int total = 0;
    int power = 1;
    /*@ Inv Assert
        limit == limit@pre && inverse_point == inverse_point@pre &&
        1 <= limit && limit <= 30 && 0 <= degree && degree <= limit + 1 &&
        0 <= inverse_point && inverse_point < 998244353 && 0 <= power && power < 998244353 &&
        0 <= total && total < 998244353 &&
        power == ModPower(inverse_point, degree) &&
        total == DegreeFilterPrefix(degree, inverse_point)
    */
    for (int degree = 0; degree <= limit; ++degree) {
        total = modular_sum(total, power);
        power = modular_product(power, inverse_point);
    }
    return total;
}

int valid_sequence_weight(int count, int last_exponent, int limit, int *weights,
                          int choose[31][31], int powers[101][31],
                          int evaluations[102][31][31])
/*@ With (values : list Z) (coefficients : list (list Z)) (power_values : list (list Z)) (table : list (list (list Z)))
    Require 1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 && 1 <= limit && limit <= count &&
      (forall (position : Z), (0 <= position && position <= last_exponent) =>
          (1 <= values[position] && values[position] < 998244353)) &&
      IntArray::full(weights, last_exponent + 1, values) * IntArray2::full(choose, 31, 31, coefficients) * IntArray2::full(powers, 101, 31, power_values) * IntArray3::full(evaluations, 102, 31, 31, table)
    Ensure exists (coefficients : list (list Z)) (power_values : list (list Z)) (table : list (list (list Z))),
      __return == ValidSequenceWeight(count, last_exponent, limit, values) &&
      IntArray::full(weights, last_exponent + 1, values) * IntArray2::full(choose, 31, 31, coefficients) * IntArray2::full(powers, 101, 31, power_values) * IntArray3::full(evaluations, 102, 31, 31, table)
*/
{
    build_binomial_table(count, choose);
    build_weight_powers(last_exponent, count, weights, powers);
    int point = 1;
    int inverse_point = 1;
    int total = 0;
    /*@ Inv Assert
        exists (coefficients : list (list Z)) (power_values : list (list Z)) (table : list (list (list Z))),
        count == count@pre && last_exponent == last_exponent@pre && limit == limit@pre &&
        weights == weights@pre && choose == choose@pre && powers == powers@pre &&
        evaluations == evaluations@pre &&
        1 <= count && count <= 30 && 0 <= last_exponent && last_exponent <= 100 &&
        1 <= limit && limit <= count && 0 <= index && index <= 32 &&
        0 <= point && point < 998244353 && 0 <= inverse_point && inverse_point < 998244353 &&
        0 <= total && total < 998244353 &&
        point == ForwardRootPower(index) && inverse_point == InverseRootPower(index) &&
        total == RootFilterPrefix(count, last_exponent, limit, values, index) &&
        BinomialTablePrefix(coefficients, count + 1, 0) &&
        WeightPowerTablePrefix(power_values, values, count, last_exponent + 1, 0) &&
        IntArray::full(weights, last_exponent + 1, values) *
        IntArray2::full(choose, 31, 31, coefficients) *
        IntArray2::full(powers, 101, 31, power_values) *
        IntArray3::full(evaluations, 102, 31, 31, table)
    */
    for (int index = 0; index < 32; ++index) {
        int value = evaluate_sequence_polynomial(count, last_exponent, point,
                                                 choose, powers, evaluations);
        int filter = evaluate_degree_filter(limit, inverse_point);
        total = modular_sum(total, modular_product(value, filter));
        point = modular_product(point, 452798380);
        inverse_point = modular_product(inverse_point, 87557064);
    }
    return modular_product(total, 967049217);
}
