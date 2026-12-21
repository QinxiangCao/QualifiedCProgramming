/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14635.p14635_lib */
/*@ Extern
    (Permutation : list Z -> list Z -> Prop)
    (increasing : list Z -> Prop)
    (Forall : (Z -> Prop) -> list Z -> Prop)
    (Z::le : Z -> Z -> Prop)
    (Z::ge : Z -> Z -> Prop)
    (sum : list Z -> Z)
    (MaximumAffordableCandyCount : list Z -> list Z -> Z -> Z -> Prop)
    (CheapestPairPrefix : list Z -> list Z -> Z -> Z -> Prop)
    (PrefixBest : list Z -> Z -> Z -> Z -> Z -> Prop)
    (MergePrefix : list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
*/
/* Integer-only merge sort. No floating point or packed state. */
void sort_prices(int prices[100000], int scratch[100000], int begin, int finish)
/*@ With (original initial_buffer : list Z)
    Require
        0 <= begin && begin <= finish && finish <= 100000 &&
        Forall(Z::le(1), sublist(begin, finish, original)) &&
        Forall(Z::ge(1000000000), sublist(begin, finish, original)) &&
        IntArray::full(prices, 100000, original) *
        IntArray::full(scratch, 100000, initial_buffer)
    Ensure exists (sorted buffer : list Z),
        Zlength(original) == 100000 &&
        Permutation(sublist(begin, finish, original), sublist(begin, finish, sorted)) &&
        increasing(sublist(begin, finish, sorted)) &&
        (forall (index : Z),
            (0 <= index && index < 100000 && (index < begin || finish <= index)) =>
            Znth(index, sorted, 0) == Znth(index, original, 0)) &&
        IntArray::full(prices, 100000, sorted) *
        IntArray::full(scratch, 100000, buffer)
*/
{
    if (finish - begin <= 1) {
        return;
    }
    int middle = begin + (finish - begin) / 2;
    sort_prices(prices, scratch, begin, middle);
    sort_prices(prices, scratch, middle, finish);
    int left = begin;
    int right = middle;
    int output = begin;
    /*@ Inv Assert exists (values buffer : list Z),
        prices == prices@pre && scratch == scratch@pre &&
        begin == begin@pre && finish == finish@pre &&
        0 <= begin && begin < middle && middle < finish && finish <= 100000 &&
        middle == begin + (finish - begin) / 2 && Zlength(original) == 100000 &&

        Forall(Z::le(1), sublist(begin, finish, values)) &&
        Forall(Z::ge(1000000000), sublist(begin, finish, values)) &&
        Permutation(sublist(begin, finish, original), sublist(begin, finish, values)) &&
        (forall (index : Z),
            (0 <= index && index < 100000 && (index < begin || finish <= index)) =>
            Znth(index, values, 0) == Znth(index, original, 0)) &&
        increasing(sublist(begin, middle, values)) &&
        increasing(sublist(middle, finish, values)) &&

        begin <= left && left <= middle && middle <= right && right <= finish &&
        begin <= output && output <= finish && output == left + right - middle &&
        MergePrefix(values, buffer, begin, middle, finish, left, right, output) &&
        IntArray::full(prices, 100000, values) *
        IntArray::full(scratch, 100000, buffer)
    */
    while (output < finish) {
        if (left >= middle) {
            scratch[output] = prices[right];
            right++;
        } else if (right >= finish) {
            scratch[output] = prices[left];
            left++;
        } else if (prices[left] <= prices[right]) {
            scratch[output] = prices[left];
            left++;
        } else {
            scratch[output] = prices[right];
            right++;
        }
        output++;
    }
    /*@ Inv Assert exists (merged buffer values : list Z),
        prices == prices@pre && scratch == scratch@pre &&
        begin == begin@pre && finish == finish@pre &&
        0 <= begin && begin < middle && middle < finish && finish <= 100000 &&
        middle == begin + (finish - begin) / 2 &&
        begin <= output && output <= finish &&
        Zlength(original) == 100000 && Zlength(merged) == 100000 &&

        Permutation(sublist(begin, finish, original), sublist(begin, finish, merged)) &&
        (forall (index : Z),
            (0 <= index && index < 100000 && (index < begin || finish <= index)) =>
            Znth(index, merged, 0) == Znth(index, original, 0)) &&
        increasing(sublist(begin, finish, buffer)) &&
        Permutation(sublist(begin, finish, merged), sublist(begin, finish, buffer)) &&
        Forall(Z::le(1), sublist(begin, finish, buffer)) &&
        Forall(Z::ge(1000000000), sublist(begin, finish, buffer)) &&
        (forall (index : Z), (0 <= index && index < 100000) =>
            ((begin <= index && index < output &&
            Znth(index, values, 0) == Znth(index, buffer, 0)) ||
            ((index < begin || output <= index) &&
            Znth(index, values, 0) == Znth(index, merged, 0)))) &&

        IntArray::full(prices, 100000, values) *
        IntArray::full(scratch, 100000, buffer) *
        has_int_permission(&left) *
        has_int_permission(&right)
    */
    for (output = begin; output < finish; output++) {
        prices[output] = scratch[output];
    }
}
long long maximum_candies(int odd_prices[100000], int even_prices[100000], int scratch[100000], int count, long long budget)
/*@ With (original_odd original_even initial_buffer : list Z)
    Require
        1 <= count && count <= 100000 && 1 <= budget && budget <= 1000000000000000000 &&
        Forall(Z::le(1), sublist(0, count, original_odd)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_odd)) &&
        Forall(Z::le(1), sublist(0, count, original_even)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_even)) &&
        IntArray::full(odd_prices, 100000, original_odd) *
        IntArray::full(even_prices, 100000, original_even) *
        IntArray::full(scratch, 100000, initial_buffer)
    Ensure exists (after_odd buffer : list Z),
        MaximumAffordableCandyCount(
            sublist(0, count, original_odd), sublist(0, count, original_even),
            budget, __return) &&
        IntArray::full(odd_prices, 100000, after_odd) *
        IntArray::full(even_prices, 100000, original_even) *
        IntArray::full(scratch, 100000, buffer)
*/
{
    int cheapest_pair = 2000000000;
    /*@ Inv Assert
        odd_prices == odd_prices@pre && even_prices == even_prices@pre &&
        scratch == scratch@pre && count == count@pre && budget == budget@pre &&
        1 <= count && count <= 100000 && 1 <= budget && budget <= 1000000000000000000 &&
        0 <= kind && kind <= count && 2 <= cheapest_pair && cheapest_pair <= 2000000000 &&
        CheapestPairPrefix(original_odd, original_even, kind, cheapest_pair) &&

        Forall(Z::le(1), sublist(0, count, original_odd)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_odd)) &&
        Forall(Z::le(1), sublist(0, count, original_even)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_even)) &&
        IntArray::full(odd_prices, 100000, original_odd) *
        IntArray::full(even_prices, 100000, original_even) *
        IntArray::full(scratch, 100000, initial_buffer)
    */
    for (int kind = 0; kind < count; kind++) {
        int pair_price = odd_prices[kind] + even_prices[kind];
        if (pair_price < cheapest_pair) {
            cheapest_pair = pair_price;
        }
    }
    sort_prices(odd_prices, scratch, 0, count);
    long long prefix_cost = 0;
    long long answer = 2 * (budget / cheapest_pair);
    /*@ Inv Assert exists (sorted buffer : list Z),
        odd_prices == odd_prices@pre && even_prices == even_prices@pre &&
        scratch == scratch@pre && count == count@pre && budget == budget@pre &&
        1 <= count && count <= 100000 && 1 <= budget && budget <= 1000000000000000000 &&
        1 <= singles && singles <= count + 1 &&
        2 <= cheapest_pair && cheapest_pair <= 2000000000 &&
        CheapestPairPrefix(original_odd, original_even, count, cheapest_pair) &&

        Permutation(sublist(0, count, original_odd), sublist(0, count, sorted)) &&
        increasing(sublist(0, count, sorted)) &&
        Forall(Z::le(1), sublist(0, count, sorted)) &&
        Forall(Z::ge(1000000000), sublist(0, count, sorted)) &&
        Forall(Z::le(1), sublist(0, count, original_odd)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_odd)) &&
        Forall(Z::le(1), sublist(0, count, original_even)) &&
        Forall(Z::ge(1000000000), sublist(0, count, original_even)) &&

        0 <= prefix_cost && prefix_cost <= 100000000000000 && prefix_cost <= budget &&
        prefix_cost == sum(sublist(0, singles - 1, sorted)) &&
        0 <= answer && answer <= budget &&
        PrefixBest(sublist(0, count, sorted), budget, cheapest_pair, singles, answer) &&
        IntArray::full(odd_prices, 100000, sorted) *
        IntArray::full(even_prices, 100000, original_even) *
        IntArray::full(scratch, 100000, buffer)
    */
    for (int singles = 1; singles <= count; singles++) {
        prefix_cost = prefix_cost + odd_prices[singles - 1];
        if (prefix_cost > budget) {
            break;
        }
        long long candidate = singles + 2 * ((budget - prefix_cost) / cheapest_pair);
        if (candidate > answer) {
            answer = candidate;
        }
    }
    return answer;
}
