/*@ Extern
    (IntArray::full : Z -> Z -> list Z -> Assertion)
    (Int64Array::full : Z -> Z -> list Z -> Assertion)
    (Zlength : {A} -> list A -> Z)
    (Znth : {A} -> Z -> list A -> A -> A)
    (sublist : {A} -> Z -> Z -> list A -> list A)
    (ModularPower : Z -> Z -> Z -> Z -> Prop)
    (ModularPowerProgress : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (BirdSpec : list Z -> Z -> Z -> Z -> Prop)
    (BirdPower : Z -> Z -> Z)
    (BirdLeftChoices : Z -> Z -> Z)
    (BirdPowers : Z -> Z -> list Z -> list Z -> list Z -> Prop)
    (BirdCompleteTable : Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
    (BirdWallTable : list Z -> Z -> Z -> Z -> Z -> list Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18117.bird_lib */

#define MOD 1000000007LL

long long mod_power(long long base, long long exponent)
/*@ Require 0 <= base && base < 1000000007 &&
            0 <= exponent && exponent <= 9223372036854775807
    Ensure 0 <= __return && __return < 1000000007 &&
           ModularPower(base, exponent, 1000000007, __return)
*/
{
    long long answer = 1;
    /*@ Inv Assert
        0 <= base && base < 1000000007 &&
        0 <= answer && answer < 1000000007 &&
        0 <= exponent && exponent <= exponent@pre &&
        0 <= base@pre && base@pre < 1000000007 &&
        0 <= exponent@pre && exponent@pre <= 9223372036854775807 &&
        ModularPowerProgress(base@pre, exponent@pre, 1000000007,
                             base, exponent, answer)
    */
    while (exponent) {
        if (exponent % 2 == 1) {
            answer = answer * base % MOD;
        }
        base = base * base % MOD;
        exponent = exponent / 2;
    }
    return answer;
}

long long count_echoes(int n, int p, int *initial,
                      long long *powers, long long *inverse_powers,
                      long long *power_sum, long long *complete,
                      long long *weighted_last, long long *walls)
/*@ With (a ps ips sums fs gs ws : list Z)
    Require 1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
        Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    Ensure exists ps1 ips1 sums1 fs1 gs1 ws1,
        BirdSpec(sublist(1, n + 1, a), n, p, __return) &&
        Zlength(a) == n + 2 && Zlength(ps1) == n + 2 &&
        Zlength(ips1) == n + 2 && Zlength(sums1) == n + 2 &&
        Zlength(fs1) == n + 2 && Zlength(gs1) == n + 2 && Zlength(ws1) == n + 2 &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps1) *
        Int64Array::full(inverse_powers, n + 2, ips1) *
        Int64Array::full(power_sum, n + 2, sums1) *
        Int64Array::full(complete, n + 2, fs1) *
        Int64Array::full(weighted_last, n + 2, gs1) *
        Int64Array::full(walls, n + 2, ws1)
*/
{
    long long inverse = mod_power(p, MOD - 2);
    powers[0] = 1;
    inverse_powers[0] = 1;
    power_sum[0] = 0;
    int i = 1;
    /*@ Inv Assert exists ps ips sums fs gs ws,
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre && power_sum == power_sum@pre &&
         complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 && Zlength(fs) == n + 2 &&
         Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        0 <= inverse && inverse < 1000000007 &&
        ModularPower(p, 1000000005, 1000000007, inverse) &&
        (inverse * p) % 1000000007 == 1 &&
        1 <= i && i <= n + 1 && BirdPowers(p, i, ps, ips, sums) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
    while (i <= n) {
        powers[i] = powers[i - 1] * p % MOD;
        inverse_powers[i] = inverse_powers[i - 1] * inverse % MOD;
        power_sum[i] = (power_sum[i - 1] + powers[i]) % MOD;
        i = i + 1;
    }
    i = 0;
/*@ Inv Assert exists ps ips sums fs gs ws,
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
        power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 && Zlength(fs) == n + 2 &&
         Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        0 <= i && i <= n + 2 &&
        (forall k, 0 <= k && k < i => Znth(k, fs, 0) == 0 && Znth(k, gs, 0) == 0) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
    while (i <= n + 1) {
        complete[i] = 0;
        weighted_last[i] = 0;
        i = i + 1;
    }
    complete[0] = 1;
    long long left_choices = 0;
    int length = 1;
/*@ Inv Assert exists ps ips sums fs gs ws,
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
         power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
        Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        i == n + 2 && 1 <= length && length <= n + 1 &&
        0 <= left_choices && left_choices < 1000000007 &&
        left_choices == BirdLeftChoices(p, length - 1) &&
        BirdCompleteTable(p, n, length, 1, fs, gs) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
    while (length <= n) {
        left_choices = (left_choices + inverse_powers[length - 1]) % MOD;
        int last = 1;
/*@ Inv Assert exists ps ips sums fs gs ws,
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
        power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
        Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        i == n + 2 && 1 <= length && length <= n && 1 <= last && last <= length + 1 &&
        0 <= left_choices && left_choices < 1000000007 &&
        left_choices == BirdLeftChoices(p, length) &&
        BirdCompleteTable(p, n, length, last, fs, gs) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
        while (last <= length) {
            long long right = last == length ? left_choices : weighted_last[length - last];
            long long contribution = complete[last - 1] * right % MOD;
            complete[length] = (complete[length] + contribution) % MOD;
            long long choices = (power_sum[length] - power_sum[last - 1] + MOD) % MOD;
            weighted_last[length] = (weighted_last[length] + contribution * choices) % MOD;
            last = last + 1;
        }
        length = length + 1;
    }
    i = 0;
/*@ Inv Assert exists ps ips sums fs gs ws,
        length == n + 1 && 0 <= left_choices && left_choices < 1000000007 &&
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
         power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
        Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        BirdCompleteTable(p, n, n + 1, 1, fs, gs) &&
        0 <= i && i <= n + 2 &&
        (forall k, 0 <= k && k < i => Znth(k, ws, 0) == 0) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
    while (i <= n + 1) {
        walls[i] = 0;
        i = i + 1;
    }
    walls[0] = 1;
    i = 1;
/*@ Inv Assert exists ps ips sums fs gs ws,
        length == n + 1 && 0 <= left_choices && left_choices < 1000000007 &&
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
         power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
         Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        BirdCompleteTable(p, n, n + 1, 1, fs, gs) &&
        1 <= i && i <= n + 2 && BirdWallTable(a, n, p, i, 0, ws) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
    while (i <= n + 1) {
        int j = 0;
/*@ Inv Assert exists ps ips sums fs gs ws,
        length == n + 1 && 0 <= left_choices && left_choices < 1000000007 &&
        0 <= inverse && inverse < 1000000007 &&
        n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
         power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
        1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
        (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
        Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
         Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
        BirdPowers(p, n + 1, ps, ips, sums) &&
        BirdCompleteTable(p, n, n + 1, 1, fs, gs) &&
        1 <= i && i <= n + 1 && 0 <= j && j <= i &&
        BirdWallTable(a, n, p, i, j, ws) &&
        IntArray::full(initial, n + 2, a) *
        Int64Array::full(powers, n + 2, ps) *
        Int64Array::full(inverse_powers, n + 2, ips) *
        Int64Array::full(power_sum, n + 2, sums) *
        Int64Array::full(complete, n + 2, fs) *
        Int64Array::full(weighted_last, n + 2, gs) *
        Int64Array::full(walls, n + 2, ws)
    */
        while (j < i) {
            if (j == 0 || initial[j] <= j || initial[j] >= i) {
                if (i > n || initial[i] > i || initial[i] <= j) {
                    walls[i] = (walls[i] + walls[j] * complete[i - j - 1]) % MOD;
                }
            }
            j = j + 1;
        }
        if (i <= n) {
            int difference = initial[i] - i;
/*@ Assert exists ps ips sums fs gs ws,
        length == n + 1 && 0 <= left_choices && left_choices < 1000000007 &&
        0 <= inverse && inverse < 1000000007 &&
                n == n@pre && p == p@pre && initial == initial@pre && powers == powers@pre && inverse_powers == inverse_powers@pre &&
                 power_sum == power_sum@pre && complete == complete@pre && weighted_last == weighted_last@pre && walls == walls@pre &&
                1 <= n && n <= 5000 && 1 <= p && p <= 1000000006 &&
                (forall k, 1 <= k && k <= n => 0 <= Znth(k, a, 0) && Znth(k, a, 0) <= n) &&
                Zlength(a) == n + 2 && Zlength(ps) == n + 2 && Zlength(ips) == n + 2 && Zlength(sums) == n + 2 &&
                 Zlength(fs) == n + 2 && Zlength(gs) == n + 2 && Zlength(ws) == n + 2 &&
                1 <= i && i <= n && j == i &&
                difference == Znth(i, a, 0) - i &&
                -n <= difference && difference <= n &&
                BirdPowers(p, n + 1, ps, ips, sums) &&
                BirdCompleteTable(p, n, n + 1, 1, fs, gs) &&
                BirdWallTable(a, n, p, i, i, ws) &&
                IntArray::full(initial, n + 2, a) *
                Int64Array::full(powers, n + 2, ps) *
                Int64Array::full(inverse_powers, n + 2, ips) *
                Int64Array::full(power_sum, n + 2, sums) *
                Int64Array::full(complete, n + 2, fs) *
                Int64Array::full(weighted_last, n + 2, gs) *
                Int64Array::full(walls, n + 2, ws)
            */
            long long weight = difference >= 0 ? powers[difference] : inverse_powers[-difference];
            walls[i] = walls[i] * weight % MOD;
        }
        i = i + 1;
    }
    return walls[n + 1] * mod_power(p, (long long)n * (n + 1) / 2) % MOD;
}
