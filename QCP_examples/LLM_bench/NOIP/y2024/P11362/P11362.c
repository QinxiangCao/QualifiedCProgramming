#define MOD 1000000007LL

/*@ Extern (prod :: * => * => *) */
/*@ Extern
    (combine : {A} {B} -> list A -> list B -> list (prod A B))
    (app : {A} -> list A -> list A -> list A)
    (Zlength : {A} -> list A -> Z)
    (Znth : {A} -> Z -> list A -> A -> A)
    (sublist : {A} -> Z -> Z -> list A -> list A)
    (Permutation : {A} -> list A -> list A -> Prop)
    (increasing : list Z -> Prop)
    (upperbound : Z -> list Z -> Prop)
    (ModularPower : Z -> Z -> Z -> Z -> Prop)
    (ModularPowerProgress : Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (LostAssignmentCount : Z -> Z -> list Z -> list Z -> Z)
    (UnaryConsistent : list Z -> list Z -> Prop)
    (SortedBlocks : list Z -> Z -> Z -> Prop)
    (MergedPrefix : list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (ParallelConstraintArrays : Z -> list Z -> list Z -> Prop)
    (IntArray::full : Z -> Z -> list Z -> Assertion)
    (IntArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion)
    (IntArray::seg : Z -> Z -> Z -> list Z -> Assertion)
    (IntArray::undef_seg : Z -> Z -> Z -> Assertion)
    (IntArray::undef_full : Z -> Z -> Assertion)
    (replace_Znth : {A} -> Z -> A -> list A -> list A)
 */
/*@ include strategies "../../../../verification/builtin/common.strategies" */
/*@ include strategies "../../../../verification/builtin/int_array.strategies" */
/*@ Import Coq Require Export SimpleC.EE.LLM_bench.NOIP.y2024.P11362.assign_lib */

long long mod_power(long long base, long long exponent)
/*@ Require
      0 <= base && base < 1000000007 &&
      0 <= exponent && exponent <= 1000000000 && emp
    Ensure
      0 <= __return && __return < 1000000007 &&
      ModularPower(base, exponent, 1000000007, __return) && emp
 */
{
    long long result = 1;
    /*@ Inv Assert
          0 <= base@pre && base@pre < 1000000007 &&
          0 <= exponent@pre && exponent@pre <= 1000000000 &&
          0 <= base && base < 1000000007 &&
          0 <= exponent && exponent <= exponent@pre &&
          0 <= result && result < 1000000007 &&
          ModularPowerProgress(base@pre, exponent@pre, 1000000007,
                               base, exponent, result) && emp
     */
    while (exponent > 0) {
        if (exponent % 2 == 1) {
            result = result * base % MOD;
        }
        base = base * base % MOD;
        exponent = exponent / 2;
    }
    return result;
}

void merge_constraints(int positions[], int values[],
                       int work_positions[], int work_values[],
                       int lo, int middle, int hi)
/*@ With (size : Z) (p : list Z) (d : list Z)
         (old_wp : list Z) (old_wd : list Z)
    Require
      0 <= lo && lo <= middle && middle <= hi && hi <= size && size <= 100000 &&
      ParallelConstraintArrays(size, p, d) && ParallelConstraintArrays(size, old_wp, old_wd) &&
      increasing(sublist(lo, middle, p)) && increasing(sublist(middle, hi, p)) &&
      IntArray::full(positions, size, p) * IntArray::full(values, size, d) *
      IntArray::full(work_positions, size, old_wp) * IntArray::full(work_values, size, old_wd)
    Ensure exists wp wd,
      ParallelConstraintArrays(size, p, d) && ParallelConstraintArrays(size, wp, wd) &&
      Permutation(combine(sublist(lo, hi, p), sublist(lo, hi, d)),
                  combine(sublist(lo, hi, wp), sublist(lo, hi, wd))) &&
      increasing(sublist(lo, hi, wp)) &&
      sublist(0, lo, wp) == sublist(0, lo, old_wp) &&
      sublist(0, lo, wd) == sublist(0, lo, old_wd) &&
      sublist(hi, size, wp) == sublist(hi, size, old_wp) &&
      sublist(hi, size, wd) == sublist(hi, size, old_wd) &&
      IntArray::full(positions, size, p) * IntArray::full(values, size, d) *
      IntArray::full(work_positions, size, wp) * IntArray::full(work_values, size, wd)
 */
{
    int i = lo;
    int j = middle;
    int k = lo;
    /*@ Inv Assert exists wp wd,
          positions == positions@pre && values == values@pre &&
          work_positions == work_positions@pre && work_values == work_values@pre &&
          lo == lo@pre && middle == middle@pre && hi == hi@pre &&
          0 <= lo && lo <= middle && middle <= hi && hi <= size && size <= 100000 &&
          lo <= i && i <= middle && middle <= j && j <= hi &&
          k == i + j - middle && lo <= k && k <= hi &&
          ParallelConstraintArrays(size, p, d) && ParallelConstraintArrays(size, wp, wd) &&
          ParallelConstraintArrays(size, old_wp, old_wd) &&
          increasing(sublist(lo, middle, p)) && increasing(sublist(middle, hi, p)) &&
          MergedPrefix(p, d, wp, wd, lo, middle, hi, i, j, k) &&
          sublist(0, lo, wp) == sublist(0, lo, old_wp) &&
          sublist(0, lo, wd) == sublist(0, lo, old_wd) &&
          sublist(k, size, wp) == sublist(k, size, old_wp) &&
          sublist(k, size, wd) == sublist(k, size, old_wd) &&
          IntArray::full(positions, size, p) * IntArray::full(values, size, d) *
          IntArray::full(work_positions, size, wp) * IntArray::full(work_values, size, wd)
     */
    while (i < middle && j < hi) {
        if (positions[i] <= positions[j]) {
            work_positions[k] = positions[i];
            work_values[k] = values[i];
            i = i + 1;
        } else {
            work_positions[k] = positions[j];
            work_values[k] = values[j];
            j = j + 1;
        }
        k = k + 1;
    }
    /*@ Inv Assert exists wp wd,
          positions == positions@pre && values == values@pre &&
          work_positions == work_positions@pre && work_values == work_values@pre &&
          lo == lo@pre && middle == middle@pre && hi == hi@pre &&
          0 <= lo && lo <= middle && middle <= hi && hi <= size && size <= 100000 &&
          lo <= i && i <= middle && middle <= j && j <= hi &&
          (i == middle || j == hi) &&
          k == i + j - middle && lo <= k && k <= hi &&
          ParallelConstraintArrays(size, p, d) && ParallelConstraintArrays(size, wp, wd) &&
          ParallelConstraintArrays(size, old_wp, old_wd) &&
          increasing(sublist(lo, middle, p)) && increasing(sublist(middle, hi, p)) &&
          MergedPrefix(p, d, wp, wd, lo, middle, hi, i, j, k) &&
          sublist(0, lo, wp) == sublist(0, lo, old_wp) &&
          sublist(0, lo, wd) == sublist(0, lo, old_wd) &&
          sublist(k, size, wp) == sublist(k, size, old_wp) &&
          sublist(k, size, wd) == sublist(k, size, old_wd) &&
          IntArray::full(positions, size, p) * IntArray::full(values, size, d) *
          IntArray::full(work_positions, size, wp) * IntArray::full(work_values, size, wd)
     */
    while (i < middle) {
        work_positions[k] = positions[i];
        work_values[k] = values[i];
        i = i + 1;
        k = k + 1;
    }
    /*@ Inv Assert exists wp wd,
          positions == positions@pre && values == values@pre &&
          work_positions == work_positions@pre && work_values == work_values@pre &&
          lo == lo@pre && middle == middle@pre && hi == hi@pre &&
          0 <= lo && lo <= middle && middle <= hi && hi <= size && size <= 100000 &&
          i == middle && middle <= j && j <= hi && k == j &&
          ParallelConstraintArrays(size, p, d) && ParallelConstraintArrays(size, wp, wd) &&
          ParallelConstraintArrays(size, old_wp, old_wd) &&
          increasing(sublist(lo, middle, p)) && increasing(sublist(middle, hi, p)) &&
          MergedPrefix(p, d, wp, wd, lo, middle, hi, i, j, k) &&
          sublist(0, lo, wp) == sublist(0, lo, old_wp) &&
          sublist(0, lo, wd) == sublist(0, lo, old_wd) &&
          sublist(k, size, wp) == sublist(k, size, old_wp) &&
          sublist(k, size, wd) == sublist(k, size, old_wd) &&
          IntArray::full(positions, size, p) * IntArray::full(values, size, d) *
          IntArray::full(work_positions, size, wp) * IntArray::full(work_values, size, wd)
     */
    while (j < hi) {
        work_positions[k] = positions[j];
        work_values[k] = values[j];
        j = j + 1;
        k = k + 1;
    }
}

void sort_constraints(int m, int positions[], int values[],
                      int work_positions[], int work_values[])
/*@ With (old_p : list Z) (old_d : list Z) (old_wp : list Z) (old_wd : list Z)
    Require
      1 <= m && m <= 100000 &&
      ParallelConstraintArrays(m, old_p, old_d) && ParallelConstraintArrays(m, old_wp, old_wd) &&
      IntArray::full(positions, m, old_p) * IntArray::full(values, m, old_d) *
      IntArray::full(work_positions, m, old_wp) * IntArray::full(work_values, m, old_wd)
    Ensure exists p d wp wd,
      ParallelConstraintArrays(m, old_p, old_d) &&
      ParallelConstraintArrays(m, p, d) && ParallelConstraintArrays(m, wp, wd) &&
      Permutation(combine(old_p, old_d), combine(p, d)) && increasing(p) &&
      IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
      IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
 */
{
    int width = 1;
    /*@ Inv Assert exists p d wp wd,
          m == m@pre && positions == positions@pre && values == values@pre &&
          work_positions == work_positions@pre && work_values == work_values@pre &&
          1 <= m && m <= 100000 && 1 <= width && width <= 200000 &&
          ParallelConstraintArrays(m, old_p, old_d) &&
          ParallelConstraintArrays(m, p, d) && ParallelConstraintArrays(m, wp, wd) &&
          Permutation(combine(old_p, old_d), combine(p, d)) && SortedBlocks(p, width, m) &&
          IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
          IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
     */
    while (width < m) {
        int left = 0;
        /*@ Inv Assert exists p d wp wd,
              m == m@pre && positions == positions@pre && values == values@pre &&
              work_positions == work_positions@pre && work_values == work_values@pre &&
              1 <= m && m <= 100000 && 1 <= width && width < m &&
              0 <= left && left <= m &&
              (left == m || (exists block, 0 <= block && left == block * (2 * width))) &&
              ParallelConstraintArrays(m, old_p, old_d) &&
              ParallelConstraintArrays(m, p, d) && ParallelConstraintArrays(m, wp, wd) &&
              Permutation(combine(old_p, old_d), combine(p, d)) &&
              SortedBlocks(p, width, m) && SortedBlocks(wp, 2 * width, left) &&
              Permutation(combine(sublist(0, left, p), sublist(0, left, d)),
                          combine(sublist(0, left, wp), sublist(0, left, wd))) &&
              IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
              IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
         */
        while (left < m) {
            int middle = left + width;
            if (middle > m) {
                middle = m;
            }
            int right = middle + width;
            if (right > m) {
                right = m;
            }
            merge_constraints(positions, values, work_positions, work_values,
                              left, middle, right);
            left = right;
        }
        /*@ Inv Assert exists p d wp wd,
              m == m@pre && positions == positions@pre && values == values@pre &&
              work_positions == work_positions@pre && work_values == work_values@pre &&
              1 <= m && m <= 100000 && 1 <= width && width < m &&
              0 <= k && k <= m && left == m &&
              ParallelConstraintArrays(m, old_p, old_d) &&
              ParallelConstraintArrays(m, p, d) && ParallelConstraintArrays(m, wp, wd) &&
              Permutation(combine(old_p, old_d), combine(wp, wd)) &&
              SortedBlocks(wp, 2 * width, m) &&
              sublist(0, k, p) == sublist(0, k, wp) &&
              sublist(0, k, d) == sublist(0, k, wd) &&
              IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
              IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
         */
        for (int k = 0; k < m; k = k + 1) {
            positions[k] = work_positions[k];
            values[k] = work_values[k];
        }
        width = width + width;
    }
}

long long count_assignments(int n, int m, int v,
                            int positions[], int values[],
                            int work_positions[], int work_values[])
/*@ With (old_p : list Z) (old_d : list Z) (old_wp : list Z) (old_wd : list Z)
    Require
      1 <= n && n <= 1000000000 && 1 <= m && m <= 100000 &&
      2 <= v && v <= 1000000000 &&
      ParallelConstraintArrays(m, old_p, old_d) && ParallelConstraintArrays(m, old_wp, old_wd) &&
      (forall t, 0 <= t && t < m =>
        1 <= Znth(t, old_p, 0) && Znth(t, old_p, 0) <= n &&
        1 <= Znth(t, old_d, 0) && Znth(t, old_d, 0) <= v) &&
      IntArray::full(positions, m, old_p) * IntArray::full(values, m, old_d) *
      IntArray::full(work_positions, m, old_wp) * IntArray::full(work_values, m, old_wd)
    Ensure exists p d wp wd,
      0 <= __return && __return < 1000000007 &&
      __return == LostAssignmentCount(n, v, old_p, old_d) % 1000000007 &&
      Permutation(combine(old_p, old_d), combine(p, d)) && increasing(p) &&
      IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
      IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
 */
{
    sort_constraints(m, positions, values, work_positions, work_values);
    long long square = (long long)v * v % MOD;
    long long answer = mod_power(square, positions[0] - 1);
    int previous = positions[0];
    int value = values[0];
    /*@ Inv Assert exists p d wp wd,
          n == n@pre && m == m@pre && v == v@pre &&
          positions == positions@pre && values == values@pre &&
          work_positions == work_positions@pre && work_values == work_values@pre &&
          1 <= n && n <= 1000000000 && 1 <= m && m <= 100000 &&
          2 <= v && v <= 1000000000 && 1 <= i && i <= m &&
          ParallelConstraintArrays(m, old_p, old_d) &&
          ParallelConstraintArrays(m, p, d) && ParallelConstraintArrays(m, wp, wd) &&
          Permutation(combine(old_p, old_d), combine(p, d)) && increasing(p) &&
          (forall t, 0 <= t && t < m =>
            1 <= Znth(t, p, 0) && Znth(t, p, 0) <= n &&
            1 <= Znth(t, d, 0) && Znth(t, d, 0) <= v) &&
          previous == Znth(i - 1, p, 0) && value == Znth(i - 1, d, 0) &&
          1 <= previous && previous <= n && 1 <= value && value <= v &&
          square == (v * v) % 1000000007 && 0 <= square && square < 1000000007 &&
          0 <= answer && answer < 1000000007 &&
          UnaryConsistent(sublist(0, i, p), sublist(0, i, d)) &&
          answer == LostAssignmentCount(previous, v, sublist(0, i, p), sublist(0, i, d)) % 1000000007 &&
          IntArray::full(positions, m, p) * IntArray::full(values, m, d) *
          IntArray::full(work_positions, m, wp) * IntArray::full(work_values, m, wd)
     */
    for (int i = 1; i < m; i = i + 1) {
        int distance = positions[i] - previous;
        if (distance == 0) {
            if (values[i] != value) {
                return 0;
            }
        } else {
            long long ways = mod_power(square, distance);
            long long bad = (v - 1LL) * mod_power(v, distance - 1) % MOD;
            answer = answer * ((ways - bad + MOD) % MOD) % MOD;
            previous = positions[i];
            value = values[i];
        }
    }
    return answer * mod_power(square, n - previous) % MOD;
}
