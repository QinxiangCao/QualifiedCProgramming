/*@ Extern
    (In : Z -> list Z -> Prop)
    (Permutation : list Z -> list Z -> Prop)
    (decreasing : list Z -> Prop)
    (WormHistogram : list Z -> list Z -> Z -> Z -> Prop)
    (WormSortRemaining : list Z -> list Z -> list Z -> Z -> Z -> Prop)
    (WormRun : list Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
    (WormResult : list Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
    (WormRemaining : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> list Z)
    (WormCandidates : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
    (WormBirthKeys : list Z -> list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2827.worms_lib */
void sort_worms(int n, int maximum, int *initial, int *frequency)
/*@ With (xs: list Z)
    Require
        1 <= n && n <= 100000 && 0 <= maximum && maximum <= 100000000 &&
        (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
        IntArray::full(initial, n, xs) *
        IntArray::undef_full(frequency, maximum + 1)
    Ensure
        exists ys fs,
            Permutation(xs, ys) &&
            decreasing(ys) &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, ys, 0) && Znth(t, ys, 0) <= maximum) &&
            (forall (x: Z), 0 <= x && x <= maximum => Znth(x, fs, 0) == 0) &&
            IntArray::full(initial, n, ys) *
            IntArray::full(frequency, maximum + 1, fs)
*/
{
    int value = 0;
    /*@ Inv Assert
        exists fs,
            n == n@pre && maximum == maximum@pre && initial == initial@pre &&
            frequency == frequency@pre && 1 <= n && n <= 100000 && 0 <= maximum &&
            maximum <= 100000000 &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
            0 <= value && value <= maximum + 1 &&
            Zlength(fs) == value &&
            (forall (x: Z), 0 <= x && x < value => Znth(x, fs, 0) == 0) &&
            IntArray::full(initial, n, xs) *
            IntArray::seg(frequency, 0, value, fs) *
            IntArray::undef_seg(frequency, value, maximum + 1) by array_length
    */
    while (value <= maximum) {
        frequency[value] = 0;
        value = value + 1;
    }
    int i = 0;
    /*@ Inv Assert
        exists fs,
            n == n@pre && maximum == maximum@pre && initial == initial@pre &&
            frequency == frequency@pre && 1 <= n && n <= 100000 && 0 <= maximum &&
            maximum <= 100000000 &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
            Zlength(xs) == n &&
            Zlength(fs) == maximum + 1 &&
            value == maximum + 1 && 0 <= i && i <= n &&
            WormHistogram(xs, fs, 0, i) &&
            (forall (x: Z), 0 <= x && x <= maximum => 0 <= Znth(x, fs, 0) && Znth(x, fs, 0) <= i) &&
            IntArray::full(initial, n, xs) *
            IntArray::full(frequency, maximum + 1, fs) by array_length
    */
    while (i < n) {
        int x = initial[i];
        /*@ Assert
            exists fs,
                n == n@pre && maximum == maximum@pre && initial == initial@pre &&
                frequency == frequency@pre && 1 <= n && n <= 100000 && 0 <= maximum &&
                maximum <= 100000000 &&
                (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
                Zlength(xs) == n &&
                Zlength(fs) == maximum + 1 &&
                value == maximum + 1 && 0 <= i && i < n &&
                x == Znth(i, xs, 0) &&
                0 <= x && x <= maximum &&
                WormHistogram(xs, fs, 0, i) &&
                (forall (x: Z), 0 <= x && x <= maximum => 0 <= Znth(x, fs, 0) && Znth(x, fs, 0) <= i) &&
                IntArray::full(initial, n, xs) *
                IntArray::full(frequency, maximum + 1, fs) by array_length
        */
        frequency[x] = frequency[x] + 1;
        i = i + 1;
    }
    i = 0;
    value = maximum;
    /*@ Inv Assert
        exists ys fs,
            -1 <= value && value <= maximum && n == n@pre && maximum == maximum@pre &&
            initial == initial@pre && frequency == frequency@pre && 1 <= n && n <= 100000 &&
            0 <= maximum && maximum <= 100000000 &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
            0 <= i && i <= n &&
            Zlength(xs) == n &&
            Zlength(ys) == n &&
            Zlength(fs) == maximum + 1 &&
            WormSortRemaining(xs, ys, fs, i, value) &&
            (forall (x: Z), 0 <= x && x <= maximum => 0 <= Znth(x, fs, 0) && Znth(x, fs, 0) <= n) &&
            IntArray::full(initial, n, ys) *
            IntArray::full(frequency, maximum + 1, fs) by array_length
    */
    while (value >= 0) {
        /*@ Inv Assert
            exists ys fs,
                0 <= value && value <= maximum && n == n@pre && maximum == maximum@pre &&
                initial == initial@pre && frequency == frequency@pre && 1 <= n && n <= 100000 &&
                0 <= maximum && maximum <= 100000000 &&
                (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
                0 <= i && i <= n &&
                Zlength(xs) == n &&
                Zlength(ys) == n &&
                Zlength(fs) == maximum + 1 &&
                WormSortRemaining(xs, ys, fs, i, value) &&
                (forall (x: Z), 0 <= x && x <= maximum => 0 <= Znth(x, fs, 0) && Znth(x, fs, 0) <= n) &&
                IntArray::full(initial, n, ys) *
                IntArray::full(frequency, maximum + 1, fs) by array_length
        */
        while (frequency[value] > 0) {
            /*@ Assert
                exists ys fs,
                    0 <= value && value <= maximum && i < n &&
                    Znth(value, fs, 0) > 0 &&
                    n == n@pre && maximum == maximum@pre && initial == initial@pre &&
                    frequency == frequency@pre && 1 <= n && n <= 100000 && 0 <= maximum &&
                    maximum <= 100000000 &&
                    (forall (t: Z), 0 <= t && t < n =>
                        0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= maximum) &&
                    0 <= i && i <= n &&
                    Zlength(xs) == n &&
                    Zlength(ys) == n &&
                    Zlength(fs) == maximum + 1 &&
                    WormSortRemaining(xs, ys, fs, i, value) &&
                    (forall (x: Z), 0 <= x && x <= maximum =>
                        0 <= Znth(x, fs, 0) && Znth(x, fs, 0) <= n) &&
                    IntArray::full(initial, n, ys) *
                    IntArray::full(frequency, maximum + 1, fs) by array_length
            */
            initial[i] = value;
            i = i + 1;
            frequency[value] = frequency[value] - 1;
        }
        value = value - 1;
    }
}

int largest_source(int a, int b, int c)
/*@
    Require
        emp
    Ensure
        (__return == 0 && b <= a && c <= a) ||
        (__return == 1 && a <= b && c <= b) ||
        (__return == 2 && a <= c && b <= c)
*/
{
    int source = 0;
    if (b > a) {
        source = 1;
        if (c > b) {
            source = 2;
        }
    } else {
        if (c > a) {
            source = 2;
        }
    }
    return source;
}

void worm_battle(int n, int m, int q, int u, int v,
    int *initial, int *left, int *right, int *cut, int *final)
/*@ With (xs: list Z)
    Require
        1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q && q <= 200 && 0 < u && u < v &&
        v <= 1000000000 &&
        (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= 100000000) &&
        decreasing(xs) &&
        IntArray::full(initial, n, xs) *
        IntArray::undef_full(left, m) *
        IntArray::undef_full(right, m) *
        IntArray::undef_full(cut, m) *
        IntArray::undef_full(final, n + m)
    Ensure
        exists ls rs cs fs,
            WormResult(xs, q, u, v, cs, fs) &&
            IntArray::full(initial, n, xs) *
            IntArray::full(left, m, ls) *
            IntArray::full(right, m, rs) *
            IntArray::full(cut, m, cs) *
            IntArray::full(final, n + m, fs)
*/
{
    int head0 = 0;
    int head1 = 0;
    int head2 = 0;
    int tail = 0;
    int growth = 0;
    int step = 0;
    /*@ Inv Assert
        exists ls rs cs,
            n == n@pre && m == m@pre && q == q@pre && u == u@pre && v == v@pre &&
            initial == initial@pre && left == left@pre && right == right@pre && cut == cut@pre &&
            final == final@pre && 1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q &&
            q <= 200 && 0 < u && u < v && v <= 1000000000 &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= 100000000) &&
            decreasing(xs) &&
            0 <= head0 && head0 <= n && 0 <= head1 && head1 <= tail && 0 <= head2 && head2 <= tail &&
            Zlength(xs) == n &&
            Zlength(ls) == tail &&
            Zlength(rs) == tail &&
            decreasing(ls) &&
            decreasing(rs) &&
            (forall (t: Z), 0 <= t && t < tail =>
                -1400000000 <= Znth(t, ls, 0) && Znth(t, ls, 0) <= 100000000 &&
                -1400000000 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= 100000000) &&
            (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) =>
                0 <= z && z <= 1500000000) &&
            0 <= step && step <= m && tail == step && growth == step * q && 0 <= growth &&
            growth <= 1400000000 && head0 + head1 + head2 == step &&
            Zlength(cs) == step &&
            WormBirthKeys(cs, ls, rs, q, u, v) &&
            WormRun(xs, q, u, v, cs, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) &&
            (forall (t: Z), 0 <= t && t < step =>
                0 <= Znth(t, cs, 0) && Znth(t, cs, 0) <= 1500000000) &&
            (step == 0 || (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2, growth))
                => z <= Znth(step -1, cs, 0) + q)) &&
            IntArray::full(initial, n, xs) *
            IntArray::seg(left, 0, tail, ls) *
            IntArray::undef_seg(left, tail, m) *
            IntArray::seg(right, 0, tail, rs) *
            IntArray::undef_seg(right, tail, m) *
            IntArray::seg(cut, 0, step, cs) *
            IntArray::undef_seg(cut, step, m) *
            IntArray::undef_full(final, n + m) by array_length
    */
    while (step < m) {
        int a = -2000000000;
        int b = -2000000000;
        int c = -2000000000;
        if (head0 < n) {
            a = initial[head0];
        }
        if (head1 < tail) {
            b = left[head1];
        }
        if (head2 < tail) {
            c = right[head2];
        }
        /*@ Assert
            exists ls rs cs,
                step < m && -2000000000 <= a && a <= 100000000 && -2000000000 <= b &&
                b <= 100000000 && -2000000000 <= c && c <= 100000000 &&
                WormCandidates(xs, ls, rs, head0, head1, head2, a, b, c) &&
                n == n@pre && m == m@pre && q == q@pre && u == u@pre && v == v@pre &&
                initial == initial@pre && left == left@pre && right == right@pre && cut == cut@pre &&
                final == final@pre && 1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q &&
                q <= 200 && 0 < u && u < v && v <= 1000000000 &&
                (forall (t: Z), 0 <= t && t < n =>
                    0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= 100000000) &&
                decreasing(xs) &&
                0 <= head0 && head0 <= n && 0 <= head1 && head1 <= tail && 0 <= head2 &&
                head2 <= tail &&
                Zlength(xs) == n &&
                Zlength(ls) == tail &&
                Zlength(rs) == tail &&
                decreasing(ls) &&
                decreasing(rs) &&
                (forall (t: Z), 0 <= t && t < tail =>
                    -1400000000 <= Znth(t, ls, 0) && Znth(t, ls, 0) <= 100000000 &&
                    -1400000000 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= 100000000) &&
                (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) =>
                    0 <= z && z <= 1500000000) &&
                0 <= step && step <= m && tail == step && growth == step * q && 0 <= growth &&
                growth <= 1400000000 && head0 + head1 + head2 == step &&
                Zlength(cs) == step &&
                WormBirthKeys(cs, ls, rs, q, u, v) &&
                WormRun(xs, q, u, v, cs, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) &&
                (forall (t: Z), 0 <= t && t < step =>
                    0 <= Znth(t, cs, 0) && Znth(t, cs, 0) <= 1500000000) &&
                (step == 0 || (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2,
                    growth)) => z <= Znth(step -1, cs, 0) + q)) &&
                IntArray::full(initial, n, xs) *
                IntArray::seg(left, 0, tail, ls) *
                IntArray::undef_seg(left, tail, m) *
                IntArray::seg(right, 0, tail, rs) *
                IntArray::undef_seg(right, tail, m) *
                IntArray::seg(cut, 0, step, cs) *
                IntArray::undef_seg(cut, step, m) *
                IntArray::undef_full(final, n + m) by array_length
        */
        int source = largest_source(a, b, c);
        int key;
        if (source == 0) {
            key = a;
            head0 = head0 + 1;
        } else {
            if (source == 1) {
                key = b;
                head1 = head1 + 1;
            } else {
                key = c;
                head2 = head2 + 1;
            }
        }
        int length = key + growth;
        cut[step] = length;
        int first = (int)((long long)length * u / v);
        int second = length - first;
        growth = growth + q;
        left[tail] = first - growth;
        right[tail] = second - growth;
        tail = tail + 1;
        step = step + 1;
    }
    int rank = 0;
    /*@ Inv Assert
        exists ls rs cs fs,
            n == n@pre && m == m@pre && q == q@pre && u == u@pre && v == v@pre &&
            initial == initial@pre && left == left@pre && right == right@pre && cut == cut@pre &&
            final == final@pre && 1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q &&
            q <= 200 && 0 < u && u < v && v <= 1000000000 &&
            (forall (t: Z), 0 <= t && t < n => 0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= 100000000) &&
            decreasing(xs) &&
            0 <= head0 && head0 <= n && 0 <= head1 && head1 <= tail && 0 <= head2 && head2 <= tail &&
            Zlength(xs) == n &&
            Zlength(ls) == tail &&
            Zlength(rs) == tail &&
            decreasing(ls) &&
            decreasing(rs) &&
            (forall (t: Z), 0 <= t && t < tail =>
                -1400000000 <= Znth(t, ls, 0) && Znth(t, ls, 0) <= 100000000 &&
                -1400000000 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= 100000000) &&
            (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) =>
                0 <= z && z <= 1500000000) &&
            step == m && tail == m && growth == m * q && 0 <= growth && growth <= 1400000000 &&
            0 <= rank && rank <= n + m && head0 + head1 + head2 == m + rank &&
            Zlength(cs) == m &&
            Zlength(fs) == rank &&
            decreasing(fs) &&
            WormRun(xs, q, u, v, cs, app(fs, WormRemaining(xs, ls, rs, head0, head1, head2, growth))) &&
            (forall (x: Z) (y: Z), In(x, fs) && In(y, WormRemaining(xs, ls, rs, head0, head1, head2,
                growth)) => y <= x) &&
            IntArray::full(initial, n, xs) *
            IntArray::full(left, m, ls) *
            IntArray::full(right, m, rs) *
            IntArray::full(cut, m, cs) *
            IntArray::seg(final, 0, rank, fs) *
            IntArray::undef_seg(final, rank, n + m) by array_length
    */
    while (rank < n + m) {
        int a = -2000000000;
        int b = -2000000000;
        int c = -2000000000;
        if (head0 < n) {
            a = initial[head0];
        }
        if (head1 < tail) {
            b = left[head1];
        }
        if (head2 < tail) {
            c = right[head2];
        }
        /*@ Assert
            exists ls rs cs fs,
                rank < n + m && -2000000000 <= a && a <= 100000000 && -2000000000 <= b &&
                b <= 100000000 && -2000000000 <= c && c <= 100000000 &&
                WormCandidates(xs, ls, rs, head0, head1, head2, a, b, c) &&
                n == n@pre && m == m@pre && q == q@pre && u == u@pre && v == v@pre &&
                initial == initial@pre && left == left@pre && right == right@pre && cut == cut@pre &&
                final == final@pre && 1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q &&
                q <= 200 && 0 < u && u < v && v <= 1000000000 &&
                (forall (t: Z), 0 <= t && t < n =>
                    0 <= Znth(t, xs, 0) && Znth(t, xs, 0) <= 100000000) &&
                decreasing(xs) &&
                0 <= head0 && head0 <= n && 0 <= head1 && head1 <= tail && 0 <= head2 &&
                head2 <= tail &&
                Zlength(xs) == n &&
                Zlength(ls) == tail &&
                Zlength(rs) == tail &&
                decreasing(ls) &&
                decreasing(rs) &&
                (forall (t: Z), 0 <= t && t < tail =>
                    -1400000000 <= Znth(t, ls, 0) && Znth(t, ls, 0) <= 100000000 &&
                    -1400000000 <= Znth(t, rs, 0) && Znth(t, rs, 0) <= 100000000) &&
                (forall (z: Z), In(z, WormRemaining(xs, ls, rs, head0, head1, head2, growth)) =>
                    0 <= z && z <= 1500000000) &&
                step == m && tail == m && growth == m * q && 0 <= growth && growth <= 1400000000 &&
                0 <= rank && rank <= n + m && head0 + head1 + head2 == m + rank &&
                Zlength(cs) == m &&
                Zlength(fs) == rank &&
                decreasing(fs) &&
                WormRun(xs, q, u, v, cs, app(fs, WormRemaining(xs, ls, rs, head0, head1, head2,
                    growth))) &&
                (forall (x: Z) (y: Z), In(x, fs) && In(y, WormRemaining(xs, ls, rs, head0, head1, head2,
                    growth)) => y <= x) &&
                IntArray::full(initial, n, xs) *
                IntArray::full(left, m, ls) *
                IntArray::full(right, m, rs) *
                IntArray::full(cut, m, cs) *
                IntArray::seg(final, 0, rank, fs) *
                IntArray::undef_seg(final, rank, n + m) by array_length
        */
        int source = largest_source(a, b, c);
        int key;
        if (source == 0) {
            key = a;
            head0 = head0 + 1;
        } else {
            if (source == 1) {
                key = b;
                head1 = head1 + 1;
            } else {
                key = c;
                head2 = head2 + 1;
            }
        }
        final[rank] = key + growth;
        rank = rank + 1;
    }
}

void earthworms(int n, int m, int q, int u, int v, int maximum,
    int *initial, int *frequency,
    int *left, int *right, int *cut, int *final)
/*@ With (original: list Z)
    Require
        1 <= n && n <= 100000 && 0 <= m && m <= 7000000 && 0 <= q && q <= 200 && 0 < u && u < v &&
        v <= 1000000000 && 0 <= maximum && maximum <= 100000000 &&
        (forall (t: Z), 0 <= t && t < n =>
            0 <= Znth(t, original, 0) && Znth(t, original, 0) <= maximum) &&
        IntArray::full(initial, n, original) *
        IntArray::undef_full(frequency, maximum + 1) *
        IntArray::undef_full(left, m) *
        IntArray::undef_full(right, m) *
        IntArray::undef_full(cut, m) *
        IntArray::undef_full(final, n + m)
    Ensure
        exists xs fr ls rs cs fs,
            WormResult(original, q, u, v, cs, fs) &&
            IntArray::full(initial, n, xs) *
            IntArray::full(frequency, maximum + 1, fr) *
            IntArray::full(left, m, ls) *
            IntArray::full(right, m, rs) *
            IntArray::full(cut, m, cs) *
            IntArray::full(final, n + m, fs)
*/
{
    sort_worms(n, maximum, initial, frequency);
    worm_battle(n, m, q, u, v, initial, left, right, cut, final);
}
