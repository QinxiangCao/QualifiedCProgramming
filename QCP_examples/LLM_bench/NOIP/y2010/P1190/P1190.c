/*@ Extern
      (WaterQueueSpec : list Z -> Z -> Z -> Prop)
      (WaterQueuePrefix : list Z -> Z -> Z -> list Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1190.water_queue_lib */
/* Logical declarations end here; function contracts follow. */

int water_queue(int *water, int n, int m, int *finish)
/*@ With (w : list Z)
    Require
      1 <= n && n <= 10000 && 1 <= m && m <= 100 && m <= n &&
      (forall (i : Z), 0 <= i && i < n =>
        1 <= Znth(i, w, 0) && Znth(i, w, 0) <= 100) &&
      IntArray::full(water, n, w) * IntArray::undef_full(finish, m)
    Ensure exists f,
      WaterQueueSpec(w, m, __return) &&
      IntArray::full(water, n, w) * IntArray::full(finish, m, f)
*/
{
    int tap = 0;
    /*@ Inv Assert exists z,
        water == water@pre && n == n@pre && m == m@pre && finish == finish@pre &&
        1 <= n && n <= 10000 && 1 <= m && m <= 100 && m <= n &&
        0 <= tap && tap <= m &&
        (forall (i : Z), 0 <= i && i < n =>
          1 <= Znth(i, w, 0) && Znth(i, w, 0) <= 100) &&
        (forall (k : Z), 0 <= k && k < tap => Znth(k, z, 0) == 0) &&
        IntArray::full(water, n, w) *
        IntArray::seg(finish, 0, tap, z) * IntArray::undef_seg(finish, tap, m)
        by array_length
    */
    while (tap < m) {
        finish[tap] = 0;
        tap = tap + 1;
    }
    int student = 0;
    /*@ Inv Assert exists f,
        water == water@pre && n == n@pre && m == m@pre && finish == finish@pre &&
        1 <= n && n <= 10000 && 1 <= m && m <= 100 && m <= n &&
        0 <= student && student <= n && tap == m &&
        (forall (i : Z), 0 <= i && i < n =>
          1 <= Znth(i, w, 0) && Znth(i, w, 0) <= 100) &&
        (forall (k : Z), 0 <= k && k < m =>
          0 <= Znth(k, f, 0) && Znth(k, f, 0) <= 100 * student) &&
        WaterQueuePrefix(w, m, student, f) &&
        IntArray::full(water, n, w) * IntArray::full(finish, m, f)
        by array_length
    */
    while (student < n) {
        int best = 0;
        tap = 1;
        /*@ Inv Assert exists f,
            water == water@pre && n == n@pre && m == m@pre && finish == finish@pre &&
            1 <= n && n <= 10000 && 1 <= m && m <= 100 && m <= n &&
            0 <= student && student < n && 1 <= tap && tap <= m &&
            0 <= best && best < tap &&
            (forall (i : Z), 0 <= i && i < n =>
              1 <= Znth(i, w, 0) && Znth(i, w, 0) <= 100) &&
            (forall (k : Z), 0 <= k && k < m =>
              0 <= Znth(k, f, 0) && Znth(k, f, 0) <= 100 * student) &&
            (forall (k : Z), 0 <= k && k < tap =>
              Znth(best, f, 0) <= Znth(k, f, 0)) &&
            WaterQueuePrefix(w, m, student, f) &&
            IntArray::full(water, n, w) * IntArray::full(finish, m, f)
            by array_length
        */
        while (tap < m) {
            if (finish[tap] < finish[best]) {
                best = tap;
            }
            tap = tap + 1;
        }
        finish[best] = finish[best] + water[student];
        student = student + 1;
    }
    int answer = 0;
    tap = 0;
    /*@ Inv Assert exists f,
        water == water@pre && n == n@pre && m == m@pre && finish == finish@pre &&
        1 <= n && n <= 10000 && 1 <= m && m <= 100 && m <= n &&
        0 <= tap && tap <= m && student == n &&
        0 <= answer && answer <= 100 * n &&
        (forall (i : Z), 0 <= i && i < n =>
          1 <= Znth(i, w, 0) && Znth(i, w, 0) <= 100) &&
        (forall (k : Z), 0 <= k && k < m =>
          0 <= Znth(k, f, 0) && Znth(k, f, 0) <= 100 * n) &&
        (forall (k : Z), 0 <= k && k < tap => Znth(k, f, 0) <= answer) &&
        (answer == 0 || exists (k : Z),
          0 <= k && k < tap && answer == Znth(k, f, 0)) &&
        WaterQueuePrefix(w, m, n, f) &&
        IntArray::full(water, n, w) * IntArray::full(finish, m, f)
        by array_length
    */
    while (tap < m) {
        if (finish[tap] > answer) {
            answer = finish[tap];
        }
        tap = tap + 1;
    }
    return answer /*@ by array_length */;
}
