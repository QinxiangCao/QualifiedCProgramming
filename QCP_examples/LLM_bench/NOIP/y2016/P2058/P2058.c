/*@ Extern
      (Pre : Z -> Z -> list Z -> list Z -> list Z -> list Z -> Prop)
      (Spec : list Z -> list Z -> list Z -> list Z -> Prop)
      (HarborAnswers : list Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (CountryWindow : list Z -> list Z -> Z -> Z -> Z -> Prop)
*/
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2058.harbor_lib */

void harbor(int n, int total, int *ship_time, int *ship_end,
            int *passenger_time, int *country, int *frequency, int *answer)
/*@ With (st : list Z) (se : list Z) (pt : list Z) (co : list Z)
    Require 1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
      Pre(n, total, st, se, pt, co) &&
      (forall (b : Z), 0 <= b && b < n =>
        1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
      (forall (p : Z), 0 <= p && p < total =>
        1 <= Znth(p, pt, 0) && Znth(p, pt, 0) <= 1000000000 &&
        1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
      (forall (b : Z), 0 <= b && b <= n =>
        0 <= Znth(b, se, 0) && Znth(b, se, 0) <= total) &&
      IntArray::full(ship_time, n, st) *
      IntArray::full(ship_end, n + 1, se) *
      IntArray::full(passenger_time, total, pt) *
      IntArray::full(country, total, co) *
      IntArray::undef_full(frequency, 100001) *
      IntArray::undef_full(answer, n)
    Ensure exists fl al,
      Spec(st, pt, co, al) &&
      IntArray::full(ship_time, n, st) *
      IntArray::full(ship_end, n + 1, se) *
      IntArray::full(passenger_time, total, pt) *
      IntArray::full(country, total, co) *
      IntArray::full(frequency, 100001, fl) *
      IntArray::full(answer, n, al)
*/
{
    int c = 0;
    /*@ Inv Assert exists fl,
      n == n@pre && total == total@pre &&
      ship_time == ship_time@pre && ship_end == ship_end@pre &&
      passenger_time == passenger_time@pre && country == country@pre &&
      frequency == frequency@pre && answer == answer@pre &&
      1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
      Pre(n, total, st, se, pt, co) &&
      0 <= c && c <= 100001 &&
      (forall (j : Z), 0 <= j && j < c => Znth(j, fl, 0) == 0) &&
      IntArray::full(ship_time, n, st) *
      IntArray::full(ship_end, n + 1, se) *
      IntArray::full(passenger_time, total, pt) *
      IntArray::full(country, total, co) *
      IntArray::seg(frequency, 0, c, fl) *
      IntArray::undef_seg(frequency, c, 100001) *
      IntArray::undef_full(answer, n)
        by array_length
    */
    while (c <= 100000) {
        frequency[c] = 0;
        c = c + 1;
    }
    int boat = 0;
    int head = 0;
    int tail = 0;
    int distinct = 0;
    /*@ Inv Assert exists fl al,
      n == n@pre && total == total@pre &&
      ship_time == ship_time@pre && ship_end == ship_end@pre &&
      passenger_time == passenger_time@pre && country == country@pre &&
      frequency == frequency@pre && answer == answer@pre &&
      1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
      c == 100001 && Pre(n, total, st, se, pt, co) &&
      (forall (p : Z), 0 <= p && p < total =>
        1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
      (forall (b : Z), 0 <= b && b < n =>
        1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
      0 <= boat && boat <= n && 0 <= head && head <= tail && tail <= total &&
      tail == Znth(boat, se, 0) &&
      0 <= distinct && distinct <= tail - head &&
      CountryWindow(co, fl, head, tail, distinct) &&
      (forall (j : Z), 0 <= j && j <= 100000 =>
        0 <= Znth(j, fl, 0) && Znth(j, fl, 0) <= tail - head) &&
      (boat == 0 => head == 0) &&
      (0 < boat => (forall (p : Z), 0 <= p && p < head =>
        Znth(p, pt, 0) <= Znth(boat - 1, st, 0) - 86400)) &&
      HarborAnswers(st, pt, co, al, boat) &&
      IntArray::full(ship_time, n, st) *
      IntArray::full(ship_end, n + 1, se) *
      IntArray::full(passenger_time, total, pt) *
      IntArray::full(country, total, co) *
      IntArray::full(frequency, 100001, fl) *
      IntArray::seg(answer, 0, boat, al) *
      IntArray::undef_seg(answer, boat, n)
        by array_length
    */
    while (boat < n) {
        int limit = ship_end[boat + 1];
        /*@ Inv Assert exists fl al,
          n == n@pre && total == total@pre &&
          ship_time == ship_time@pre && ship_end == ship_end@pre &&
          passenger_time == passenger_time@pre && country == country@pre &&
          frequency == frequency@pre && answer == answer@pre &&
          1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
          c == 100001 && Pre(n, total, st, se, pt, co) &&
          (forall (p : Z), 0 <= p && p < total =>
            1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
          (forall (b : Z), 0 <= b && b < n =>
            1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
          0 <= boat && boat < n && 0 <= head && head <= tail &&
          Znth(boat, se, 0) <= tail && tail <= limit && limit <= total &&
          limit == Znth(boat + 1, se, 0) &&
          0 <= distinct && distinct <= tail - head &&
          CountryWindow(co, fl, head, tail, distinct) &&
          (forall (j : Z), 0 <= j && j <= 100000 =>
            0 <= Znth(j, fl, 0) && Znth(j, fl, 0) <= tail - head) &&
          (forall (p : Z), 0 <= p && p < head =>
            Znth(p, pt, 0) <= Znth(boat, st, 0) - 86400) &&
          HarborAnswers(st, pt, co, al, boat) &&
          IntArray::full(ship_time, n, st) *
          IntArray::full(ship_end, n + 1, se) *
          IntArray::full(passenger_time, total, pt) *
          IntArray::full(country, total, co) *
          IntArray::full(frequency, 100001, fl) *
          IntArray::seg(answer, 0, boat, al) *
          IntArray::undef_seg(answer, boat, n)
        by array_length
        */
        while (tail < limit) {
            int nation = country[tail];
        /*@ Assert exists fl al,
          tail < limit && 1 <= nation && nation <= 100000 &&
          nation == Znth(tail, co, 0) &&
          n == n@pre && total == total@pre &&
          ship_time == ship_time@pre && ship_end == ship_end@pre &&
          passenger_time == passenger_time@pre && country == country@pre &&
          frequency == frequency@pre && answer == answer@pre &&
          1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
          c == 100001 && Pre(n, total, st, se, pt, co) &&
          (forall (p : Z), 0 <= p && p < total =>
            1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
          (forall (b : Z), 0 <= b && b < n =>
            1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
          0 <= boat && boat < n && 0 <= head && head <= tail &&
          Znth(boat, se, 0) <= tail && tail <= limit && limit <= total &&
          limit == Znth(boat + 1, se, 0) &&
          0 <= distinct && distinct <= tail - head &&
          CountryWindow(co, fl, head, tail, distinct) &&
          (forall (j : Z), 0 <= j && j <= 100000 =>
            0 <= Znth(j, fl, 0) && Znth(j, fl, 0) <= tail - head) &&
          (forall (p : Z), 0 <= p && p < head =>
            Znth(p, pt, 0) <= Znth(boat, st, 0) - 86400) &&
          HarborAnswers(st, pt, co, al, boat) &&
          IntArray::full(ship_time, n, st) *
          IntArray::full(ship_end, n + 1, se) *
          IntArray::full(passenger_time, total, pt) *
          IntArray::full(country, total, co) *
          IntArray::full(frequency, 100001, fl) *
          IntArray::seg(answer, 0, boat, al) *
          IntArray::undef_seg(answer, boat, n)
        by array_length
        */
            if (frequency[nation] == 0) {
                distinct = distinct + 1;
            }
            frequency[nation] = frequency[nation] + 1;
            tail = tail + 1;
        }
        int threshold = ship_time[boat] - 86400;
        /*@ Inv Assert exists fl al,
          n == n@pre && total == total@pre &&
          ship_time == ship_time@pre && ship_end == ship_end@pre &&
          passenger_time == passenger_time@pre && country == country@pre &&
          frequency == frequency@pre && answer == answer@pre &&
          1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
          c == 100001 && Pre(n, total, st, se, pt, co) &&
          (forall (p : Z), 0 <= p && p < total =>
            1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
          (forall (b : Z), 0 <= b && b < n =>
            1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
          0 <= boat && boat < n && 0 <= head && head <= tail && tail <= total &&
          tail == Znth(boat + 1, se, 0) && limit == tail &&
          threshold == Znth(boat, st, 0) - 86400 &&
          -86399 <= threshold && threshold <= 999913600 &&
          0 <= distinct && distinct <= tail - head &&
          CountryWindow(co, fl, head, tail, distinct) &&
          (forall (j : Z), 0 <= j && j <= 100000 =>
            0 <= Znth(j, fl, 0) && Znth(j, fl, 0) <= tail - head) &&
          (forall (p : Z), 0 <= p && p < head => Znth(p, pt, 0) <= threshold) &&
          HarborAnswers(st, pt, co, al, boat) &&
          IntArray::full(ship_time, n, st) *
          IntArray::full(ship_end, n + 1, se) *
          IntArray::full(passenger_time, total, pt) *
          IntArray::full(country, total, co) *
          IntArray::full(frequency, 100001, fl) *
          IntArray::seg(answer, 0, boat, al) *
          IntArray::undef_seg(answer, boat, n)
        by array_length
        */
        while (head < tail && passenger_time[head] <= threshold) {
            int nation = country[head];
        /*@ Assert exists fl al,
          head < tail && Znth(head, pt, 0) <= threshold &&
          1 <= nation && nation <= 100000 && nation == Znth(head, co, 0) &&
          n == n@pre && total == total@pre &&
          ship_time == ship_time@pre && ship_end == ship_end@pre &&
          passenger_time == passenger_time@pre && country == country@pre &&
          frequency == frequency@pre && answer == answer@pre &&
          1 <= n && n <= 100000 && 0 <= total && total <= 300000 &&
          c == 100001 && Pre(n, total, st, se, pt, co) &&
          (forall (p : Z), 0 <= p && p < total =>
            1 <= Znth(p, co, 0) && Znth(p, co, 0) <= 100000) &&
          (forall (b : Z), 0 <= b && b < n =>
            1 <= Znth(b, st, 0) && Znth(b, st, 0) <= 1000000000) &&
          0 <= boat && boat < n && 0 <= head && head <= tail && tail <= total &&
          tail == Znth(boat + 1, se, 0) && limit == tail &&
          threshold == Znth(boat, st, 0) - 86400 &&
          -86399 <= threshold && threshold <= 999913600 &&
          0 <= distinct && distinct <= tail - head &&
          CountryWindow(co, fl, head, tail, distinct) &&
          (forall (j : Z), 0 <= j && j <= 100000 =>
            0 <= Znth(j, fl, 0) && Znth(j, fl, 0) <= tail - head) &&
          (forall (p : Z), 0 <= p && p < head => Znth(p, pt, 0) <= threshold) &&
          HarborAnswers(st, pt, co, al, boat) &&
          IntArray::full(ship_time, n, st) *
          IntArray::full(ship_end, n + 1, se) *
          IntArray::full(passenger_time, total, pt) *
          IntArray::full(country, total, co) *
          IntArray::full(frequency, 100001, fl) *
          IntArray::seg(answer, 0, boat, al) *
          IntArray::undef_seg(answer, boat, n)
        by array_length
        */
            frequency[nation] = frequency[nation] - 1;
            if (frequency[nation] == 0) {
                distinct = distinct - 1;
            }
            head = head + 1;
        }
        answer[boat] = distinct;
        boat = boat + 1;
    }
}
