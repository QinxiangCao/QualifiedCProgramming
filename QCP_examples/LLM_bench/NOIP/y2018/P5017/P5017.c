/* Typed integer sorting reused from the repository quicksort_lomuto_index source (2026-09-15). */
/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5017.bus_lib */
/*@ Extern
      (MinimumWaiting : list Z -> Z -> Z -> Prop)
      (Permutation : list Z -> list Z -> Prop)
      (increasing : list Z -> Prop)
      (same_outside_range : list Z -> list Z -> Z -> Z -> Prop)
      (partitioned_at : list Z -> Z -> Z -> Z -> Prop)
      (range_nondecreasing : list Z -> Z -> Z -> Prop)
      (DepartureCandidates : list Z -> Z -> list Z)
      (DepartureEventsCover : list Z -> Z -> list Z -> Z -> Prop)
      (HullCoefficientsBounded : list Z -> list Z -> Z -> Prop)
      (ArrivalPrefixSums : list Z -> list Z -> Z -> Prop)
      (Zrange : Z -> Z -> list Z)
      (NoDup : list Z -> Prop)
      (In : Z -> list Z -> Prop)
      (StudentsBy : list Z -> Z -> list Z)
      (DepartureTable : list Z -> Z -> list Z -> list Z -> list Z -> Z -> Prop)
      (HullEnvelope : list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Prop)
      (BestCompletedDeparture : list Z -> Z -> list Z -> Z -> Z -> Prop)
      (last : list Z -> Z -> Z)
 */
void swap(int *arr, int i, int j)
/*@ With (n : Z) (l : list Z)
    Require 1 <= n && n <= 50000 &&
            Zlength(l) <= n && n <= Zlength(l) &&
            0 <= i && i < n && 0 <= j && j < n &&
            IntArray::full(arr, n, l)
    Ensure Zlength(replace_Znth(j, Znth(i, l, 0),
      replace_Znth(i, Znth(j, l, 0), l))) == n &&
      IntArray::full(arr, n,
      replace_Znth(j, Znth(i, l, 0), replace_Znth(i, Znth(j, l, 0), l)))
 */
{
  int tmp = arr[i];
  arr[i] = arr[j];
  arr[j] = tmp;
}

int partition(int *arr, int n, int low, int high)
/*@ With (l : list Z)
    Require 1 <= n && n <= 50000 && Zlength(l) == n &&
            0 <= low && low <= high && high < n &&
            IntArray::full(arr, n, l)
    Ensure low <= __return && __return <= high &&
      exists final_l,
        Zlength(final_l) == n && Permutation(l, final_l) &&
        same_outside_range(l, final_l, low, high) &&
        partitioned_at(final_l, low, high, __return) &&
        IntArray::full(arr, n, final_l)
 */
{
  int pivot = arr[high];
  int i = low - 1;
  /*@ Inv Assert
        exists current,
          arr == arr@pre && n == n@pre &&
          low == low@pre && high == high@pre &&
          Zlength(l) == n && Zlength(current) == n &&
          1 <= n && n <= 50000 &&
          0 <= low && low <= high && high < n &&
          low - 1 <= i && i < j && j <= high &&
          pivot == Znth(high, l, 0) &&
          Znth(high, current, 0) == pivot &&
          Permutation(l, current) &&
          same_outside_range(l, current, low, high) &&
          (forall (k : Z), low <= k && k <= i =>
            Znth(k, current, 0) <= pivot) &&
          (forall (k : Z), i < k && k < j =>
            pivot < Znth(k, current, 0)) &&
          IntArray::full(arr, n, current)
   */
  for (int j = low; j < high; j++) {
    if (arr[j] <= pivot) {
      i++;
      swap(arr, i, j);
    }
  }

  swap(arr, i + 1, high);
  return i + 1 ;
}

void quicksort_range(int *arr, int n, int left, int right)
/*@ With (l : list Z)
    Require 1 <= n && n <= 50000 && Zlength(l) == n &&
            0 <= left && left <= n &&
            -1 <= right && right < n &&
            IntArray::full(arr, n, l)
    Ensure exists final_l,
      Zlength(final_l) == n && Permutation(l, final_l) &&
      same_outside_range(l, final_l, left, right) &&
      range_nondecreasing(final_l, left, right) &&
      IntArray::full(arr, n, final_l)
 */
{
  if (left < right) {
    int p = partition(arr, n, left, right);
    if (p > left) {
      quicksort_range(arr, n, left, p - 1);
    }
    if (p < right) {
      quicksort_range(arr, n, p + 1, right);
    }
  }
  return ;
}

void quicksort(int *arr, int n)
/*@ With (l : list Z)
    Require 1 <= n && n <= 50000 && Zlength(l) == n && IntArray::full(arr, n, l)
    Ensure exists final_l,
      Zlength(final_l) == n && Permutation(l, final_l) && increasing(final_l) &&
      IntArray::full(arr, n, final_l)
 */
{
  quicksort_range(arr, n, 0, n - 1);
  return ;
}

long long line_value(long long line_slope, long long line_intercept, int time)
/*@ Require -500 <= line_slope && line_slope <= 0 &&
            0 <= line_intercept && line_intercept <= 4000000000 &&
            0 <= time && time <= 4000099
    Ensure __return == line_slope * time + line_intercept
 */
{
    return line_slope * time + line_intercept;
}

int obsolete(long long a_slope, long long a_intercept,
             long long b_slope, long long b_intercept,
             long long c_slope, long long c_intercept)
/*@ Require -500 <= a_slope && a_slope <= 0 &&
            -500 <= b_slope && b_slope <= 0 &&
            -500 <= c_slope && c_slope <= 0 &&
            0 <= a_intercept && a_intercept <= 4000000000 &&
            0 <= b_intercept && b_intercept <= 4000000000 &&
            0 <= c_intercept && c_intercept <= 4000000000
    Ensure (__return == 1 &&
              (b_intercept - a_intercept) * (b_slope - c_slope) >=
              (c_intercept - b_intercept) * (a_slope - b_slope)) ||
           (__return == 0 &&
              (b_intercept - a_intercept) * (b_slope - c_slope) <
              (c_intercept - b_intercept) * (a_slope - b_slope))
 */
{
    return (b_intercept - a_intercept) * (b_slope - c_slope) >=
           (c_intercept - b_intercept) * (a_slope - b_slope);
}

long long minimum_waiting_with_workspace(
    int n, int duration, int arrival[], int times[], long long dp[],
    long long prefix_sum[], int served[],
    long long hull_slope[], long long hull_intercept[])
/*@ With (arrivals : list Z)
    Require 1 <= n && n <= 500 && Zlength(arrivals) == n &&
            1 <= duration && duration <= 100 &&
            (forall (student : Z), 0 <= student && student < n =>
              0 <= Znth(student, arrivals, 0) &&
              Znth(student, arrivals, 0) <= 4000000) &&
            IntArray::full(arrival, n, arrivals) *
            IntArray::undef_full(times, n * duration) *
            Int64Array::undef_full(dp, n * duration) *
            Int64Array::undef_full(prefix_sum, n + 1) *
            IntArray::undef_full(served, n * duration) *
            Int64Array::undef_full(hull_slope, n * duration + 1) *
            Int64Array::undef_full(hull_intercept, n * duration + 1)
    Ensure exists final_arrivals,
            MinimumWaiting(arrivals, duration, __return) &&
            Permutation(arrivals, final_arrivals) &&
            IntArray::full(arrival, n, final_arrivals) *
            IntArray::undef_full(times, n * duration) *
            Int64Array::undef_full(dp, n * duration) *
            Int64Array::undef_full(prefix_sum, n + 1) *
            IntArray::undef_full(served, n * duration) *
            Int64Array::undef_full(hull_slope, n * duration + 1) *
            Int64Array::undef_full(hull_intercept, n * duration + 1)
 */
{
    quicksort(arrival, n);
    prefix_sum[0] = 0;
    int count = 0;
    /*@ Inv Assert
          exists ordered sums generated,
            Zlength(ordered) == n &&
            Zlength(sums) == i + 1 &&
            Zlength(generated) == count &&
            arrival == arrival@pre && n == n@pre && duration == duration@pre &&
            times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
            served == served@pre && hull_slope == hull_slope@pre &&
            hull_intercept == hull_intercept@pre &&
            1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
            0 <= i && i <= n && count == i * duration &&
            Permutation(arrivals, ordered) && increasing(ordered) &&
            (forall (k : Z), 0 <= k && k < n =>
              0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
            ArrivalPrefixSums(ordered, sums, i) &&
            generated == DepartureCandidates(sublist(0, i, ordered), duration) &&
            IntArray::full(arrival, n, ordered) *
            Int64Array::seg(prefix_sum, 0, i + 1, sums) *
            Int64Array::undef_seg(prefix_sum, i + 1, n + 1) *
            IntArray::seg(times, 0, count, generated) *
            IntArray::undef_seg(times, count, n * duration) *
            Int64Array::undef_full(dp, n * duration) *
            IntArray::undef_full(served, n * duration) *
            Int64Array::undef_full(hull_slope, n * duration + 1) *
            Int64Array::undef_full(hull_intercept, n * duration + 1)
     */
    for (int i = 0; i < n; ++i) {
        prefix_sum[i + 1] = prefix_sum[i] + arrival[i];
        /*@ Inv Assert
              exists ordered sums generated,
                Zlength(ordered) == n &&
                Zlength(sums) == i + 2 &&
                Zlength(generated) == count &&
                arrival == arrival@pre && n == n@pre && duration == duration@pre &&
                times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
                served == served@pre && hull_slope == hull_slope@pre &&
                hull_intercept == hull_intercept@pre &&
                1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
                0 <= i && i < n && 0 <= delay && delay <= duration &&
                count == i * duration + delay &&
                0 <= count && count <= n * duration &&
                (delay < duration => count < n * duration) &&
                Permutation(arrivals, ordered) && increasing(ordered) &&
                (forall (k : Z), 0 <= k && k < n =>
                  0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
                ArrivalPrefixSums(ordered, sums, i + 1) &&
                generated == app(DepartureCandidates(sublist(0, i, ordered), duration),
                  Zrange(Znth(i, ordered, 0), Znth(i, ordered, 0) + delay)) &&
                IntArray::full(arrival, n, ordered) *
                Int64Array::seg(prefix_sum, 0, i + 2, sums) *
                Int64Array::undef_seg(prefix_sum, i + 2, n + 1) *
                IntArray::seg(times, 0, count, generated) *
                IntArray::undef_seg(times, count, n * duration) *
                Int64Array::undef_full(dp, n * duration) *
                IntArray::undef_full(served, n * duration) *
                Int64Array::undef_full(hull_slope, n * duration + 1) *
                Int64Array::undef_full(hull_intercept, n * duration + 1)
         */
        for (int delay = 0; delay < duration; ++delay) {
            times[count] = arrival[i] + delay;
            ++count;
        }
    }
    /*@ Assert
          exists ordered sums generated,
            Zlength(ordered) == n &&
            Zlength(sums) == n + 1 &&
            Zlength(generated) == count &&
            arrival == arrival@pre && n == n@pre && duration == duration@pre &&
            times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
            served == served@pre && hull_slope == hull_slope@pre &&
            hull_intercept == hull_intercept@pre &&
            1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
            count == n * duration && 1 <= count && count <= 50000 &&
            Permutation(arrivals, ordered) && increasing(ordered) &&
            (forall (k : Z), 0 <= k && k < n =>
              0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
            ArrivalPrefixSums(ordered, sums, n) &&
            generated == DepartureCandidates(ordered, duration) &&
            IntArray::full(arrival, n, ordered) *
            Int64Array::seg(prefix_sum, 0, n + 1, sums) *
            Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
            IntArray::full(times, count, generated) *
            IntArray::undef_seg(times, count, n * duration) *
            Int64Array::undef_full(dp, n * duration) *
            IntArray::undef_full(served, n * duration) *
            Int64Array::undef_full(hull_slope, n * duration + 1) *
            Int64Array::undef_full(hull_intercept, n * duration + 1)
     */
    quicksort(times, count);
    int unique = 0;
    /*@ Inv Assert
          exists ordered sums sorted_times current_times,
            Zlength(ordered) == n &&
            Zlength(sums) == n + 1 &&
            Zlength(current_times) == count &&
            arrival == arrival@pre && n == n@pre && duration == duration@pre &&
            times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
            served == served@pre && hull_slope == hull_slope@pre &&
            hull_intercept == hull_intercept@pre &&
            1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
            count == n * duration && 0 <= i && i <= count &&
            0 <= unique && unique <= i &&
            Zlength(sorted_times) == count && increasing(sorted_times) &&
            Permutation(arrivals, ordered) && increasing(ordered) &&
            Permutation(DepartureCandidates(ordered, duration), sorted_times) &&
            (forall (k : Z), 0 <= k && k < n =>
              0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
            ArrivalPrefixSums(ordered, sums, n) &&
            NoDup(sublist(0, unique, current_times)) &&
            increasing(sublist(0, unique, current_times)) &&
            (forall (candidate : Z),
              In(candidate, sublist(0, unique, current_times)) <=>
              In(candidate, sublist(0, i, sorted_times))) &&
            sublist(i, count, current_times) == sublist(i, count, sorted_times) &&
            (0 < i => Znth(i - 1, current_times, 0) == Znth(i - 1, sorted_times, 0)) &&
            IntArray::full(arrival, n, ordered) *
            Int64Array::seg(prefix_sum, 0, n + 1, sums) *
            Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
            IntArray::full(times, count, current_times) *
            IntArray::undef_seg(times, count, n * duration) *
            Int64Array::undef_full(dp, n * duration) *
            IntArray::undef_full(served, n * duration) *
            Int64Array::undef_full(hull_slope, n * duration + 1) *
            Int64Array::undef_full(hull_intercept, n * duration + 1)
     */
    for (int i = 0; i < count; ++i)
        if (i == 0 || times[i] != times[i - 1]) {
            times[unique] = times[i];
            ++unique;
        }
    int head = 0, tail = 1, eligible = 0, passengers = 0;
    hull_slope[0] = 0;
    hull_intercept[0] = 0;
    long long answer = 2000000000000000000LL;
    /*@ Inv Assert
          exists ordered sums event_storage costs boarded slopes intercepts,
            Zlength(ordered) == n &&
            Zlength(sums) == n + 1 &&
            Zlength(event_storage) == count &&
            Zlength(costs) == i &&
            Zlength(boarded) == i &&
            Zlength(slopes) == tail &&
            Zlength(intercepts) == tail &&
            arrival == arrival@pre && n == n@pre && duration == duration@pre &&
            times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
            served == served@pre && hull_slope == hull_slope@pre &&
            hull_intercept == hull_intercept@pre &&
            1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
            count == n * duration && 1 <= count && count <= 50000 &&
            1 <= unique && unique <= count &&
            Permutation(arrivals, ordered) && increasing(ordered) &&
            (forall (k : Z), 0 <= k && k < n =>
              0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
            NoDup(sublist(0, unique, event_storage)) &&
            increasing(sublist(0, unique, event_storage)) &&
            DepartureEventsCover(ordered, duration, event_storage, unique) &&
            (forall (event : Z), 0 <= event && event < unique =>
              0 <= Znth(event, event_storage, 0) && Znth(event, event_storage, 0) <= 4000099) &&
            ArrivalPrefixSums(ordered, sums, n) &&
            DepartureTable(ordered, duration, event_storage, costs, boarded, i) &&
            BestCompletedDeparture(ordered, duration, event_storage, i, answer) &&
            0 <= answer && answer <= 2000000000000000000 &&
            0 <= i && i <= unique && 0 <= eligible && eligible <= i &&
            0 <= head && head < tail && tail <= eligible + 1 && tail <= n * duration + 1 &&
            0 <= passengers && passengers <= n &&
            passengers == Zlength(StudentsBy(ordered, last(sublist(0, i, event_storage), -1))) &&
            (forall (event : Z), 0 <= event && event < eligible =>
              Znth(event, event_storage, 0) <= last(sublist(0, i, event_storage), -1) - duration) &&
            HullEnvelope(costs, boarded, sums, slopes, intercepts, nil, nil,
              eligible, head, tail, last(sublist(0, i, event_storage), -1)) &&
            IntArray::full(arrival, n, ordered) *
            Int64Array::seg(prefix_sum, 0, n + 1, sums) *
            Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
            IntArray::full(times, count, event_storage) *
            IntArray::undef_seg(times, count, n * duration) *
            Int64Array::seg(dp, 0, i, costs) *
            Int64Array::undef_seg(dp, i, n * duration) *
            IntArray::seg(served, 0, i, boarded) *
            IntArray::undef_seg(served, i, n * duration) *
            Int64Array::seg(hull_slope, 0, tail, slopes) *
            Int64Array::undef_seg(hull_slope, tail, n * duration + 1) *
            Int64Array::seg(hull_intercept, 0, tail, intercepts) *
            Int64Array::undef_seg(hull_intercept, tail, n * duration + 1)
     */
    for (int i = 0; i < unique; ++i) {
        int time = times[i];
        /*@ Inv Assert
              exists ordered sums event_storage costs boarded slopes intercepts,
                Zlength(ordered) == n &&
                Zlength(sums) == n + 1 &&
                Zlength(event_storage) == count &&
                Zlength(costs) == i &&
                Zlength(boarded) == i &&
                Zlength(slopes) == tail &&
                Zlength(intercepts) == tail &&
                arrival == arrival@pre && n == n@pre && duration == duration@pre &&
                times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
                served == served@pre && hull_slope == hull_slope@pre &&
                hull_intercept == hull_intercept@pre &&
                1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
                count == n * duration && 1 <= count && count <= 50000 &&
                1 <= unique && unique <= count &&
                Permutation(arrivals, ordered) && increasing(ordered) &&
                (forall (k : Z), 0 <= k && k < n =>
                  0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
                NoDup(sublist(0, unique, event_storage)) &&
                increasing(sublist(0, unique, event_storage)) &&
                DepartureEventsCover(ordered, duration, event_storage, unique) &&
                (forall (event : Z), 0 <= event && event < unique =>
                  0 <= Znth(event, event_storage, 0) && Znth(event, event_storage, 0) <= 4000099) &&
                ArrivalPrefixSums(ordered, sums, n) &&
                DepartureTable(ordered, duration, event_storage, costs, boarded, i) &&
                BestCompletedDeparture(ordered, duration, event_storage, i, answer) &&
                0 <= answer && answer <= 2000000000000000000 &&
                0 <= i && i < unique && 0 <= eligible && eligible <= i &&
                time == Znth(i, event_storage, 0) && 0 <= time && time <= 4000099 &&
                0 <= head && head < tail && tail <= eligible + 1 && tail <= n * duration + 1 &&
                0 <= passengers && passengers <= n &&
                passengers == Zlength(StudentsBy(ordered, last(sublist(0, i, event_storage), -1))) &&
                (forall (done_event : Z), 0 <= done_event && done_event < i =>
                  1 <= Znth(done_event, boarded, 0) && Znth(done_event, boarded, 0) <= n &&
                  0 <= Znth(done_event, costs, 0) && Znth(done_event, costs, 0) <= 2000049500) &&
                (eligible == i ||
                  (0 <= boarded[eligible - 0] && boarded[eligible - 0] <= n)) &&
                (forall (event : Z), 0 <= event && event < eligible =>
                  Znth(event, event_storage, 0) <= time - duration) &&
                HullEnvelope(costs, boarded, sums, slopes, intercepts, nil, nil, eligible, head, tail, time) &&
                IntArray::full(arrival, n, ordered) *
                Int64Array::seg(prefix_sum, 0, n + 1, sums) *
                Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
                IntArray::full(times, count, event_storage) *
                IntArray::undef_seg(times, count, n * duration) *
                Int64Array::seg(dp, 0, i, costs) *
                Int64Array::undef_seg(dp, i, n * duration) *
                IntArray::seg(served, 0, i, boarded) *
                IntArray::undef_seg(served, i, n * duration) *
                Int64Array::seg(hull_slope, 0, tail, slopes) *
                Int64Array::undef_seg(hull_slope, tail, n * duration + 1) *
                Int64Array::seg(hull_intercept, 0, tail, intercepts) *
                Int64Array::undef_seg(hull_intercept, tail, n * duration + 1)
         */
        while (eligible < i && times[eligible] <= time - duration) {
            long long line_slope = -served[eligible];
            long long line_intercept = dp[eligible] + prefix_sum[served[eligible]];
            ++eligible;
            if (tail > head && hull_slope[tail - 1] == line_slope) {
                if (hull_intercept[tail - 1] <= line_intercept) continue;
                --tail;
            }
            /*@ Inv Assert
                  exists ordered sums event_storage costs boarded slopes intercepts,
                    Zlength(ordered) == n &&
                    Zlength(sums) == n + 1 &&
                    Zlength(event_storage) == count &&
                    Zlength(costs) == i &&
                    Zlength(boarded) == i &&
                    Zlength(slopes) == tail &&
                    Zlength(intercepts) == tail &&
                    arrival == arrival@pre && n == n@pre && duration == duration@pre &&
                    times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
                    served == served@pre && hull_slope == hull_slope@pre &&
                    hull_intercept == hull_intercept@pre &&
                    1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
                    count == n * duration && 1 <= count && count <= 50000 &&
                    1 <= unique && unique <= count &&
                    Permutation(arrivals, ordered) && increasing(ordered) &&
                    (forall (k : Z), 0 <= k && k < n =>
                      0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
                    NoDup(sublist(0, unique, event_storage)) &&
                    increasing(sublist(0, unique, event_storage)) &&
                    DepartureEventsCover(ordered, duration, event_storage, unique) &&
                    (forall (event : Z), 0 <= event && event < unique =>
                      0 <= Znth(event, event_storage, 0) && Znth(event, event_storage, 0) <= 4000099) &&
                    ArrivalPrefixSums(ordered, sums, n) &&
                    DepartureTable(ordered, duration, event_storage, costs, boarded, i) &&
                    BestCompletedDeparture(ordered, duration, event_storage, i, answer) &&
                    0 <= answer && answer <= 2000000000000000000 &&
                    0 <= i && i < unique && 0 <= eligible && eligible <= i &&
                    time == Znth(i, event_storage, 0) && 0 <= time && time <= 4000099 &&
                    1 <= eligible &&
                    0 <= head && head <= tail && tail <= eligible && tail < n * duration + 1 &&
                    0 <= passengers && passengers <= n &&
                    -500 <= line_slope && line_slope <= 0 &&
                    0 <= line_intercept && line_intercept <= 4000000000 &&
                    line_slope == -Znth(eligible - 1, boarded, 0) &&
                    line_intercept == Znth(eligible - 1, costs, 0) +
                      Znth(Znth(eligible - 1, boarded, 0), sums, 0) &&
                    passengers == Zlength(StudentsBy(ordered, last(sublist(0, i, event_storage), -1))) &&
                    (forall (event : Z), 0 <= event && event < eligible =>
                      Znth(event, event_storage, 0) <= time - duration) &&
                    HullCoefficientsBounded(slopes, intercepts, tail) &&
                    HullEnvelope(costs, boarded, sums, slopes, intercepts,
                      cons(line_slope, nil), cons(line_intercept, nil), eligible, head, tail, time) &&
                    IntArray::full(arrival, n, ordered) *
                    Int64Array::seg(prefix_sum, 0, n + 1, sums) *
                    Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
                    IntArray::full(times, count, event_storage) *
                    IntArray::undef_seg(times, count, n * duration) *
                    Int64Array::seg(dp, 0, i, costs) *
                    Int64Array::undef_seg(dp, i, n * duration) *
                    IntArray::seg(served, 0, i, boarded) *
                    IntArray::undef_seg(served, i, n * duration) *
                    Int64Array::seg(hull_slope, 0, tail, slopes) *
                    Int64Array::undef_seg(hull_slope, tail, n * duration + 1) *
                    Int64Array::seg(hull_intercept, 0, tail, intercepts) *
                    Int64Array::undef_seg(hull_intercept, tail, n * duration + 1)
             */
            while (tail - head >= 2 && obsolete(hull_slope[tail - 2], hull_intercept[tail - 2],
                        hull_slope[tail - 1], hull_intercept[tail - 1],
                        line_slope, line_intercept)) --tail;
            hull_slope[tail] = line_slope;
            hull_intercept[tail] = line_intercept;
            ++tail;
        }
        /*@ Inv Assert
              exists ordered sums event_storage costs boarded slopes intercepts,
                Zlength(ordered) == n &&
                Zlength(sums) == n + 1 &&
                Zlength(event_storage) == count &&
                Zlength(costs) == i &&
                Zlength(boarded) == i &&
                Zlength(slopes) == tail &&
                Zlength(intercepts) == tail &&
                arrival == arrival@pre && n == n@pre && duration == duration@pre &&
                times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
                served == served@pre && hull_slope == hull_slope@pre &&
                hull_intercept == hull_intercept@pre &&
                1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
                count == n * duration && 1 <= count && count <= 50000 &&
                1 <= unique && unique <= count &&
                Permutation(arrivals, ordered) && increasing(ordered) &&
                (forall (k : Z), 0 <= k && k < n =>
                  0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
                NoDup(sublist(0, unique, event_storage)) &&
                increasing(sublist(0, unique, event_storage)) &&
                DepartureEventsCover(ordered, duration, event_storage, unique) &&
                (forall (event : Z), 0 <= event && event < unique =>
                  0 <= Znth(event, event_storage, 0) && Znth(event, event_storage, 0) <= 4000099) &&
                ArrivalPrefixSums(ordered, sums, n) &&
                DepartureTable(ordered, duration, event_storage, costs, boarded, i) &&
                BestCompletedDeparture(ordered, duration, event_storage, i, answer) &&
                0 <= answer && answer <= 2000000000000000000 &&
                0 <= i && i < unique && 0 <= eligible && eligible <= i &&
                time == Znth(i, event_storage, 0) && 0 <= time && time <= 4000099 &&
                0 <= head && head < tail && tail <= eligible + 1 && tail <= n * duration + 1 &&
                0 <= passengers && passengers <= n &&
                (forall (event : Z), 0 <= event && event < eligible =>
                  Znth(event, event_storage, 0) <= time - duration) &&
                (eligible == i ||
                  (eligible < i && time - duration < Znth(eligible, event_storage, 0))) &&
                HullEnvelope(costs, boarded, sums, slopes, intercepts, nil, nil, eligible, head, tail, time) &&
                (forall (student : Z), 0 <= student && student < passengers =>
                  Znth(student, ordered, 0) <= time) &&
                IntArray::full(arrival, n, ordered) *
                Int64Array::seg(prefix_sum, 0, n + 1, sums) *
                Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
                IntArray::full(times, count, event_storage) *
                IntArray::undef_seg(times, count, n * duration) *
                Int64Array::seg(dp, 0, i, costs) *
                Int64Array::undef_seg(dp, i, n * duration) *
                IntArray::seg(served, 0, i, boarded) *
                IntArray::undef_seg(served, i, n * duration) *
                Int64Array::seg(hull_slope, 0, tail, slopes) *
                Int64Array::undef_seg(hull_slope, tail, n * duration + 1) *
                Int64Array::seg(hull_intercept, 0, tail, intercepts) *
                Int64Array::undef_seg(hull_intercept, tail, n * duration + 1)
         */
        while (passengers < n && arrival[passengers] <= time) ++passengers;
        served[i] = passengers;
        /*@ Inv Assert
              exists ordered sums event_storage costs boarded slopes intercepts,
                Zlength(ordered) == n &&
                Zlength(sums) == n + 1 &&
                Zlength(event_storage) == count &&
                Zlength(costs) == i &&
                Zlength(boarded) == i + 1 &&
                Zlength(slopes) == tail &&
                Zlength(intercepts) == tail &&
                arrival == arrival@pre && n == n@pre && duration == duration@pre &&
                times == times@pre && dp == dp@pre && prefix_sum == prefix_sum@pre &&
                served == served@pre && hull_slope == hull_slope@pre &&
                hull_intercept == hull_intercept@pre &&
                1 <= n && n <= 500 && 1 <= duration && duration <= 100 &&
                count == n * duration && 1 <= count && count <= 50000 &&
                1 <= unique && unique <= count &&
                Permutation(arrivals, ordered) && increasing(ordered) &&
                (forall (k : Z), 0 <= k && k < n =>
                  0 <= Znth(k, ordered, 0) && Znth(k, ordered, 0) <= 4000000) &&
                NoDup(sublist(0, unique, event_storage)) &&
                increasing(sublist(0, unique, event_storage)) &&
                DepartureEventsCover(ordered, duration, event_storage, unique) &&
                (forall (event : Z), 0 <= event && event < unique =>
                  0 <= Znth(event, event_storage, 0) && Znth(event, event_storage, 0) <= 4000099) &&
                ArrivalPrefixSums(ordered, sums, n) &&
                DepartureTable(ordered, duration, event_storage, costs, boarded, i) &&
                BestCompletedDeparture(ordered, duration, event_storage, i, answer) &&
                0 <= answer && answer <= 2000000000000000000 &&
                0 <= i && i < unique && 0 <= eligible && eligible <= i &&
                time == Znth(i, event_storage, 0) && 0 <= time && time <= 4000099 &&
                0 <= head && head < tail && tail <= eligible + 1 && tail <= n * duration + 1 &&
                0 <= passengers && passengers <= n &&
                (forall (event : Z), 0 <= event && event < eligible =>
                  Znth(event, event_storage, 0) <= time - duration) &&
                (eligible == i ||
                  (eligible < i && time - duration < Znth(eligible, event_storage, 0))) &&
                HullCoefficientsBounded(slopes, intercepts, tail) &&
                HullEnvelope(costs, boarded, sums, slopes, intercepts, nil, nil, eligible, head, tail, time) &&
                1 <= passengers && passengers <= n &&
                passengers == Zlength(StudentsBy(ordered, time)) &&
                Znth(i, boarded, 0) == passengers &&
                IntArray::full(arrival, n, ordered) *
                Int64Array::seg(prefix_sum, 0, n + 1, sums) *
                Int64Array::undef_seg(prefix_sum, n + 1, n + 1) *
                IntArray::full(times, count, event_storage) *
                IntArray::undef_seg(times, count, n * duration) *
                Int64Array::seg(dp, 0, i, costs) *
                Int64Array::undef_seg(dp, i, n * duration) *
                IntArray::seg(served, 0, i + 1, boarded) *
                IntArray::undef_seg(served, i + 1, n * duration) *
                Int64Array::seg(hull_slope, 0, tail, slopes) *
                Int64Array::undef_seg(hull_slope, tail, n * duration + 1) *
                Int64Array::seg(hull_intercept, 0, tail, intercepts) *
                Int64Array::undef_seg(hull_intercept, tail, n * duration + 1)
         */
        while (tail - head >= 2 && line_value(hull_slope[head], hull_intercept[head], time) >= line_value(hull_slope[head + 1], hull_intercept[head + 1], time)) ++head;
        dp[i] = (long long)time * passengers - prefix_sum[passengers] + line_value(hull_slope[head], hull_intercept[head], time);
        if (passengers == n && dp[i] < answer) answer = dp[i];
    }
    return answer;
}
