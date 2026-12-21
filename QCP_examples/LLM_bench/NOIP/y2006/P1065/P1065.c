#include "array2_def.h"

/*@ Import Coq Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1065.P1065_lib */
/*@ Extern
    (JobOccurrences : list Z -> Z -> Z -> Z)
    (AvailableFinish : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (EarliestFinish : list (list Z) -> Z -> Z -> Z -> Z -> Prop)
    (SlotSearchProgress : list (list Z) -> Z -> Z -> Z -> Z -> Z -> Prop)
    (ReservedInterval : list (list Z) -> list (list Z) -> Z -> Z -> Z -> Prop)
    (SchedulingProgress : list Z -> list (list Z) -> list (list Z) -> Z -> Z -> Z -> Z ->
        list Z -> list Z -> list (list Z) -> Prop)
    (ScheduleResult : list Z -> list (list Z) -> list (list Z) -> Z -> Z -> Prop)
*/

static int find_earliest_finish(const int busy[20][8000], int machine, int ready, int duration,
                                int latest_finish)
/*@ With (events : list (list Z))
    Require 0 <= machine && machine < 20 &&
      0 <= ready && 1 <= duration && duration <= 20 &&
      ready + duration <= latest_finish && latest_finish <= 8000 &&
      AvailableFinish(events, machine, ready, duration, latest_finish) &&
      IntArray2::full(busy, 20, 8000, events)
    Ensure ready + duration <= __return && __return <= latest_finish &&
      EarliestFinish(events, machine, ready, duration, __return) &&
      IntArray2::full(busy, 20, 8000, events)
*/
{
    int run = 0;
    /*@ Inv Assert
        busy == busy@pre && machine == machine@pre &&
        ready == ready@pre && duration == duration@pre &&
        latest_finish == latest_finish@pre &&
        0 <= machine && machine < 20 && 0 <= ready &&
        1 <= duration && duration <= 20 &&
        ready + duration <= latest_finish && latest_finish <= 8000 &&
        ready <= time && time <= latest_finish &&
        0 <= run && run < duration && run <= time - ready &&
        AvailableFinish(events, machine, ready, duration, latest_finish) &&
        SlotSearchProgress(events, machine, ready, duration, time, run) &&
        IntArray2::full(busy, 20, 8000, events)
    */
    for (int time = ready; time < latest_finish; ++time) {
        if (busy[machine][time] == 0) {
            ++run;
            if (run == duration) {
                return time + 1;
            }
        } else {
            run = 0;
        }
    }
    return latest_finish;
}

static void reserve_machine_time(int busy[20][8000], int machine, int start, int finish)
/*@ With (events : list (list Z))
    Require 0 <= machine && machine < 20 &&
      0 <= start && start <= finish && finish <= 8000 &&
      IntArray2::full(busy, 20, 8000, events)
    Ensure exists (after : list (list Z)),
      ReservedInterval(events, after, machine, start, finish) &&
      IntArray2::full(busy, 20, 8000, after)
*/
{
    /*@ Inv Assert exists (after : list (list Z)),
        busy == busy@pre && machine == machine@pre &&
        start == start@pre && finish == finish@pre &&
        0 <= machine && machine < 20 &&
        0 <= start && start <= time && time <= finish && finish <= 8000 &&
        ReservedInterval(events, after, machine, start, time) &&
        IntArray2::full(busy, 20, 8000, after)
    */
    for (int time = start; time < finish; ++time) {
        busy[machine][time] = 1;
    }
}

int schedule_job_operations(int machine_count, int job_count,
                            const int order[400],
                            const int machines[20][20],
                            const int durations[20][20],
                            int next_operation[20], int job_finish[20],
                            int busy[20][8000])
/*@ With (orders : list Z) (machine_table : list (list Z))
         (duration_table : list (list Z)) (initial_ops : list Z)
         (initial_finishes : list Z) (initial_events : list (list Z))
    Require 1 <= machine_count && machine_count < 20 &&
      1 <= job_count && job_count < 20 &&
      (forall (i : Z), (0 <= i && i < machine_count * job_count) =>
        (1 <= Znth(i, orders, 0) && Znth(i, orders, 0) <= job_count &&
         JobOccurrences(orders, Znth(i, orders, 0), i) < machine_count)) &&
      (forall (job : Z) (op : Z), (0 <= job && job < job_count &&
         0 <= op && op < machine_count) =>
        (1 <= machine_table[job][op] && machine_table[job][op] <= machine_count &&
         1 <= duration_table[job][op] && duration_table[job][op] <= 20)) &&
      (forall (job : Z), (0 <= job && job < job_count) =>
        (Znth(job, initial_ops, 0) == 0 && Znth(job, initial_finishes, 0) == 0)) &&
      (forall (r : Z) (t : Z), (0 <= r && r < machine_count && 0 <= t && t < 8000) =>
        (initial_events[r][t] == 0)) &&
      IntArray::full(order, 400, orders) *
      IntArray2::full(machines, 20, 20, machine_table) *
      IntArray2::full(durations, 20, 20, duration_table) *
      IntArray::full(next_operation, 20, initial_ops) *
      IntArray::full(job_finish, 20, initial_finishes) *
      IntArray2::full(busy, 20, 8000, initial_events)
    Ensure exists (ops : list Z) (finishes : list Z) (events : list (list Z)),
      ScheduleResult(orders, machine_table, duration_table, machine_count * job_count, __return) &&
      IntArray::full(order, 400, orders) *
      IntArray2::full(machines, 20, 20, machine_table) *
      IntArray2::full(durations, 20, 20, duration_table) *
      IntArray::full(next_operation, 20, ops) *
      IntArray::full(job_finish, 20, finishes) *
      IntArray2::full(busy, 20, 8000, events)
*/
{
    int makespan = 0;
    /*@ Inv Assert exists (ops : list Z) (finishes : list Z) (events : list (list Z)),
        machine_count == machine_count@pre && job_count == job_count@pre &&
        order == order@pre && machines == machines@pre && durations == durations@pre &&
        next_operation == next_operation@pre && job_finish == job_finish@pre && busy == busy@pre &&
        1 <= machine_count && machine_count < 20 &&
        1 <= job_count && job_count < 20 &&
        0 <= step && step <= machine_count * job_count &&
        0 <= makespan && makespan <= 20 * step &&
        (forall (i : Z), (0 <= i && i < machine_count * job_count) =>
          (1 <= Znth(i, orders, 0) && Znth(i, orders, 0) <= job_count &&
           JobOccurrences(orders, Znth(i, orders, 0), i) < machine_count)) &&
        (forall (j : Z) (op : Z), (0 <= j && j < job_count &&
           0 <= op && op < machine_count) =>
          (1 <= machine_table[j][op] && machine_table[j][op] <= machine_count &&
           1 <= duration_table[j][op] && duration_table[j][op] <= 20)) &&
        SchedulingProgress(orders, machine_table, duration_table, step, job_count,
          machine_count, makespan, ops, finishes, events) &&
        IntArray::full(order, 400, orders) *
        IntArray2::full(machines, 20, 20, machine_table) *
        IntArray2::full(durations, 20, 20, duration_table) *
        IntArray::full(next_operation, 20, ops) *
        IntArray::full(job_finish, 20, finishes) *
        IntArray2::full(busy, 20, 8000, events)
    */
    for (int step = 0; step < machine_count * job_count; ++step) {
        int job = order[step] - 1;
        /*@ Assert exists (ops : list Z) (finishes : list Z) (events : list (list Z)),
            step < machine_count * job_count &&
            job == Znth(step, orders, 0) - 1 && 0 <= job && job < job_count &&
            0 <= Znth(job, ops, 0) && Znth(job, ops, 0) < machine_count &&
            1 <= machine_table[job][Znth(job, ops, 0)] &&
            machine_table[job][Znth(job, ops, 0)] <= machine_count &&
            1 <= duration_table[job][Znth(job, ops, 0)] &&
            duration_table[job][Znth(job, ops, 0)] <= 20 &&
            0 <= Znth(job, finishes, 0) && Znth(job, finishes, 0) <= makespan &&
        machine_count == machine_count@pre && job_count == job_count@pre &&
        order == order@pre && machines == machines@pre && durations == durations@pre &&
        next_operation == next_operation@pre && job_finish == job_finish@pre && busy == busy@pre &&
        1 <= machine_count && machine_count < 20 &&
        1 <= job_count && job_count < 20 &&
        0 <= step && step <= machine_count * job_count &&
        0 <= makespan && makespan <= 20 * step &&
        (forall (i : Z), (0 <= i && i < machine_count * job_count) =>
          (1 <= Znth(i, orders, 0) && Znth(i, orders, 0) <= job_count &&
           JobOccurrences(orders, Znth(i, orders, 0), i) < machine_count)) &&
        (forall (j : Z) (op : Z), (0 <= j && j < job_count &&
           0 <= op && op < machine_count) =>
          (1 <= machine_table[j][op] && machine_table[j][op] <= machine_count &&
           1 <= duration_table[j][op] && duration_table[j][op] <= 20)) &&
        SchedulingProgress(orders, machine_table, duration_table, step, job_count,
          machine_count, makespan, ops, finishes, events) &&
        IntArray::full(order, 400, orders) *
        IntArray2::full(machines, 20, 20, machine_table) *
        IntArray2::full(durations, 20, 20, duration_table) *
        IntArray::full(next_operation, 20, ops) *
        IntArray::full(job_finish, 20, finishes) *
        IntArray2::full(busy, 20, 8000, events)
        */
        int operation = next_operation[job];
        int machine = machines[job][operation] - 1;
        int duration = durations[job][operation];
        int finish = find_earliest_finish(busy, machine, job_finish[job],
                                          duration, makespan + duration);
        reserve_machine_time(busy, machine, finish - duration, finish);
        next_operation[job] = operation + 1;
        job_finish[job] = finish;
        if (finish > makespan) {
            makespan = finish;
        }
    }
    return makespan;
}
