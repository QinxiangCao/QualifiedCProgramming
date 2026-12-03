# Correct Example: Binary-Answer Annotation

Design the public specification, state one sentence of mathematical progress for `check` and the main loop, reuse existing predicates directly, and retain one prefix predicate only when that substantial property repeats.

This is a positive annotation example. For “binary search on an answer + a check predicate,” study the specification decomposition and invariant shape here before writing the current case's `formal_case_lib` and C annotations.

## Example files

See the [partition case notes](split-array-largest-sum.md) and [current C contract](../../../../../QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c). The adjacent teaching snapshot uses legacy predicates.

The linked C contract currently uses shared resources and two implications. The example below shows the recommended return-value branches; the source's branch expression is recorded for review.

## Applicable pattern

The program usually has two layers:

- `check(arr, n, cap, ...)` scans the input and decides whether candidate answer `cap` is feasible.
- The main function binary-searches the answer space, narrows `[left, right]` according to `check(mid)`, and returns the least feasible answer.

The annotation must not restate the binary-search loop. It separates three kinds of mathematical fact:

- The prefix-scan state of `check`.
- The global property that says whether a candidate is feasible.
- The relationship that traps the true mathematical answer inside the current binary-search bounds.

## Recommended specification shape

Extrema must reuse `min_value_of_subset` / `max_value_of_subset` from `MaxMinLib`. `SplitFeasible`, `SplitInfeasible`, and `MinimizedMaxSegmentSum` respectively name the decision, negative decision, and final optimum required by the problem and helper. Do not add synonymous wrappers around them:

```coq
Definition SplitFeasible (l : list Z) (m cap : Z) : Prop := ...
Definition SplitInfeasible (l : list Z) (m cap : Z) : Prop := ...
Definition MinimizedMaxSegmentSum (l : list Z) (m ans : Z) : Prop := ...
```

To express “the least possible maximum among all legal solutions,” make `MinimizedMaxSegmentSum` refer directly to `MaxMinLib`'s `min_value_of_subset` / `max_value_of_subset`. C annotations, helpers, and invariants call these three problem predicates directly:

```c
/*@ Extern Coq
      (SplitFeasible : list Z -> Z -> Z -> Prop)
      (SplitInfeasible : list Z -> Z -> Z -> Prop)
      (MinimizedMaxSegmentSum : list Z -> Z -> Z -> Prop)
 */
```

## The `check` function

The `Ensure` of `check` exposes only the decision property:

```c
Ensure
  (__return == 1 && SplitFeasible(l, m, cap) &&
   IntArray::full(arr, n, l)) ||
  (__return == 0 && SplitInfeasible(l, m, cap) &&
   IntArray::full(arr, n, l))
```

Its loop uses a prefix-state predicate to connect local variables to mathematical meaning:

```c
Inv Assert
  arr == arr@pre && n == n@pre && m == m@pre && cap == cap@pre &&
  0 <= i && i <= n &&
  1 <= cnt && cnt <= i + 1 &&
  0 <= cur && cur <= cap &&
  SplitProgress(sublist(0, i, l), cap, cnt, cur) &&
  IntArray::full(arr, n, l)
```

Among partitions of the prefix respecting the cap, `SplitProgress` minimizes the segment count and then the last segment sum.

## Main loop

The main-loop invariant keeps the true answer inside the current bounds:

```c
Inv Assert
  exists ans,
    arr == arr@pre && n == n@pre && m == m@pre &&
    IntArray::full(arr, n, l) &&
    0 <= left && left <= right && right <= 1000000000 &&
    left <= ans && ans <= right &&
    MinimizedMaxSegmentSum(l, m, ans)
```

Here `ans` is a mathematical answer, not a program variable. Loop preservation needs only these implications:

- `SplitFeasible(l, m, mid)` implies `ans <= mid`, permitting `right = mid`.
- `SplitInfeasible(l, m, mid)` implies `mid < ans`, permitting `left = mid + 1`.

Prove these connections as proof-side helper lemmas. The annotation retains only the premises required to apply them.

## Checklist

- Does the return value of `check` expose a `CanX` / `CannotX` decision property?
- Do extrema in the main problem use `min_value_of_subset` / `max_value_of_subset` from `MaxMinLib`, including inside any necessary `Minimized...` / `Maximized...` problem predicate?
- Does the main-loop invariant state that the true answer lies in `[left, right]`?
- Do the `ok` branches retain the feasible/infeasible fact, `mid` range, and boundary facts?
- Do the C annotations describe mathematical state instead of tracking a Rocq binary-search program?

## How to use this example

For binary search on an answer, feasibility decisions, minimax/maximin optimization, or a `check` helper:

1. Read this file and decide whether the current case has the same algorithmic shape.
2. Read `split-array-largest-sum.md` to learn how to separate `check`'s prefix state, candidate feasibility, and true-answer bounds.
3. Inspect the C annotations in [split_array_largest_sum.c](../../../../../QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c), focusing on function specifications, the main-loop invariant, the `check` invariant, and pure facts retained at calls.

The essential criteria are:

- The specification reuses core predicates first and retains one `formal_case_lib` predicate only when the problem needs a name.
- `check` exposes only feasible/infeasible decisions.
- The main-loop invariant keeps the true answer inside the current `[left, right]`.
- Proof-side bridge lemmas do not belong in C annotations. A group worker proves a helper bearing the current group suffix, or the annotation round promotes a necessary mathematical definition to a seed declaration.
