# 分段最大和的最小值

审查时以[当前 C 接口](../../../../../QCP_examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum.c)和[Rocq 定义](../../../../../Rocq/examples/LLM_bench/Algorithms/split_array_largest_sum/split_array_largest_sum_lib.v)为准。[教学快照](split_array_largest_sum.c)保留旧接口。

## 适用模式

这个例子覆盖的程序形状是：

1. 主函数对答案空间做二分。
2. 辅助 `check` 函数判断某个候选值 `cap` 是否可行。
3. `check` 的返回值具有单调性：某个 `cap` 可行时，更大的候选值也可行；不可行时，更小的候选值也不可行。
4. 主循环每轮根据 `check(mid)` 缩小 `[left, right]`，最终返回最小可行答案。

对这类程序，annotation 的核心不是复述二分代码，而是把三个数学层次分开：

- `check` 维护的前缀判定状态。
- 候选 `cap` 是否可行的全局性质。
- 主循环中真实答案与当前二分边界的关系。

## 为什么选择这些谓词

### 分段、可行性与进度

`SplitFeasible(l,m,cap)` 表示存在恰好 m 个非空连续段，依序拼回 l，且最大段和不超过 cap。`SplitInfeasible` 是它的否定。用 0/1 的返回值域和两个分支把判定结果连到实际返回值。

内部循环使用 `SplitProgress(sublist(0,i,l), cap, cnt, cur)`。在满足上限的前缀分段中，先取最少段数，再取最小末段和；空前缀的计数按接口记为 1。旧 `PrefixSplitState` 按贪心扫描分支递推，`CanSplit` 和 `CannotSplit` 建在其上。复用旧证明时需使用库中带输入条件的桥接引理。

### `PartitionMaxSegmentSum` / `MinimizedMaxSegmentSum` 定义

主函数真正要证明的是“返回值是所有合法分段中最大段和的最小值”。这应当先用严格数学定义表达，而不是在 Rocq 中定义一个 `splitArrayLargestSum` 函数再证明 C 与它一致。

该例子在 lib 中使用 `MaxMinLib` 的数学接口：

- `MaxSegmentSum` 用 `max_value_of_subset` 描述某个分段里的最大段和。
- `PartitionMaxSegmentSum` 描述一个长度为 `m` 的合法分段及其最大段和。
- `MinimizedMaxSegmentSum` 用 `min_value_of_subset` 描述所有合法分段最大段和中的最小值。

这组定义的作用是给出问题本身的数学语义。C 程序要证明自己满足这个语义，而不是证明自己等价于另一份程序。

## 二分主循环 invariant

主循环的关键 invariant 是：

```c
exists res,
arr == arr@pre && n == n@pre && m == m@pre &&
1 <= n && n <= 100000 &&
1 <= m && m <= n &&
IntArray::full(arr, n, l) &&
Forall(Z::le(0), l) && Forall(Z::gt(100000000), l) &&
0 <= left && right <= 1000000000 &&
left <= right &&
left <= res && res <= right &&
MinimizedMaxSegmentSum(l, m, res)
```

这里的 `res` 是数学答案，不是程序变量。这个 existential 是二分循环的核心桥梁：

- 当前示例在函数 `Require` 中给出最优值 witness。新规格可由 `1 <= m <= n` 建立非空有限划分，再用总和界推出答案范围，以此初始化 invariant；避免要求调用者先解出答案。
- 循环保持时，`res` 继续代表同一个数学答案；只证明边界更新后仍有 `left <= res <= right`。
- 循环退出时，`left == right` 与 `left <= res <= right` 推出返回值就是 `res`，从而满足 `MinimizedMaxSegmentSum(l, m, __return)`。

不要把 invariant 写成“当前二分循环执行了多少轮、下一步 mid 怎么算”的 Rocq 状态机。二分循环需要维护的是答案被边界夹住这一数学事实。

## `check` 性质如何连接二分边界

`check(mid)` 的返回值只说明候选值 `mid` 的可行性，主循环还需要 helper lemma 把它连接到最优答案 `res`：

- `SplitFeasible(l, m, mid)` 与 `MinimizedMaxSegmentSum(l, m, res)` 推出 `res <= mid`。因此 `ok == 1` 时可令 `right = mid`。
- `SplitInfeasible(l, m, mid)` 与 `MinimizedMaxSegmentSum(l, m, res)` 推出 `mid < res`。因此 `ok == 0` 时可令 `left = mid + 1`。

在当前 `formal_case_lib` 或后续 `group_worker_lib` helper 中，这个连接由类似下面的 lemma 承担：

- `minmax_can_lower_bound`
- `minmax_cannot_upper_bound`
- `partition_max_to_can_split`
- `can_split_to_partition_max`

annotation 中不需要把这些证明塞进 C 断言；它只要保留足够的纯事实和空间资源，让 VC 能调用这些 lemma：

- `MinimizedMaxSegmentSum(l, m, res)`
- `SplitFeasible(l, m, mid)` 或 `SplitInfeasible(l, m, mid)`
- `1 <= m <= n`
- 元素非负性
- `left <= res <= right`
- `mid` 的范围和整数边界

## Rocq 中不应做什么

不要走下面这条路线：

1. 在 Rocq 中定义一个递归函数或状态机来模拟 `check`。
2. 再定义一个递归函数来模拟二分主循环。
3. 在 C annotation 中追踪这些函数的执行结果。
4. 最后证明 C 程序和 Rocq 程序逐步一致。

这会把证明目标变成“两个程序一致”，而不是“C 程序满足最大段和最小值这个数学性质”。它也会让每次 annotation 或 C 局部控制流变化都牵动整套 Rocq 算法镜像。

正确做法是：

- 先用严格数学定义描述目标性质。
- 在 `check` 中用前缀状态证明判定性质。
- 在主循环中用边界 invariant 证明二分保持数学答案。
- 只把必要的连接证明写成 helper lemma；若它属于 proof-side bridge，则由 group-worker 在 `group_worker_lib` 中新增当前 group suffix helper，最后通过 vc-proving parent verify 合并。

## 写类似 case 前的 checklist

1. `check` 的返回值是否已经封装成 `CanX` / `CannotX` 这类判定性质？
2. 主问题的最值性是否使用 `MaxMinLib` 的 `min_value_of_subset` / `max_value_of_subset`，必要的题目 predicate 内部也直接复用这些接口？
3. 主循环 invariant 是否包含“真实答案在当前 `[left, right]` 内”？
4. `ok` 分支是否分别有 lemma 把可行 / 不可行结论转化成 `res <= mid` 或 `mid < res`？
5. C annotation 是否仍在描述程序状态，而不是追踪一份 Rocq 版程序？

如果第 5 点失败，先修正题目 spec、predicate 复用或循环数学进度，不要进入 vc-proving。
