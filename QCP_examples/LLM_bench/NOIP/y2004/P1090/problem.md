# P1090

输入 1 到 10000 堆，每堆有 1 到 20000 个果子。每次合并任意两堆，合并成本等于两堆重量之和。返回所有合法合并顺序中的最小总成本，题目保证最优值小于 2^31。

[洛谷题面](https://www.luogu.com.cn/problem/P1090)

## 验证接口

入口接收 n 项原始堆重量并返回最优总成本。Rocq 使用 SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib。
直接验证解析后的 C 求解函数，文本输入与输出由调用者处理。
