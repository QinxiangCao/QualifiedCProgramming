# P1053 [NOIP 2005 提高组] 篝火晚会

来源：https://www.luogu.com.cn/problem/P1053

n 位同学原先按编号围成一圈，每位指定两个不同编号作为期望邻居。一次命令循环移动选中的若干人，代价等于人数。要求指定的两位恰好是该同学最终的左右邻居。求最小总代价，无解返回 −1。人数为 3 至 50000。

验证入口 min_reseating_cost 使用从零开始的同学编号，输入为 n×2 的二维邻居表。调用者提供 seen、clockwise、counterclockwise 三段各 n 个 int 的工作区。读入时编号减一，输出结果无需转换。

## 文件说明

本目录的 C 文件包含完整标注。Rocq 源文件位于 `Rocq/examples/LLM_bench/NOIP/y2005/P1053/`。

模块路径为 SimpleC.EE.LLM_bench.NOIP.y2005.P1053。
