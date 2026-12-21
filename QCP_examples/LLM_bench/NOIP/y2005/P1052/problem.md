# P1052 [NOIP 2005 提高组] 过河

来源：https://www.luogu.com.cn/problem/P1052

青蛙从 0 出发，每次向前跳整数距离 s 至 t，首次到达或越过 L 时结束。桥的内部有 m 个不同位置的石子。返回所有合法跳跃序列中落在石子上的最少次数。

范围为 1 ≤ L ≤ 10⁹、1 ≤ s ≤ t ≤ 10、1 ≤ m ≤ 100。验证入口 min_stone_landings 接收按升序排列的石子位置。外层负责读入和排序。

调用者另提供 9302 个可写 int 单元作为 cost 工作区。s<t 时上限 s(s−1)+2t 至多为 92，截断 101 个相邻事件间隔后再计越界窗口。


## 文件说明

本目录的 C 文件包含完整标注。Rocq 源文件位于 `Rocq/examples/LLM_bench/NOIP/y2005/P1052/`。

模块路径为 SimpleC.EE.LLM_bench.NOIP.y2005.P1052。
