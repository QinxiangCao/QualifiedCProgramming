# NOIP 导入缺失清单

## 补充包核对

2026-12-10 收到 `曹书源NOIP(1).rar`，与原包逐文件比较：新增
`2020/NOIP2020_WeChatSteps/walk_lib.v`，修正
`2014/NOIP2014_Ratio/problem.md` 和 `2014/NOIP2014_Spiral/problem.md`，
其余 372 个文件完全相同，没有删除文件。

2026-12-11 已将三项修正导入对应题目目录，目前没有已知缺失文件。
新增 `walk_lib.v` 只将标准库导入从 `Coq` 迁移到 `Stdlib`，数学定义保持
不变；它和依赖它的 `walk_compact_lib.v` 已通过 Rocq 9.1 编译。
两个完整题面与补充包逐字节一致，首次导入的错误题面仍保留在
`archive_problem.md` 中供追溯。

P7116 也已使用新版工具刷新并修复手工证明；独立重新生成的 3 个
goal/auto/goal-check 文件与当前文件完全一致。此前其余 52 题的 156 个
生成文件也已通过相同比对。本次最终 Dune goal-check 构建覆盖全部 53 组，
全部通过，268 个当前 Rocq 源文件均与编译副本一致并具有对应编译产物。

P7116 手工证明和辅助库没有 `Admitted` 或新增公理；其自动模板仍保留
561 处生成的 `Admitted`，全部 53 组自动模板合计 5,563 处。因此编译通过
不等于全部义务已无假设证明。详见 `import-validation.md` 的最新验证记录。

以下为首次导入时的历史检查记录；其中的缺失文件与题面问题现已解决。

检查日期：2026-12-10。范围：`曹书源NOIP.rar` 的 53 组题目，以及合并 main 后的仓库文件。

## 需要补充的文件

| 题目 | 缺失文件 | 应放置的位置 | 证据 |
| --- | --- | --- | --- |
| P7116 微信步数（2020） | `walk_lib.v` | `Rocq/examples/LLM_bench/NOIP/y2020/P7116/walk_lib.v` | `walk_compact_lib.v:4` 执行 `Require Export`；Rocq 9.1 编译报 `Unable to locate library`。 |

需要提供原始 `NOIP2020_WeChatSteps/walk_lib.v`，并保留其数学定义和证明。
导入后，其模块前缀应为 `SimpleC.EE.LLM_bench.NOIP.y2020.P7116`。
若该文件还有独立依赖，也需一并提供。没有为缺失依赖添加占位定义或公理。

静态检查已覆盖导入文件对 `SimpleC.EE`、`SimpleC.Verification` 的直接
`Require Import` / `Require Export` 引用，并检查全部导入 C/H 文件的本地
include 路径。当前确认的缺失文件只有上述一项；这不等于完整证明编译已通过。

## 压缩包中的题面问题

- P2118「比例简化」附带了 P1941 的题面。
- P2239「螺旋矩阵」附带了 P1328 的题面。

两处错误原文已保存在各自的 `archive_problem.md`；`problem.md` 已补上正确题号、
简要题意和来源链接。后续如需保留完整原题题面，可再补充正确原文；这两项不阻塞 Rocq 编译。

## 验证状态

导入、路径适配和 main 合并已完成。全量编译在确认 P7116 缺失依赖后停止，
未完成所有题目的 goal-check；因此本清单不是所有证明兼容性问题的穷尽列表。
本轮没有重新生成全部 VC，也没有逐题重新证明。

压缩包的自动证明文件原有 5,612 处 `Admitted`，手工证明和题目辅助库中未发现
`Admitted`。这些是后续验证事项，不是文件缺失。详细范围见 `import-validation.md`。
