# Controller 公共 CLI

```text
<python> <scripts>/verification-orchestrator/controller.py --main-root <root> <command> ...
```

要求 Python 恰为 3.12。首次可用仓库的 `uv run --frozen --python 3.12 python`；运行中的结构化
invocation 已提供绝对解释器与脚本路径。`--main-root` 默认 cwd，运行 action 时保留给定值。
除 `init-run`、`validate-artifact` 外，所有命令要求 `--run <run-id>`。

## 初始化

```text
init-run --case <formal-stem> --target-c-file <C-path>
```

`--case` 是合法 Rocq identifier，与 C 文件名无关。C 文件可为绝对路径或 main-root-relative 路径，
必须位于 `QCP_examples/<collection>/...`。其余选项：

| 选项 | 含义 |
|---|---|
| `--backend rocq\|isabelle` | 后端，默认 Rocq；初始化后固定 |
| `--isabelle-command-json <JSON>` | Isabelle 命令 argv 前缀，支持平台 wrapper；也可用 `QCP_ISABELLE_COMMAND` |
| `--arch 32\|64`、`--endian big\|little` | Isabelle 生成 profile，默认32位大端 |
| `--formal-case-lib-policy present\|create\|absent` | 已有库、创建 seed 或保持缺失；默认按当前文件选择 |
| `--freeze-spec <function>` | 冻结用户提供的 spec；可重复或逗号分隔，省略表示由 annotation owner 编写 |
| `--max-witnesses-per-group <n>` | 正整数，默认 12 |
| `--max-parallel-group-workers <n>` | 正整数，默认 5 |
| `--symexec-profile standard\|recursive-large` | 选择现有 symexec 预算，默认 standard |
| `--problem-statement` / `--problem-statement-file` | 题意文本或 UTF-8 文件 |
| `--target-function` / `--expected-behavior` / `--input-output-contract` | 当前问题约束 |
| `--spec-hint` / `--preferred-hidden-property` / `--forbidden-pattern` / `--reference-case-hint` | 可重复的 owner 提示 |
| `--timestamp <YYYYMMDDhhmmss>` | 可选的 14 位 run 时间标识 |

## 公共命令

| 命令 | 除 `--run` 外的参数 | 作用 |
|---|---|---|
| `init-run` | 见上 | 创建 schema 5 程序 run |
| `init-strategy-run` | `--case --strategy-source`，可选 `--isabelle-session --include --dependency-file` 及 profile/命令选项 | 创建或按输入版本复用独立 Isabelle 策略 run；无 annotation 阶段 |
| `step` | 无 | 读取当前事实并返回 actions、waiting 和 blockers |
| `claim-attempt` | `--next-action --owner` | 领取当前 owner action，返回 handoff 与 finalize invocation |
| `finalize-delivery` | `--attempt --owner` | 记录 owner 已停止，直接完成该角色全部接纳检查 |
| `retry-round` | `--phase annotation\|vc-checking --reason --previous-attempt` | 执行当前 action 指定的重试 |
| `retry-parent` | `--round --reason` | 基础设施问题修复后，显式恢复原 proving round 的整文件检查 |
| `retry-final-apply` | `--reason` | Isabelle 发布前检查失败且无活动发布事务时，保留错误记录，重新派生完整 `final-apply`；不接纳或发布证明 |
| `unfreeze` | `--round` | 用户批准后解除当前 annotation 的 spec baseline 约束 |
| `dune-build` | 无 | 当前 native backend 准备依赖，再进入 VC checking 或空 proving |
| `prepare-dependencies` | 无 | Isabelle 当前模板及依赖检查；策略未完成时派发独立策略任务 |
| `prepare-strategy` | 无 | 独立策略生成和目标定型，不代表策略已证明 |
| `vc-proving-preparing` | `--round` | 创建当前 group copies 和 handoffs |
| `vc-proving-verify` | `--round` | 读取当前 groups、机械合并并执行 parent check |
| `symexec` | `--round` | Annotation owner 在当前任务生成并发布输出 |
| `coq-check` | `--round --target-kind`，group 类型另需 `--group` | 开发/精确检查 |
| `coq-debug` | `--round`，group owner 另需 `--group` | 检查已授权的 debug script/copy |
| `check-proof` | 与 `coq-check` 相同的参数 | 后端中性库／组检查；Isabelle 不调用 Coq |
| `debug-proof` | `--round`，group owner 另需 `--group` | 后端对应的隔离调试检查 |
| `final-apply` | 无 | 重查最新候选并可恢复地发布 |
| `final-check` | 无 | 检查实际文件、独立 replay 与清理；通过后 done |
| `cleanup-generated` | 无 | 仅限已完成的 Isabelle run；独立重验当前程序／策略包，再可恢复地归档并清理三个生成中间文件，不重写历史成功报告 |
| `pause-run` | `--reason` | 暂停 run，保留任务事实 |
| `cancel-action` | `--action --reason` | 验证当前/已领取 action id 后暂停 run |
| `resume-run` | 无 | 明确恢复后重新派生动作 |
| `validate-artifact` | `--kind --path`，不需 `--run` | 用运行时 validator 校验指定文件 |

`coq-check --target-kind` 仅支持 `formal-case-lib-design`、`formal-case-lib`、`group-development`、
`group-check`。`validate-artifact --kind` 仅支持 `agent-report`、`group-worker-report`、
`annotation-plan`、`controller-state`、`run-log`。

## 使用约定

执行 controller 返回的 invocation，不从这张表自行推断当前允许的阶段。
例外是用户明确要求在基础设施问题修复后重跑 parent：main 可显式调用 `retry-parent`，说明修复原因。
它仅允许当前 VC review 因 infrastructure 阻塞、来源为该 parent 失败、所有原 groups 已 accepted、
当前输入未漂移且没有运行中 owner 或已发布候选的任务。它保留复核和旧诊断，只重新派生
`vc-proving-verify`；不接纳证明、不绕过合并、完整编译或 final-check，也不自动循环重试。
Owner action 先 claim；main 在 owner 停止写入后 finalize。`returned` 可重做 finalize 继续中断的
接纳；可修错误回到同 owner 的 prepared action。

结果类型随命令而异：工具检查要同时成功退出且 JSON `passed`；claim 返回 `claimed` 或
`already-claimed`；接纳返回 `accepted`、repair 或 blocker；`step` 返回 run 状态及当前 actions。
不要把 exit code 0、owner 的 `completed` 或单个 `valid` 报告当作整个 run 已完成。

当前接口没有独立 annotation/VC acceptance 命令。通过当前 CLI 初始化任务，不手改 state schema。
用户暂停后只有明确恢复授权才能执行 `resume-run`。

Isabelle 案例使用同目录、同 session 的可选 `_lib.thy`、goal、auto、manual、check 和 ROOT。
导入、名称对应和已加载策略来自 C／头文件注解，不使用人工 TSV 或策略 registry。
工作期间保存生成清单；终检通过后将两个 TSV 和 `GENERATION_TOOL.json` 归档到本 run 的
`final-check/generated-metadata/`，再从正式目录删除。后续检查在临时目录从源输入重新生成清单。
策略输入含源、显式库／头文件、profile、生成器及生产库摘要；同版本只归一个受控任务。

新策略任务将正式文件放在源目录对应位置的 `Strategies/<策略名>/` 下，不在正式路径中加入版本摘要。
verification、stdlib 和案例目录分别映射到 `Isabelle/Verification/`、`Isabelle/stdlib/`
和 `Isabelle/examples/`；builtin 映射到 `Verification/BuiltIn/`。
同一目录的未完成任务互斥；新版本不得自动覆盖改变了目标契约的已有证明。
任务路径在初始化时固定，不通过目录整理改写状态或收据。
