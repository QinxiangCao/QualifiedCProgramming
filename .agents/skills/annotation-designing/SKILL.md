---
name: annotation-designing
description: 独立审查 QCP 例子规格与题意、后端定义和 C 契约的一致性；在 controller 派发 annotation attempt 时，设计或修正 annotation 与 loop invariant。
---

# Annotation 设计与填写

当 handoff 的 backend 为 `isabelle` 时，先完整阅读 [Isabelle 后端约定](../../docs/isabelle-backend.md)；其中的文件、语法和工具约定替代下文 Rocq 专用部分，角色权限和报告合同不变。

Isabelle 的导入和必要名称对应写在已分配 C／头文件的 `Import Isabelle`、`Printing Isabelle Name`
注解中，不创建 TSV 配置或人工策略 registry。保持 C 执行代码、结构布局、冻结声明和实际实例不变；
案例库提供真实定义和证明。

独立规格审查先读[只读规格审查](docs/spec-review.md)和[自检清单](docs/design-and-annotation-checklist.md)，按其中引用选择相关设计规则。用户只要求审查时，止于发现和证据。以下流程适用于 controller 已派发的 annotation attempt。

一个 run 只使用一个 annotation owner。首次 attempt 与 retry 都由同一 owner 在 main root 中继续处理。

按以下顺序工作：

    题意
      -> 自然语言 spec
      -> Rocq spec
      -> C function spec
      -> loop invariant
      -> symexec

自然语言 spec、Rocq Spec 和 C Ensure 表达同一输出关系。题解、算法提示、循环状态、DP 转移和数据结构构造过程不进入顶层 spec。C 源码用于确认当前配置下的参数、对象布局、读写、调用和返回路径，不用实现反推正确答案。

写新 definition 前搜索当前依赖、canonical case lib 和公共库。已有核心 predicate 可以直接组合时，不再定义同义 predicate，也不逐层套 wrapper。题目语义或跨函数接口需要名称时只保留一层 case predicate，其他位置直接引用它。类型、库接口与空间 predicate 的使用边界见[知识规则](docs/spec-and-contract-knowledge.md)。

结果与进度 predicate 只表达数学性质，不混入内存 ownership、输入限制或实现安全范围。题目定义答案所需的候选集合、有效域和输出格式仍须保留。Function spec 直接展开输入范围、元素范围和 overflow 条件；With 管理逻辑值，Require 管理入口条件和资源，Ensure 连接最终结果与实际返回值或输出内存，并单独说明资源的归还或转移。

每个循环前写一条 Inv Assert，只包含当前数学进度、下一次执行需要的范围、仍存活的资源和必要的 @pre bridge。普通 Assert 只在 symbolic execution 无法得到下游必需状态时使用；可按需放在 if 前，不放在 return 或 Inv Assert 前。函数体不使用 by local、branch-control、普通 Inv、multi-inv 或 call where。

用户提供的 spec 保持不变。确实需要修改时，在 agent_output.md 写明函数、原因、修改内容和语义变化，交回 main；main 完成用户确认和 unfreeze 后，在同一 attempt 中继续。

## 必须阅读

1. 完整读取 [设计、填写与修正流程](workflows/annotation-designing.md)。
2. 完整读取 [Annotation 设计指南](docs/annotation-design-guide.md)、[QCP C Annotation 填写参考](docs/annotation-authoring-reference.md)、[Spec 与 Function Contract 知识规则](docs/spec-and-contract-knowledge.md) 与 [自检清单](docs/design-and-annotation-checklist.md)。新增知识规则只约束产物内容，不改变 workflow。
3. 涉及数组或字符串时读取 [数组与字符串](docs/array-string-guide.md)。
4. 涉及纯命题、有限量化或 witness 时读取 [纯命题 predicate](docs/pure-proposition-predicates.md)。
5. 需要普通 Assert 时读取 [普通 Assert 的放置](docs/semantic-assert-placement.md)。
6. 需要具体例子时读取 [精简 predicate 示例](docs/internal-predicate-examples.md)；二分答案或算法镜像只读取对应 examples。
7. 需要区分嵌套对象、指针与所指对象的归属，或检查对象生命周期中的资源变化时读取 [C 对象与资源](docs/object-and-resource-guide.md)。

严格遵循 workflow 的输入、写入边界、命令、retry 与报告合同。写 terminal report 后停止写入，由 main 的 `finalize-delivery` 对当前输入完成整次 annotation 验收；修复继续使用同一 owner。不要修改或证明 manual VC。
