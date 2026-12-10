# Isabelle 后端的角色约定

本说明只替换角色文档中与 Rocq 语法、文件格式和工具有关的约定。Owner、报告、冻结规格、重试、暂停与发布权限仍由统一 controller 决定。以当前 handoff 的 `backend`、路径和命令为准。

独立终检重新生成 manual 模板，并比较已发布 manual 的完整声明结构：定理身份、顺序、statement、集合登记、上下文和非证明命令必须对应。证明体可以变化；仅允许省略未选择的 split 草稿及使用 controller 管理的 helper 导入。必需的 split 不能省略，已有完成的 split 若保留，其声明仍须与模板相同。这项结构对照不替代实际内核证明检查。

Linux 后端可原生运行，Docker 仅用于可选的隔离测试。

格式6的生成 witness 使用 abbreviation，statement 读取时自动展开。
底层库定义按实际需要使用其真实展开定理。

程序和独立策略终检通过后，controller 将两个生成 TSV、`GENERATION_TOOL.json` 及存在的
`SUPPORT_INPUTS.json`、`LIBRARY_SUPPORT_INPUTS.json`、`STRATEGY_TASK.json` 归档到本 run 的
`reports/<run>/final-check/generated-metadata/`，校验后删除正式包中的这些元数据文件，
清理完成才进入 `done`。未完成包保留清单。失败或中断依据归档恢复，外部编辑发生冲突时不覆盖。
已有 `done` 任务可显式执行 `cleanup-generated --run <run>`，先重验再清理，不修改旧成功报告。
无清单包的后续检查从源注解重新生成临时清单，使用实际正式证明。普通库 ROOT 目录按库输入检查。
独立 CLI 使用 `--input-source` 及原 include／生成参数；controller
从已有任务输入提供这些参数，不在正式目录重建清单。

## 策略文件与任务路径

正式策略文件按 `.strategies` 的源目录归属保存，每个策略使用独立的 `Strategies/<源文件名>/`
目录及 ROOT，不按输入版本增加正式目录。`QCP_examples/verification/` 对应
`Isabelle/Verification/`，其中 `builtin/` 对应 `BuiltIn/`；`QCP_examples/stdlib/`
对应 `Isabelle/stdlib/`；其他输入对应 `Isabelle/examples/` 下相同相对目录。
例如 `QCP_examples/verification/array2.strategies` 的证明位于
`Isabelle/Verification/Strategies/array2/array2_strategy_proof.thy`。

新任务的输入版本依据原生生成清单中的实际解析文件、声明的 include 闭包、显式库及其导入、
profile、生成器和公开生产输入计算，不扫描 include 搜索目录中未引用的头文件。
声明的 include 闭包也保留空头文件，避免向空文件新增声明后仍沿用原版本。
依赖发现只在隔离临时目录生成，不发布证明或改变策略执行；失败时不创建可复用版本。
案例只复用输入版本、解析依赖、profile 和发布身份均匹配的策略任务，完成状态独立检查。
引用已失效、实例或实际依赖改变时，通过 `prepare-dependencies` 选择当前任务并重新验收，
不因同名或已有成功报告而复用，不绕过输入检查和覆盖保护。

输入版本、owner 和验收记录由独立 run 管理。运行期间的 `STRATEGY_TASK.json` 绑定文件的来源、
版本、run、profile 与 session；完成后随生成元数据归档。复用时从报告目录读取身份并核对
正式包的逐文件摘要。同一正式目录只能由一个未完成的版本任务占用。
同一版本策略的准备使用该任务独立的进程互斥锁；多个案例同时请求时，仅一个调用生成、定型并发布。
等待者取得锁后重新读取任务及输入摘要，已完成准备时不重复发布，也不据此认定策略已经证明。
不同策略任务不共用此锁，实际 Isabelle 构建仍遵循统一构建队列；文件覆盖保护保持不变。
复用已有 proof 文本前须核对完整目标契约；新 run 仍须独立验收。
目标改变时保留正式证明，并在新 run 的 `strategy-goal-review/` 留下候选供核对，不自动覆盖。
未登记的已有文件及不同 profile 不静默接管。
目录仅保留已登记的支持库、没有生成包文件时，可以建立新策略包；支持库必须与本次
候选输入逐字节相同，发布事务仍检查原文件未变化。已有目标、证明或生成元数据继续
要求有效的策略包身份，不能将它们当作支持输入覆盖。
带 session 限定的导入通过该 session 的 ROOT 定位库源码；同名 theory 可以分别属于不同
session。未限定的本地导入沿所在 theory 的目录解析，候选身份有歧义时报告冲突。

策略目录不自动加入全局 ROOTS；worker 副本仍放在各 run 的 proving 目录。

完成任务的身份从 `reports/<run>/final-check/generated-metadata/` 的已提交清理记录读取，
单独归档的发布绑定保存在 `reports/<run>/strategy-publication.json`。
读取时核对完成任务、来源、profile、session 和当前正式文件摘要；多个匹配身份报冲突。
`reports/strategy-publications/` 按正式目录登记当前发布记录，由完成阶段更新，
用于区分多个任务复用同一份证明源码的情况。
公开包的 `PUBLIC_STRATEGY_PACKAGE.json` 登记证明源码和实际实例；完成状态由独立验收记录提供。
无本地任务记录时，新任务可在源码摘要、profile、session 及新生成目标一致后保留公开证明文本，
随后仍须独立证明验收，不从公开元数据取得 `done` 状态。
已整理案例的 `STRATEGY_DEPENDENCIES.json` 给出新依赖目录；调用
`scripts/check-isabelle-generated.py <案例目录>` 且未显式提供 `--directory` 时自动读取它。
目录整理不刷新源输入：原输入已改变或移除时，不得把旧公式的证明称为当前源版本已完成。

## Annotation

初始化时若已能确定案例不需要新增数学定义或案例库接口，显式选择
`--formal-case-lib-policy absent`，不因为证明阶段可能需要辅助引理而创建 `_lib`。
已有库使用 `present`，确需 annotation owner 编写案例库时使用 `create`。
这不改变公共默认值，也不自动删除已有或已冻结的库；仅含导入的文件仍须按实际作用判断。

案例库为与生成文件同目录的 `<case>_lib.thy`。`create` 只创建合法 theory 骨架；实际定义和必要证明由 annotation owner 编写。不得用 `sorry`、新公理或额外语义假设完成库。

案例的实际目录由 ROOT、生成清单及任务的 `target_files` 定位。
新程序任务在源相对目录后追加案例名；仅当源目录末级等于案例名，且目录内只有一个
C 文件时，直接使用该目录，不重复追加。头文件不计为案例。目录选择在初始化时记录，
后续新增相邻 C 文件不会改变已有任务路径。既有任务保留原记录，不自动迁移。

案例库不嵌入 `ML` 审计命令；定义前提和 oracle 的核对由独立检查器执行，不能为保留库内工具检查而放宽证明命令限制。

程序案例库可导入同目录的只读 HOL 支持 theory；生成边界从 `_lib` 的实际 imports
递归收集这些输入，并将同字节副本带入隔离生成包。不会复制无引用 theory，
也不会把本案例或其他案例的 goal、auto/manual、proof helper 当作库输入。
程序同时收集 C／头文件中 `Import Isabelle imports ...` 显式导入的本地数学 theory，
即使案例没有 `_lib`，也收集这些显式依赖。共享 session 中的库直接通过 qualified import
使用，其源码参与输入核验；仅将当前 session 的本地支持 theory 复制到生成目录。
副本和输入收据一起事务发布到案例目录；同名冲突、源码变化和不安全证明命令仍拒绝。
同目录支持 theory 使用现有案例库的安全检查，生产库及已登记策略仍通过 qualified import 使用。
相对目录导入尚未纳入该复制入口；需要时应明确登记或补齐路径支持，不凭短名称查找其他案例。

`LIBRARY_SUPPORT_INPUTS.json` 保存本地支持输入的来源、文件名与 SHA-256，
由 controller 随生成文件事务发布。检查器核对副本，构建期间冻结收据和源码；
group 副本中的这些输入保持只读，独立终检重新生成并比较支持输入身份。
它与 `SUPPORT_INPUTS.json` 的已登记复制输入分别核对，不覆盖已有手工证明或改写支持库。
这些能力位于 Isabelle 专用 `isabelle_backend/generation.py`、`isabelle_backend/final.py`
及 `check_generated.py`，不改变多平台公共 controller 的状态或重试协议。

库冻结保留原 theory 的词元前缀。初始骨架在 `begin` 后没有正文时，可以增加父 theory 导入，
但原 theory 名及每个既有导入的写法、重复次数和相对顺序必须保留；不能改变 header keywords。
已有正文的库仍保持原导入和正文前缀，不能借新增父 theory 改变既有短名称的解析。
新增导入及完整库仍须经过严格构建、假设与 oracle 检查；C 规格和已登记符号的冻结规则不变。

对于 `isabelle-library-import-freeze` 阻塞的 `create` 任务，只有空库导入扩展已满足上述规则、
全部冻结检查通过、没有其他阻塞或活动 owner／发布事务时，controller 才提供显式的
`retry-round`。该动作保留原 run、annotation owner 和冻结快照，创建新的 annotation attempt
重新检查当前库和生成输入；旧阻塞记录保留，不调用 `unfreeze`，不接纳旧构建结果代替重验。

在 C／头文件中使用 `Import Isabelle imports ...` 导入理论，使用 `Import Isabelle unbundle ...`
启用局部记号。默认使用导入环境中的原名；仅在目标名称不同、实际存在歧义或需要绑定实例参数时
使用 `Printing Isabelle Name ... := ...`，不为普通同名常量一律补充 theory 前缀。定型检查须确认名称解析到预期接口。

在固定 profile 的 operation context 中定义案例谓词时，CNotation 操作已固定；不要再给谓词
显式传入已经固定的 `eval_addr_expr` 等操作。导入的同名谓词优先直接解析，只有实际改名、歧义
或真正的实例参数才使用 `Printing Isabelle Name`。
源注解提供导入、名称绑定和策略依赖；实际数学定义和证明保留在 `.thy` 库中，并绑定所选实例。
库与生成目标所需 session 从实际 theory imports 取得，写入对应 ROOT；不能依赖本案例含待证明目标的 session。
源注解、已解析头文件和实际库输入纳入冻结、生成清单及历史归档。
策略依赖以当前 C／头文件实际加载的非 builtin 策略及生成清单为准；使用 CharArray、IntArray 等存储谓词本身
不表示加载了同名 `.strategies`。不能直接照搬其他案例的策略 import、session 或契约登记。
本地复制的 `.thy` 支持文件也纳入输入摘要及检查期间的冻结验证。
额外 session 不改变严格构建、假设来源或 oracle 审计要求。

独立案例库确实导入已登记策略 session 中的数学祖先时，库检查也传递其 ROOT 目录。
目录从机械维护的任务缓存和当前输入版本对应的受控 `done` 任务只读解析，复用独立完成检查；
未完成、输入版本失配、错误 session、循环祖先和越界路径均不能作为后备。
版本缓存可同时保留同一 session 的历史任务；只有实际输入与当前发布身份仍匹配的
任务才参与祖先选择。过时历史项不能阻止另一项当前有效且独立完成的任务，
但当前版本未完成、没有有效候选或存在多个有效候选时仍拒绝构建。
检查前后复核同一祖先身份与源码输入，祖先 ROOT、theory 和 ML 输入也在检查期间冻结；
不自动创建或接纳任务，也不把这些目录加入全局 ROOTS。
独立策略包的 goals/templates 检查也解析显式登记的数学祖先目录；这与策略 correctness
依赖分开，不为解决 session 可见性而虚加 `strategy`／`strategy_proof` 条目。
已由正常策略任务依赖管理的 session 继续按原四模式政策检查，templates 不因此要求其提前证明完成。

只能修改 handoff 列出的 C／头文件注解和案例库，不修改 C 执行代码、结构布局、生成目标或正式 manual。冻结的数学定义和函数规格保持不变；缺少前提时按原角色合同报告。

执行 handoff 的 `check-proof` 和 `symexec`，不用 `coq-check`、`coq-debug` 或 Dune 代替 Isabelle 检查。

工作副本可以预建空的 `_proof_lib`，方便 worker 按需补充引理。正式合并时，只有实际新增了
辅助引理才生成并导入新的 `_proof_lib`；没有新增内容时不发布空骨架。
已有文件若也只是默认空骨架，合并候选会省略该文件，并将 manual 中的导入直接指向其 goal；正式发布通过可恢复事务删除空骨架。额外导入或任何正文命令均保留，不以“没有 lemma”判断文件无用。工作副本、历史状态和旧收据不因此改写。

## VC checking

### 有参考证明的小案例

交接中的 `reference_case_hints` 是只读参考线索，不是已经接纳的证明或新的数学前提。
仍须独立检查当前完整命题、类型、前提、实例、auto/manual 分类和证明路线；可以复用已经核对的证明结构，
不为已知证明重新探索路线。没有需要观察的实际证明状态时，不必仅为完成分析而运行 `debug-proof`。

当前 manual 的主义务总数未超过 handoff 的每组上限、使用相同接口上下文，且已有兼容证明时，优先合为一组。
不因为 initialization、transition、safety、return 名称不同就拆组，也不机械套用通用流程的每组2到6项建议。
只有明显的证明工作量、独立复杂 helper 或上下文隔离需求才拆成多组，并在 `Grouping Decisions` 简述原因。
无兼容参考或证明较复杂时，仍按实际风险和工作量分组；硬上限、split 随父目标、独立 owner 和完整覆盖要求不变。

读取生成清单和实际 theory，区分主义务、拆分目标、auto/manual 分类。每个 manual 主义务必须且只能分配一次。按源端的选择顺序，先分析拆分目标：全部可证时可使用 `proof_mode: "aggressive_pre_process"`，为全部拆分目标填写有序 `split_strategies`；否则分析完整主义务，使用 `proof_mode: "LLM_pre_process"` 和非空 `strategy`。不填写 Rocq 的预处理 tactic。

原目标与策略处理后目标构成析取时，证明任一分支即可；某个拆分目标不可证不等于主义务不可证。`aggressive_pre_process` 路线仍须组装并证明主义务，不能用拆分事实替代契约字段。`LLM_pre_process` 路线不要求证明未选用的拆分目标。

```json
{"groups":[{"id":"one","estimated_difficulty":1,"witnesses":[{"name":"f_entail_wit_1","proof_mode":"LLM_pre_process","strategy":"展开 VC 与已登记定义，再使用整数运算规则。"}],"helpers":[]}]}
```

拆分路线示例（键及顺序必须与当前生成清单一致）：

```json
{"groups":[{"id":"one","estimated_difficulty":1,"witnesses":[{"name":"f_entail_wit_1","proof_mode":"aggressive_pre_process","split_strategies":{"f_entail_wit_1_split_goal_1":"证明纯侧条件。","f_entail_wit_1_split_goal_2":"使用已证明的存储规则。"}}],"helpers":[]}]}
```

源码对应：Rocq 的 `LLM_pre_process` 选择原目标分支，`aggressive_pre_process` 选择策略处理分支；Isabelle 的 `LLM_pre_process/aggressive_pre_process` 是证明计划的路线标记，不调用这两个 Rocq tactic。无论采用哪条路线，最终证明的都是生成的完整主义务。

只在指定的 debug 副本增加 `print_state`，通过 `debug-proof` 检查。正式 theory、实例、前提和声明不得改变。

Parent 失败后的复核须区分数学缺口和构建／审计问题。若已接纳的组证明仍适用、失败只来自工具或审计实现，使用现有结构化 `infrastructure` blocker，保留原组及诊断；修复后由 main 使用 `retry-parent` 重做完整检查。不要为避开机械错误而改数学规格或证明前提。

## Group worker

### 优先复用兼容的证明

交接提供已有证明或 helper 的只读线索时，先定位本组对应片段，核对当前展开后的完整命题、类型、前提及实际实例，
再编辑 proof body。兼容时保留原数学步骤，按当前接口核对引用、量词和局部变量顺序、
前提编号、定义实际 owner，以及本组 helper 后缀。使用当前 statement、context、登记和证明路线。
Abbreviation 在读取 statement 时展开；底层库定义按实际声明选择展开定理。
启动构建前检查方法、分隔符和量词绑定。

先从源码核对所有拟使用的名称，集中适配本组；不为猜测一个引理名称反复构建。
与通用 worker 流程一致，预检是可选的开发反馈。已核对且只作机械适配的旧证明可以直接交付，
由 main 的 `finalize-delivery` 对当前副本执行完整组检查，不必先由 worker 重复运行同一检查。
有具体疑点时仍可预检或诊断；不得将未执行的预检记录为通过。`completed` 表示 owner 已提交完成的证明体并停止写入；
之后由 controller 执行完整接纳检查。
失败时先读该次完整日志的首个相关错误，再按明确差异修正。仅在现有日志不足以定位具体状态时使用获准的诊断副本，
不在多个近似方法之间无依据地逐条试验。参考证明确实不适用时说明具体差异，再补必要的局部证明；
发现缺少前提时仍按原 blocker 流程交付，不通过改目标或增加假设继续复用。
参考和机械适配都不能代替 main 接纳中的当前组检查及整体验收；这些检查不因省略预检而跳过。

资源证明优先使用当前 operation／rules context 中的 `sepcon`、`emp`、判断及对应规律。
复用证明前核对当前 profile 的实际载体、join、unit 和存储实例，确保所有资源操作和断言来自同一实例。
仅在证明确实需要具体状态表示或模型专有性质时，才显式引用 `FunAssertion.SL` 等实际模型接口，
并核对它与当前 context 的实例一致。定义展开需要限定名时仍使用真实 owner；
不通过强制转换、额外假设或修改 witness statement 消除类型冲突。

`SimpleCSeparationLogic.source_memory` 解释的是 `Assertion.SL`，
`SimpleCSeparationLogic.source_function_memory` 解释的是 `FunAssertion.SL`。
当前默认 profile 使用后者；其单位蕴含事实包括
`SimpleCSeparationLogic.source_function_memory.derivable1_sepcon_emp_l` 和
`SimpleCSeparationLogic.source_function_memory.derivable1_sepcon_emp_r`。
使用时核对实际 join／unit，不凭相同叶名称或短前缀选择另一模型的事实。

`interpretation rules?: QCP32BE_Rules` 不导出 `rules.join_comm` 或
`rules.join_assoc`。当前 QCP32BE 的实际 join 为 `FunAssertion.SL.join`；
确需底层资源交换／结合时，使用与该实例对应的
`FunAssertion.SL.join_comm`、`FunAssertion.SL.join_assoc`，或把实际规律作为
显式前提传给已证明的通用 helper。不要从 interpretation 前缀猜测事实名称。
该模型的分离合取项使用 `DerivedNamesSig.sepcon FunAssertion.SL.join`，
或当前 operation context 已绑定的记号。

只改获分配 theorem 的 proof body。可以使用 `by`、结构化 Isar 或 `apply … done`，保留 theorem statement、context、实例及 `named_theorems` 登记。新增辅助事实写到 handoff 指定的本组 helper 副本，引理名称保留 `__<group_id>` 后缀以区分所有权。程序通常使用 `<case>_proof_lib.thy`，策略使用 `<case>_strategy_proof_lib.thy`；程序导入的策略祖先已占用通常名称时使用 `<case>_program_proof_lib.thy`。每个任务最多一个这样的辅助 theory，名称在 proving task 创建时固定，已准备的任务保持原身份。Controller 按分组顺序合并新增引理，拒绝名称冲突，并让 manual 只导入一次。已有辅助引理保持不变。辅助文件只增加已证明 lemma，不改案例定义、导入或语义假设。

检查副本中会删除其他组的 manual 定理；不能借用它们的占位事实。可使用生成清单登记的 auto 事实，但其外部处理信任条件继续存在。`group-development` 只加载开发中的副本；只有 `group-check` 和 controller 接纳才检查本组证明完成。

只有 `proof_mode: "aggressive_pre_process"` 下列出的全部 `split_goals` 属于本组必须完成的证明。`LLM_pre_process` 下的拆分清单仅供分析；controller 在准备副本时省略未选用且仍为 `sorry` 的拆分证明草稿，它们不导出事实。已完成的拆分证明不删除，goal 中的全部定义保持不变。Worker 不增删声明或自行改变路线。其他组的证明保持原样，组验收时从隔离检查副本中删除。最终 manual 和 helper 中仍不得留下 `sorry` 或 `oops`。

使用展开事实前先核对源码中的声明种类及 exact owner：`abbreviation` 和记号不生成 `_def`；例如整数边界的短名不能据此猜出 `INT_MAX_def`。Locale-owned 定义的展开事实使用真实限定名，避免以反复构建代替名称核对。

基础布尔和集合步骤优先使用已存在的简化规则。需要受控化简时，当前前导可用的事实包括
`HOL.simp_thms`、`Collect_mem_eq` 和 `UNIV_I`；先核对实际名称，不按其他平台的习惯猜测
`True_and`、`mem_UNIV` 等名字。小事实名称查询应先读源码，避免为一个可确认的名字反复启动完整构建。
其中 `mem_Collect_eq` 用于化简 `m \<in> {x. P x}`；`Collect_mem_eq` 用于集合收集表达式的另一方向，
两者不能仅凭近似名称互换。受控 `simp only` 应选择与当前项结构匹配的事实。

`CommonAssertion.thy` 中的普通多态存储展开事实为
`CommonAssertion.DerivedPred_Operations_Internal.poly_store_def`，未初始化存储则为
`CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def`。
两者属于不同 operation locale，不能因都是类型分派就使用相同 owner；
应用时仍须绑定当前目标的实际操作参数。

数组的 `full`、`seg`、`undef_seg` 定义属于 `ArrayLib_Operations_Internal`，
相应展开事实为 `ArrayLib_Operations_Internal.full_def`、
`ArrayLib_Operations_Internal.seg_def` 和 `ArrayLib_Operations_Internal.undef_seg_def`；
字符和整数元素存储的展开事实分别为 `StoreCharAsElement_Internal.storeA_def`
和 `StoreIntAsElement_Internal.storeA_def`。
公开 operation locale 通过
`sublocale` 复用这些定义，不能据公开 locale 名猜测另有同名 `_def`。
复用旧证明时先核对其中所有定义引用的实际 owner，再集中检查；已有数组规律足以
完成资源组装时，不必展开具体存储模型。

布局的整数和字符尺寸事实分别为
`CNotation.c_layout_operations_Internal.sizeof_int` 和
`CNotation.c_layout_operations_Internal.sizeof_char`。
应用数组行拆分／合并定理时，先实例化实际地址、行号和维度，再规范化地址与尺寸表达式；
需要时用这些事实对齐类型标签尺寸与数值形式，不假定 interpretation 会安装所有短名称。

当前案例前导提供 Isabelle 的 `simp`、`linarith`、`presburger` 等方法，不注册 Lean 的
`norm_num` 或 `nlinarith`。整数常量和闭合算术先使用 `simp`，线性界使用 `linarith`；
指数随变量变化的界优先使用相应幂单调性定理，不将整项交给线性算术搜索。
不与已定型项相连的局部数值事实须按其实际用途锚定类型，例如 `have h: "(0::int) < 1"`；
孤立的 `0 < 1` 可能留下过于一般的类型约束。已能由当前项推断的类型不重复标注。
线性整数步骤使用当前实际可用的方法；含乘法的界限先显式应用单调性、符号条件及代数恒等式，
再做线性算术。不要仅凭其他平台的同名方法假定 Isabelle 已有对应入口。
也不要直接照搬其他平台的 `exact`／`constructor` 证明脚本；对应位置使用当前原生
`fact`／`rule`，或显式 `intro conjI` 等规则，并以真实方法解析和内核检查为准。

当前 printer 浅嵌入接口的 `derivable1`、`andp`、`coq_prop`、`exp`、`sepcon` 定义属于
`DerivedNamesSig`，展开事实分别为 `DerivedNamesSig.derivable1_def` 等。
不能由 theory 文件名猜成 `Interface.derivable1_def`，也不能假定 `rules` interpretation
导出了同名 `_def`。使用前核对 `unifysl/LogicGenerator/demo932/Interface.thy` 的实际声明；
实例参数仍须与当前 VC 保持一致。
定理参数名与 Isar 关键字重合（如 `values`）时，属性中的按名赋值也需要核对解析。
可先证明具体的边界前提，再用 `OF` 让这些完整命题统一实例化定理；不要为修正一处证明而改写已冻结的库接口。

复用纯库但扩大前导导入时，也要检查普通参数名是否被解析为已导入的全局常量或 selector。
必要时明确绑定，或只对局部参数作改名；保持公开叶名称、类型、参数顺序、完整前提及定义正文的数学含义。

`interpretation` 不会自动安装被解释 locale 内的局部记号；`unbundle` 也只启用相应 bundle 明确登记的语法。
解释前缀下存在 `full_Zlength` 等事实，不保证相同前缀的 term abbreviation 也可见；
先核对实际项名称，或直接组合已实例化的事实，避免重写不可见的中间断言。
组装主义务时优先展开当前已解析的目标并实例化拆分事实，不必重新手写整条断言公式。
`apply` 改变目标后，不要假定外层 Isar statement 的 `?thesis` 也已重新绑定。
固定变量和前提后，可用 `subgoal premises H for ...` 建立局部证明块，
或显式写出当前资源目标，避免用局部纯事实证明整个外层 VC。
确需在中间命题中写 entailment、断言合取等记号时，先核对当前 bundle、绑定的实际 operation 和类型；
不能仅因源端或另一个 context 中可写 `|--`、`&&` 就默认当前环境也可使用。
没有安全的局部记号时使用该实例下明确的函数调用；引用 `True`、合取等简化事实也须核对实际名称，不能猜测短名。

匿名证明 context 中的地址零常量使用已解析的 `CNotation.NULL`，或明确展开
`CNotation.NULL_def` 后使用整数0。裸 `NULL` 未解析到该常量时可能成为自由变量；
日志中的 schematic 变量 `?NULL` 不是地址零的别名。核对局部项身份，不能凭显示文字判断。

组装主义务时先固定量词和前提，再实例化已证明的拆分目标。不要把形如 `0 = f 0` 的等式直接加入 `simp`：将常量重写成仍含自身的表达式可能导致递归化简。此类等式应作为命题事实使用，或在明确方向和具体位置进行替换。
多个存在量词需要不同见证时，顺次使用 `rule exI[where x=...]` 明确给出每个见证；
不要把两个具体 `exI` 一起交给可重复应用规则的 `intro`，并假定它会按书写顺序各用一次。

`rule_format` 之后定理的 schematic 参数排列不保证与原公式的量词书写顺序一致，
不能据此猜测位置式 `[of ...]` 的参数。优先用完整前提命题和 `OF` 统一实例化，
或对原始全称事实按其量词顺序逐次使用 `spec`／`allE`。
默认 `rule_format` 也可能处理前提中的全称量词；需要保留量化不变式的原始前提结构时，
可使用 `rule_format(no_asm)`，再核对得到的完整命题和实际实例化。
`subgoal premises` 命名的前提需要时用 `fact`／`using` 明确传入；
不要将未找到局部事实的 `assumption` 失败误判为目标缺少前提。
直接复用其中一条前提时可写 `fact H(i)`，不要假定 `using H by fact`
会从多个传入事实中自动选择所需的一条。

用 `assume` 引入生成前提时保留其实际项结构；源输出的左结合合取不能直接手写成右结合的平铺合取。
二者虽逻辑等价，Isar 不会自动把另一命题当作当前待引入前提。
可先用 `subgoal premises` 接收实际前提，再证明需要的等价形式。
内层证明成功而外层 `qed` 报无法 refine 时，先用允许的 `print_state` 核对外层目标、前提及绑定，
不要只反复更换内层自动化方法。

`intro allI impI` 会继续引入结论内部的量词和蕴含，不只处理 VC 的外层参数。
例如区间分区结论中的下标及范围可能已经进入 `subgoal premises`，当前目标只剩单个不等式。
应用全称辅助事实时应核对并传入这些新前提，或限制引入步骤；不能仍按未引入的整条结论搜索。

浅嵌入断言是集合时，`derivable1` 展开可能得到逐点量化，而资源引理使用集合包含；先通过 `subset_iff` 对齐陈述形式。弱化规则若在结论中擦除了存储值等参数，需显式实例化中间断言或提供对应的包含事实，不能指望 `simp` 从已不含该参数的结论中恢复其选择。保留源端资源方向和条件。
展开 `exp`、纯命题注入或断言连接词后，目标仍可能是 `m \<in> {m. ...}`；
先以 `mem_Collect_eq` 对齐成员关系，再用 `exI`、`allI` 或算术方法，
不要将尚未展开的集合成员目标当作对象层存在命题或数值不等式。
纯命题注入经化简也可能呈现为 `if P then UNIV else {}`；从已有资源成员关系提取 `P` 时，
可显式使用 `split: if_splits`。不能将未拆分这个条件式导致的自动化失败当作缺少纯前提。

由两个方向的 entailment 证明断言集合相等时，先用 `set_eqI` 固定一个资源，
或显式证明两个集合包含，再使用这两条逐点事实；不要让宽泛的 `blast` 自行选择集合外延性。
单位资源等式也优先分别使用单位存在规律给出见证、使用单位消去规律得到相等，
避免同时展开全部 join 规律进行无界搜索。复杂分离合取的长度事实逐层投影后单独应用，
不把全部堆分解和算术目标交给同一次搜索。

`FunAssertion.SL.unit_join` 使用对象层 `\<forall>n`。
先用 `spec`／`rule_format` 实例化，或从该全称事实显式 `obtain` 当前资源的单位见证。
实际 theorem 的量词和参数以源码和内核项为准。
使用交换、结合等事实时绑定当前实际 join；默认模型使用
`FunAssertion.SL.join_comm` 和 `FunAssertion.SL.join_assoc`。

证明通用 frame、单位或 wand 组装时，通常保留具体存储谓词为原子。
`fun` 生成的递归方程可能已在默认 simp 集合中；需要限制展开时使用明确的
`simp only`／受控规则，而不是用宽泛 `auto simp` 连带展开整个链表或数组。
这只是证明搜索范围的选择，不允许改变生成目标或省略所需资源条件。

已知数据来自有限候选时，先从相应定义得到明确的分类事实，再对具体分支化简；
例如两个手势各有三个候选，应先作3×3分类，不让宽泛 `auto` 在一般列表和完整前提上搜索。
含有整行、整列全称条件时，先实例化所需下标并提取长度或元素事实。
列表读取后的回填恒等式应先恢复原列表，再替换读取值，避免同时化简改变匹配位置。
列表单调性等带下标范围的全称事实，也应先代入所需下标并分别证明范围条件，
再用明确的读写等式重写；不把这些实例化、整数范围和更新位置一起交给宽泛 `blast`。
含素因子、列表见证或成员等价的全称不变式同样处理：先证明所需下标范围，
用 `spec`／`mp` 取出这一行，再显式提取存在见证和各个合取事实。
已确定差别只是边界等式或合取次序时，使用受控 `simp` 等局部步骤，
不要再用 `auto`／`force`／`fastforce` 搜索完整量化不变式。
一处此类搜索过长时，在下一次可编辑窗口同时核对剩余证明中的同类用法，
集中组织明确的实例化和见证步骤；仍须通过真实内核检查，不把超时当作数学反例。

局部事实别名使用 `note H = existing_fact`。
新陈述使用 `have H: "..."` 并提供证明。数字比较和数字列表的 helper 应按源类型显式固定
`int` 等必要类型，不能让不足约束的 numeral 推断成比源端更一般的接口。
应用带对象层全称／蕴含前提的定理时，`rule_format` 也可能改写这些前提；
需要保留其结构时可用 `rule_format (no_asm)`，或对原事实逐次使用 `spec`、`mp`。
先核对实际内核前提，不根据源码变量排列猜测 `[of ...]` 或 `OF` 的参数顺序。
`subgoal` 同时命名前提和参数时使用 `subgoal premises h for x y` 的顺序。
含独立 `TYPE` 参数的目标不能通过合并类型来适配 split。匿名 context 内的局部 split 事实可能
仍绑定其固定类型；需要在另一目标类型上使用时，引用 theory 全限定的已导出多态定理，
并以当前已有的 `RULES` 等事实解除导出前提，再实例化目标的相应类型。不能为此改 statement 或增加规律。
外层 Isar 的绑定及事实名遇到 `next`、`value` 等保留字时需引用或另取局部名；
同名变量可出现在引号内的 HOL 公式，不代表它也可直接作为外层命令的未引用标识符。

## 检查结果

Isabelle 检查的排队与执行分别使用 `QCP_ISABELLE_QUEUE_TIMEOUT_SECONDS` 和 `QCP_ISABELLE_EXEC_TIMEOUT_SECONDS`，默认各1800秒，均须为有限正数。执行预算在取得资源许可后计时，生成命令的预算不变。`QCP_ISABELLE_CHECK_JOBS` 接受 `1` 或 `2`，默认 `2`；内存受限时可显式选择 `1`。同一用户 heap 存储位置有两个执行名额，单并发检查同时占用两名额。不同 workspace 使用相同存储时仍共同遵守该限额。

生成包和案例库检查统一调用 `CPredInterface/tools/private_build.py`，通过 Isabelle2025-2 Scala API 的 `private_dir` 隔离当前 heap、日志和数据库。父依赖在只读许可内核对；缺失或过期时释放读取许可，独占准备，再重新核对。独占更新须等待所有读取者退出，正常独立检查不重建父依赖，结束时再次核对父依赖。私有目录位于临时审计副本内，确认进程清理后才删除；清理未确认的副本保留供核查。显式诊断日志保存在报告目录。不复制整套父 heaps，不启用共享构建数据库服务器或分布式引擎。缓存的 heap 摘要与收据读取也使用读取许可；资源登记位于 `ISABELLE_HEAPS/.qcp-checks/`，不因调用者使用另一进程日志目录而丢失。

私有执行在 `Build_Process.start_session` 创建任务之前核对父 session。父依赖发生变化或检查 session 名已占用公共 heap／日志文件时，检查拒绝启动并保留公共文件。该入口使用 Isabelle2025-2 的调度接口、依赖分析和构建任务。

检查器报告的 `build_runtime` 分开记录资源排队、共享依赖准备、私有检查执行及总耗时；外层 `runtime`／`*-runtime.json` 同时记录命令预算和结果。排队超时不启动 Scala 构建；执行超时、取消和证明失败不是同一结果。旧成功收据不能用于接纳排队失败的新尝试。构建期间冻结输入，证明搜索失败或超时不等于数学反例。

输入冻结从检查命令启动、进入排队时即开始，直到该命令实际退出；不能因尚未取得构建锁就继续补写 manual 或 helper。
需要修改时等待当前检查退出，或按授权使用暂停、清理和恢复流程，然后对新副本重新检查。
排队期间修改导致的输入变化拒绝属于检查边界错误，不是数学反例，也不能复用该次检查作为新输入的验收证据。

准备策略模板的外层子 controller 调用按登记任务数量汇总生成、登记等待及检查阶段的安全上限，确保覆盖内层各自的限额。每项 native 生成使用自身限额，每次检查分别执行排队／执行预算；外层汇总上限不是单次检查的执行预算。

资源许可由操作系统文件锁和 FIFO 准入管理。记录中的时间、PID 或 owner 只用于诊断，不能授权接管锁或终止其他任务。用户授予恢复权限时，main 可使用公开暂停、清理和恢复流程，保留原 owner/attempt；取消完成前冻结输入，恢复后重验实际副本。用户明确要求停止时，不自动恢复。公共取消接口仍暂停整个 run，没有仅取消单条检查的 controller 入口。

Isabelle 专用执行层使用 `isabelle_backend/process.py` 管理每条命令。Windows 在创建进程时即加入独立 Job Object，启用最后一个 Job 句柄关闭时回收所属进程，并且不允许脱离 Job；正常结束、取消和超时均核对活动进程归零。Job 句柄不传给子进程。Linux 使用独立 systemd 临时服务及其 cgroup，`KillMode=control-group`、`SendSIGKILL=yes`；服务主进程通过 pidfd 监视调用者，调用者退出时停止，服务主进程被强杀时由 systemd 回收其余进程。这里的 cgroup 不是 Cygwin/POSIX 进程组，子进程调用 `setsid` 不改变该管理边界。

Linux 默认要求可连接的用户级 systemd 服务管理器、可用的用户 D-Bus 会话，以及 `systemd-run`、`systemctl`、pidfd 和 cgroup v2。可先运行 `systemctl --user is-system-running` 和 `systemd-run --user --wait --pipe --collect /usr/bin/true` 核对环境；仅前者成功不保证服务能启动。`QCP_ISABELLE_SYSTEMD_MODE=system` 仅供具有相应权限的显式系统级环境使用，服务保留调用者的 UID/GID，不自动提权，也不安装或修改系统服务。缺少管理器、D-Bus 或服务启动失败时返回工具错误125，不退回仅依靠进程组终止的方式，也不将其当作数学证明失败。程序环境通过权限为0600的临时输入交接，在服务读取后删除，不写入收据或命令行。日志使用普通文件，避免残留子进程一直占用输出管道。

进程记录默认放在临时目录的 `qcp-isabelle-processes-v1/`，也可用 `QCP_ISABELLE_PROCESS_DIRECTORY` 指定当前用户私有目录；Linux 要求权限0700。每次构建登记 heap 存储、读写方式、执行名额和私有目录，只核对冲突资源的清理记录。正常运行的另一只读检查不是残留进程。清理未确认时不复用其名额，也不更新它可能读取的父 heap；另一不冲突的读取者仍可继续。锁释放、PID 消失或查不到 Job 单独不能证明清理完成。缺少资源身份的记录仍阻止新构建；不与独立管理的共享 heap 构建混用。Linux 服务查询失败也不代表 cgroup 已清空。

Windows 记录保存原会话编号及 guardian 的进程创建时间。只有原 owner 和 guardian 的身份均已退出、
查询位于原 Windows 会话、且对应 Job 已为空或销毁时，才自动恢复清理记录。
恢复记录保留工具失败状态125，不接纳证明或 owner 交付。缺少身份、权限不足或会话不符仍阻止恢复；
不能把没有创建时间的旧 PID 当作新记录的身份，也不能补造旧成功收据。
共用 heap 存储的调用者应使用一致的 Isabelle 用户配置和组件路径；同一源码的不同符号路径
可能使父依赖过期，不能在同一存储上交替使用这类配置反复重建。

公共 `process_adapter.py` 保持不变。独立启动、未经过该调用层的命令和原有外部服务不属于本次 Job／服务的回收范围。

当前平台验收范围见进程回收验证。Windows 包括真实 Isabelle2025-2 构建及隔离的 project／strict 证明包重放；Linux 包括普通用户默认配置、显式系统级配置、真实 systemd/cgroup 异常退出和同版本 HOL 内核测试。Linux 测试使用隔离容器，不是 Linux SimpleC 全库验收；特权容器只用于这项测试，生产用户级后端不要求 Docker 或特权容器。

排查残留 Poly/ML 构建进程时，可只提取其 Cygwin `/proc` 环境中的 `ISABELLE_INIT_SESSION` 路径，再从该文件核对唯一检查 session 和临时目录；不得输出完整环境。终止前重新核对 Windows PID、创建时间及构建命令，防止 PID 重用。进程名、相近启动时间、共享 heap 或高 CPU 占用均不足以授权终止；编辑器及其他任务保持不动。该人工核对不是自动后代回收的实现。

FIFO 请求持有独立操作系统存活锁，进程退出后依锁释放清理失效请求，不按 PID 或文件年龄判定死亡。等待更新的写入者阻止新读取者越过，已有读取者完成后才可更新。旧整次构建锁仅保护进程登记与旧记录核查，不覆盖独立检查执行。策略登记仍使用 workspace 内独立短锁；策略缓存构建与其他父 heap 更新共同取得独占许可。

在允许的调试副本插入 `print_state`，使用当前 handoff 的 `debug-proof` 或 development 检查。Templates 模式到达检查点后，收据链接 `DIAGNOSTICS.json`、原始 XML 快照和完整 `build.log`：包括有序子目标、完整项／类型结构、meta 参数与前提、局部假设、固定／自由／schematic 变量及相关常量全名。HOL 内部量词仍保存在完整项中，不与 meta 参数混同。原生 syntax 日志及可取得的简单 mixfix 信息辅助核对记号，不声称穷尽任意语法翻译。

`constant_definitions` 从内核定义表导出直接出现常量的定义声明，包括真实定义名称、观察到的类型、声明类型实参、完整命题及假设。VC 保持未展开常量时，也可据此核对定义中的量词和蕴含分组。这些 `global-definition-schema` 条目须按当前目标的实际常量实参和类型实例化。导出保留当前证明状态；debug 副本仍只允许插入 `print_state`。

检查失败时核对完整 `build.log` 的首个相关错误及后续错误，不根据摘要中的最后一条错误
推断前面的证明已经通过。辅助引理加载成功也不等于 assigned witness 已证明；
只有当前完整 `group-check` 通过及 controller 接纳，才能登记本组完成。
若 controller 的 `stdout_tail` 被较长收据截断，先读取这次已有的完整日志，
不必仅为取回错误信息重跑构建。未归档完整日志时，可按本次实际 session 名只读查询
相应用户 heap 目录下 `log/<session>` 的无后缀原生文本文件。
目录依实际 Isabelle 安装、用户配置和 ML 平台确定，session 名从当前检查输出或报告获取，
不根据相近时间、其他组日志或猜测的摘要选取。需要新证明状态时仍使用获准的 `print_state`
及 debug/development 接口，已有日志不能代替新副本的正式验收。

私有 heap 已清理时，公共 heap 中可能没有该 session 的日志。托管命令的记录目录仍保存
完整 `stdout.log`／`stderr.log`；默认位于系统临时目录的 `qcp-isabelle-processes-v1/`，
也可由 `QCP_ISABELLE_PROCESS_DIRECTORY` 指定。定位时，将 `record.json` 的 `resource_scope.output`
与本次收据的 `build_runtime.output` 对应，并核对日志中的实际 session 名；PID 或相近时间
不能替代这两项对应。已有完整日志明确指出名称或类型错误时，先按源码集中修正，
不为重新取得同一错误而启动 debug/development 检查；需要新的证明状态时仍使用获准的诊断入口。
可先读取该次 `group-check.json` 的 `build_runtime.output` 和 `session`，
以输出目录中的 UUID 搜索托管目录下的 `record.json`，核对后读取同目录的 `stdout.log`。
私有构建目录已清理，不表示托管日志也已删除。

诊断只在工具生成的临时副本内加入支持 theory 和检查点命令，原 `print_state` 及其模式参数保留，正式文件不变。无活动证明时明确导出 context-only 状态；未到达或导出失败的检查点标记缺失。每次诊断使用独立目录，记录源摘要及原始解码文本中的字符偏移。诊断报告不证明命题成立，`--diagnostics-dir` 仅允许 templates 模式，不能用于 project／strict 验收。ML 诊断模板不进入 production session。

Windows Poly/ML 的快照文件写出不继承 Python 的长路径能力。报告路径过长时，
诊断工具在当前隔离 session 的短临时目录导出 XML，并在临时目录清理前由 Python
归档到原报告目录；`directory` 保留报告位置，`native_snapshot_directory` 记录实际导出位置。
不使用目录链接、盘符映射或 `\\?\` 前缀，不改变原检查命令和证明验收。
原报告及归档 XML 可重复读取；缺失、身份不符或复制失败均不能标成可用。
验证范围见长路径诊断检查。

嵌套括号、量词及断行容易造成前提结构误读。怀疑纯前提被合并或量词作用域错误时，
先核对隔离检查的实际内核项或有序前提，不能仅凭源码缩进报告数学反例。
可先对不含资源的对应拆分目标透明展开，作最小内核证明；区分定义本身与
`intro`、`rule_format` 等步骤之后的证明状态。引入结论中的全称变量和范围条件后，
已有全称前提仍须按该变量实例化，不能因 `assumption` 不能直接闭合便断言前提缺失。
局部 `fix`／`subgoal … for` 的绑定名及 `have` 等声明的事实名都受 Isar 关键字约束；使用不冲突的名称或合法的引用形式，
例如 `text`、`txt`、`values` 都是外层命令，不能只将 `text` 改成 `txt`；可改用 `xs0` 等局部名称，
或在绑定处使用合法引号形式。定义参数若与已导入常量同名，例如 `Relation.total`、`List.upto`，
用显式 `for`／`fixes` 绑定保留其变量身份，不能仅依赖预期类型消除常量捕获。
局部事实可使用 `h_` 等明确前缀；`back`、`specification` 本身也是命令关键字，不直接用作裸事实名。
不把外层语法错误解释为数学或生成目标缺陷。
诊断器写出失败不等于生成公式有错；未确认的判断不得作为修改规格或增加前提的依据。

Windows 本机 Isabelle 需要读取用户 `.isabelle` 配置。若当前 sandbox 已确认不允许此访问，应对原 handoff argv 申请所需执行权限，不要反复先排队再重现同一权限错误；不修改命令参数或绕过路径检查。

Windows 原生进程入口应在初始化时显式配置可执行的 argv，例如 Cygwin `bash.exe --login`
及项目的 `isabelle-bounded.sh`；仅有 PATH 中的 `isabelle.cmd` 不等于直接进程创建可以启动
`isabelle`。后端命令在 run 初始化后固定，不能手工修改状态修复。
Python 子进程输出含 Isabelle 符号时，可在调用环境设置 `PYTHONIOENCODING=utf-8`，避免 GBK
编码异常遮住实际检查错误；完整 `build.log` 与最终检查状态仍须核对，编码错误不是证明失败。

目标定型、模板加载、QCP 完成和全内核完成是不同状态。QCP 政策允许原始 auto 文件中的 `sorry`，不允许 manual、helper、案例库或策略证明中的占位证明。策略必须独立证明，不能依赖程序 auto/manual。

四种检查模式的临时 session 均使用 `quick_and_dirty=false`，包括 templates 和 project。
允许的显式 `sorry` 只在隔离检查副本的相应证明内局部开启该选项，正式文件不变；
templates 对生成的证明模板作此处理，project 只处理摘要及分类已核对的 auto 文件，strict 不作此处理。
全 session 开启会让 `Goal.prove_sorry` 跳过部分包生成的证明，例如递归定义所需的内部事实。
此类依赖不属于登记的外部 auto 信任范围，不能通过过滤审计事实来接纳。
模板能加载与其证明已完成仍是两项独立检查。

有策略依赖的 `project`／`strict` 默认复用经完整严格审计的策略父 heap。
缓存绑定当前策略、支持库、配置、profile、检查器、production 输入及实际 Isabelle heap；
仅凭既有成功报告或同名策略不可复用。命中仍检查摘要及当前父构建图，检查后核对输入未变。
缺失或损坏的缓存建立新的严格父 session，不删除共享 heap。`--no-strategy-heap-cache`
仅关闭性能缓存，不放宽策略独立证明、manual/helper 或 auto 分类的检查。
首次创建缓存有额外耗时；缓存命中与独立严格验收必须分别报告。
无清单策略的临时复验使用缓存中经逐文件核对的固定源码副本，父 heap 和消费者解析到同一位置；
原正式文件仍在检查前后核对。隐藏缓存目录不参与案例库源文件发现。

策略头文件导入的共享 session 库直接作为构建依赖；当前策略 session 自身的库及其本地依赖复制到独立策略目录。共享库和本地库源码均参与版本核验，本地副本须与源码逐字节一致。同一输出目录的文件名冲突以及证明、目标或 proof helper 作为库输入时均报错。

程序与策略共用专用库时，在共用头文件中导入策略 session 下的该库；生成该策略 session 本身时，同一导入按本地 theory 处理。两者使用相同的常量 application，不把策略自身正确性接口写入其库导入。案例库仍须独立严格检查，策略副本须与源码逐字节一致。

整包审计遇到本地副本与显式 qualified import 同名时，只有登记依赖目录的 ROOT 能唯一确定该 session、且两份源码逐字节一致，才复用那个祖先的 theory 身份。不把本地副本作为第二个同名 theory 合并；该祖先仍须进入实际 theory 覆盖和完整事实 oracle 审计。收据记录对应关系与外部源码摘要，输入变化、缺失或身份歧义均失败。

Owner 报告仍严格使用既有 `completed`／结构化 `blocked` 合同。Controller 在 owner 停止写入后独立验收，执行合并、父级检查和正式发布；owner 不直接写回正式 manual。

## 输入版本与历史反馈

生成入口和策略版本摘要使用 `bin/windows/` 或 `bin/linux/` 中的工具。策略版本包含实际生成器的摘要和公开生产输入，
不读取库内 `maintenance/` 的 ML 文件；维护资料变化不能使相同公开输入的策略任务失效。

### Annotation 重试

失败 VC 从原 annotation 的 `after` 快照读取；Isabelle 使用该快照的 `ISABELLE_GOALS.tsv`
确定 manual／auto／split 身份，保留 `TYPE` 参数和父子关系。Annotation 历史同时保存 ROOT、文件摘要清单、
生成器记录以及实际解析的源文件和头文件，并由 `ISABELLE_HISTORY.json` 绑定 run、attempt、stage 和每个文件的 bytes。
只有完整归档后才能接纳；未提交完的归档可按相同内容重放，已有不同内容不覆盖。

历史反馈必须具备与归档 theory 匹配的清单和完整性依据；缺失或错配时拒绝读取，
不能用当前同名目标或重新生成的目标代替历史输入。
group 反馈另外核对原 assignment、命题、实际上下文及输入。专用实现为
`vc-proving/isabelle_backend/history.py`，公共入口只做后端委托和元数据冻结。

重试保留原 annotation owner 和既有 `failed_vcs`／`vc_comparisons` 协议，不自动解冻规格。
新义务可在重新生成后进入 auto；comparison 的 `resolved` 不是证明完成，仍需独立 VC 检查及最终验收。

`spec_freeze.py` 冻结实际源注解和依赖输入。删除或替换冻结路径、改动名称绑定或导入
仍需报告；不能通过删去依赖登记绕过输入检查。
