# C 对象与资源

涉及嵌套对象、指针引用、初始化、回收或 ownership 转移时使用。本指南帮助选择和检查已有 representation；写入边界、空间 predicate 的可用性和命令仍以 workflow 与[知识规则](spec-and-contract-knowledge.md)为准。

## 对象与逻辑值

先读取当前配置下目标 C 实际访问的对象、字段、字节范围及必要调用上下文，再选择已有表示。题意决定正确结果；C 决定参数、layout、访问和资源变化。读取外部函数不使其自动成为当前验证目标。

对每个逻辑分量检查：它是否有题意、对外行为或 representation 的依据；是否需要跨调用保留；是否能由其他分量推导。只为局部证明存在的 cursor、临时变量或循环控制状态不进入对象的 abstract state。类型选型继续遵守知识规则，不因 C 有一个 struct 就新建一个 Record。

数学结果、pure validity 和空间 ownership 分开表达。不进入数学 spec 的 scratch memory，仍可能需要拥有；pure proposition 和 `emp` 不提供 load/store 权限。

## Ownership

先区分指针承担的是 array/buffer view、单个 cell，还是仅作为逻辑值传递的地址。单个出参使用当前接口支持的对应类型 cell 资源；`T **slot` 中保存指针的 cell 与其 pointee 分别建模。不要因参数类型是指针就默认使用数组，也不要用长度为 1 的数组包装来掩盖 cell 类型或权限不匹配。单纯传递地址不自动要求拥有它指向的对象；以实际解引用和 callee contract 为准。

对实际访问的内存区分：

- known-owned：拥有地址，并知道所需的值或结构；
- unknown-owned：拥有地址，但值被隐藏或尚未初始化；
- not-owned：当前没有该地址的权限。

拥有未知值不代表可以直接读取未初始化内存。每个 load/store 都要有匹配的空间资源和所需前态；同一状态下不重复拥有同一片内存。

指针字段的 ownership 只覆盖保存指针的 cell，不自动拥有 pointee。物理内嵌对象不能同时计入外层 whole-struct 和内层 ownership；容器 link 与 payload 按已有接口分工。`memset`、`memcpy` 按实际完整字节范围检查，不只看有数学含义的字段。

已有 predicate 能表达 layout 和 ownership 时直接复用，局部访问后按已有规则合回资源。不为每次字段读写新建 focus/cursor wrapper，也不创建新的基础空间 predicate 或同义 representation。缺少接口时，在 `agent_output.md` 写明实际对象、缺失资源及已有接口为何不适用，按现有 workflow 处理。

## 初始化与资源变化

初始化从实际拥有的原始资源出发，不能假定入口已经满足运行时 invariant。对当前目标涉及的初始化、正常操作、失败回滚、删除与回收路径，依次检查：

    入口资源
      -> 每个 load/store 所需的权限与值
      -> 具体更新对应的抽象变化
      -> 资源的归还、释放或转移
      -> 出口资源与应保持的内容

特别检查 partial initialization 和 early return。释放后的资源不能继续归还或访问；转移后的资源只由接收方拥有。未修改且仍由本 contract 负责的资源应保持，不能为精简 annotation 而丢弃。

为每项出口资源找出建立依据：入口资源的保持、实际覆盖该范围的写入，或已检查的 callee contract。入口未初始化且只写一部分时，不能归还表示整块已初始化的 `full_shape` 或 `full`。写入数量必须连接实际计数器或返回值；未写部分按入口状态保持，需要时保留精确内容。具体数组形态按[数组指南](array-string-guide.md)选择；同样检查失败路径、全局工作区和函数局部 `static`。无法命名 static 资源时记录实际工具限制，不因外部模板要求就自动提升变量或改写 C。

涉及同步或共享资源时，沿用当前依赖已经支持且适用的协议；不凭空创建 token，也不把其他模块的完整 invariant 当作当前 case 已拥有的资源。

## 记录与修正

简单对象直接检查 annotation。对象较复杂时，可在现有 `agent_output.md` 中简要列出对象、状态、对应 predicate 和资源归属；只记影响设计的结论或缺口，不复制 formal definitions。

Predicate 的 layout、参数或 ownership 改变后，复查受影响的 contract、循环和调用；predicate 已正确而只缺证明事实时，按现有 annotation/proving 分工处理。用户 spec 的变更仍遵守确认与 unfreeze 规则。
