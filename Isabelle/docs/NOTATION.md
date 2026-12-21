# Isabelle 记号参考

本文按库列出可用记号、Rocq 对照、plain 编码和作用范围。案例使用其导入的库记号。

“Isabelle plain 编码”指可写入 `.thy` 文件的符号拼写，如 `\<longrightarrow>\<^sub>p`。
ASCII 记号的两列相同；源码直接包含 Unicode 字符时（例如 `->ₛ`），plain 列也保留该字符。
表格中的竖线转义仅用于 Markdown，实际 Isabelle 输入使用普通 `|`。

第一次使用某项记号时，先看表中的作用范围和显式形式；启用方式见第7节。

## 1. 使用原则和范围

- 运算含义、参数方向和源解析结构以 Rocq 为依据。记号不增加定义、规律、证明前提或自动化能力。
- 区分 HOL／Pure 逻辑、对象逻辑、显式 setoid 和内存断言；同一外观可能绑定不同实例。
- locale 记号随相应接口使用；bundle 必须在所需声明块启用。全局记号与标准库语法不能一概声称是局部的。
- 各库独立类型和字典不因记号相同而合并。明确函数调用始终是无歧义的备用接口。
- 表格列出项语法；证明 method 在相关库说明中介绍。

| 库 | 项语法入口与边界 |
| --- | --- |
| Common | HOL option do 语法；`option_monad_scope` |
| ListLib | HOL list／索引及源函数；前缀、后缀和连续子列表使用 presuffix_syntax |
| SumLib | sumlib_range_syntax：选择源区间枚举实例的局部求和输入记号 |
| GraphLib | tarjan_tree_syntax：四个树字段投影；闭包、列表、最值及 Proper 复用对应库接口 |
| CompCert_Lib | Word／整数操作；按需启用 HOL `bit_operations_syntax` |
| SetsClass | HOL 集合／关系及显式 operations；`SetsNotation.scope` 当前为空 bundle |
| FP | `order_scope`、全局 `rconcat` 记号及共享 Proper 语法 |
| AUXLib | 复用 FP order／Proper 记号；EqDec、树和列表主要显式调用 |
| MonadLib | 显式字典 `MonadNotation`；StateRel／MonadErr 的 monad／program／safety bundles，以及 Option／List／Set 的局部 scope |
| Unifysl | 语言、judgement、Relation locales 及 demo932 接口记号 |
| SimpleC_SL | DerivedPred／存储证明 context、CNotation 和整数 bundle |
| InsertionSort | 使用 SimpleC_SL 的具体规则实例及列表／整数记号 |

## 2. Unifysl 与对象逻辑

| 含义 | Rocq 常见写法 | Isabelle 显示 | Isabelle plain 编码 | 显式形式 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| 蕴含 | `x --> y` | `x ⟶ₚ y` | `x \<longrightarrow>\<^sub>p y` | `impp x y` | MinimumLanguage／相应实例 |
| 合取 | `x && y` | `x && y` | `x && y` | `andp x y` | AndLanguage／相应实例 |
| 析取 | `x \|\| y` | `x \|\| y` | `x \|\| y` | `orp x y` | OrLanguage／相应实例 |
| 等价联结词 | `x <--> y` | `x <--> y` | `x <--> y` | `iffp x y` | IffLanguage／相应实例 |
| 否定 | `~~ x` | `~~ x` | `~~ x` | `negp x` | NegLanguage／相应实例 |
| 假、真 | `FF`、`TT` | `FF`、`TT` | `FF`、`TT` | `falsep`、`truep` | 对应语言；demo932 仅提供 TT |
| 分离合取 | `x * y` | `x ⋆ₚ y` | `x \<star>\<^sub>p y` | `sepcon x y` | SepconLanguage／相应实例 |
| 分离蕴含 | `x -* y` | `x -⋆ₚ y` | `x -\<star>\<^sub>p y` | `wand x y` | WandLanguage／相应实例 |
| 纯命题注入 | `!! P` | `⌈P⌉ₚ` | `\<lceil>P\<rceil>\<^sub>p` | `coq_prop P` | CoqPropLanguage／相应实例 |
| 满足关系 | `m \|= x` | `m \|= x` | `m \|= x` | `satisfies m x` | Base.Semantics |
| 可证明 | `\|-- x` | `⊢ₚ x` | `\<turnstile>\<^sub>p x` | `provable x` | Provable／相应实例 |
| 上下文推导 | `Φ \|--- x` | `Φ \|--- x` | `Φ \|--- x` | `derivable Φ x` | Derivable |
| 单前提推导 | `x \|-- y` | `x \|-- y` | `x \|-- y` | `derivable1 x y` | Derivable1 |
| 逻辑等价关系 | `x --\|\|-- y` | `x --\|\|-- y` | `x --\|\|-- y` | `logic_equiv x y` | LogicEquiv |
| Kripke 可达 | `x <= y` | x ≼<sub>K</sub> y | `x \<preceq>\<^sub>K y` | `Krelation x y`，或该 context 的 R | Relation／相关模型 context |

demo932 的 DerivedNamesSig、规则接口及 Facade 继承适用记号；不能仅因导入 Facade 就在任意 HOL context 中使用对象逻辑运算符。

## 3. 关系、偏序与不动点

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 显式形式 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| 函数保持关系 | `RA ==> RB`（Morphisms） | `RA ⇒ᵣ RB` | `RA \<Rightarrow>\<^sub>r RB` | `respectful RA RB` | Proper_Support 的 proper_relation_syntax |
| 指定 order 字典 | `x <= y`（order_scope，RA 隐式） | RA : x ≼<sub>F</sub> y | `RA : x \<preceq>\<^sub>F y` | `order_rel RA x y` | FP order_scope；AUX relations 复用 |
| 指定 equiv 字典 | `x == y`（order_scope，EA 隐式） | EA : x ≈<sub>F</sub> y | `EA : x \<approx>\<^sub>F y` | `equiv EA x y` | 同上 |
| 带轨迹关系组合 | `X • Y`（sets_scope） | X •<sub>R</sub> Y | `X \<bullet>\<^sub>R Y` | `rconcat X Y` | FP.SetsFixedpoints，全局记号 |

冒号左侧是实际 record 字典，后方是两个数据参数；调用时须明确所选字典。rconcat 接收含 accumulator／轨迹的关系。

`Proper R f` 当前使用函数形式，没有新增专门运算符。`proper_relation_syntax` 各库共用，启用示例：

```isabelle
context includes proper_relation_syntax
begin
  lemma relation_notation:
    "(RA \<Rightarrow>\<^sub>r RB) f g = respectful RA RB f g"
    by simp
end
```

SetsClass 的 `SetsNotation.scope` 保留模块的语法入口，但没有自行绑定抽象 SETS 的 ∪／∩ 等操作。HOL 集合符号只表示 HOL set；不能把它们自动当成任意 SETS instance 的 operation。

## 4. Common、列表、整数与位运算

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 显式形式／说明 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| Option 绑定 | `do x <- m ; n`；tuple 用 `do x,y <- m ; n` | `do { x ← m; n }` | `do { x \<leftarrow> m; n }` | Option bind；支持 tuple pattern | Common.Notations 导入的 HOL Monad_Syntax |
| 条件检查 | `check P ; m` | `check P ; m` | `check P ; m` | `option_check P m` | option_monad_scope |
| 列表构造／连接 | `x :: xs`、`xs ++ ys` | `x # xs`、`xs @ ys` | `x # xs`、`xs @ ys` | HOL list constructor／append | 标准 HOL |
| 列表字面值 | `[a;b;c]`（ListNotations） | `[a,b,c]` | `[a,b,c]` | HOL list | 标准 HOL |
| 有限整数区间求和 | `sum (fun i => lo <= i < hi) (fun i => f i)`；源无专用记号 | `ZSUM i = lo ..< hi. f i` | 同左，ASCII | Finite_Operations.sum (finite_Z_range lo hi) (λi. lo ≤ i ∧ i < hi) (λi. f i) | SumLib.sumlib_range_syntax，仅输入展开 |
| 前缀 | `xs is_a_prefix_of ys` | `xs is_a_prefix_of ys` | 同左，ASCII | `Presuffix.is_prefix xs ys` | ListLib.presuffix_syntax |
| 后缀 | `xs is_a_suffix_of ys` | `xs is_a_suffix_of ys` | 同左，ASCII | `Presuffix.is_suffix xs ys` | 同上 |
| 连续子列表 | `xs is_a_sublist_of ys` | `xs is_a_sublist_of ys` | 同左，ASCII | `Presuffix.is_sublist xs ys`；不同于允许跳过元素的 is_subsequence | 同上 |
| 列表下标 | `nth n xs d`（带默认值，非无条件等同） | `xs ! n` | `xs ! n` | HOL nth，不等同于 Znth | 标准 HOL |
| 函数更新 | `vmap_update f x v`（函数，无专用记号） | `f(x := v)` | `f(x := v)` | fun_upd；VMap 的底层更新 | 标准 HOL |
| 位否定 | `Z.lnot x`（函数） | `NOT x` | `NOT x` | HOL bit not | bit_operations_syntax |
| 位与／或／异或 | `Z.land x y`、`Z.lor x y`、`Z.lxor x y`（函数） | `x AND y`、`x OR y`、`x XOR y` | `x AND y`、`x OR y`、`x XOR y` | HOL bit operations | 同上 |
| 向零截断商 | `x ÷ y`（Z.quot） | `x ÷ y` | `x \<div> y` | `zquot x y`，不是 floor div | CPredInterface.qcp_integer_notation |
| 向零截断余数 | `x % y`（IntLib，Z.rem） | `x % y` | `x % y` | `zrem x y`，不是 floor mod | SimpleC IntLib.simplec_int_notation；CPredInterface.qcp_integer_notation |

CompCert、AUX int_auto 和 SimpleC IntLib 使用或复用位语法；客户端按需启用，不依赖某个导入偶然留下的局部状态。Znth、Znth_error、Zlength、signed、unsigned、repr 和 EqDec 使用实际源函数名，没有为它们虚构新的运算符。`nth n xs d` 与 `xs ! n` 只在合法索引上有直接对应；越界默认值及负索引行为须使用相应源接口，不能从符号对照推断无条件等价。

以下是各库共同使用的 HOL／Pure 符号；Rocq 列列出源表述角色。使用时按表格区分逻辑层次：

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 所属层 |
| --- | --- | --- | --- | --- |
| HOL 合取／析取 | `P /\ Q`、`P \/ Q` | `P ∧ Q`、`P ∨ Q` | `P \<and> Q`、`P \<or> Q` | HOL bool；不等于 andp／orp |
| HOL 蕴含／等价 | `P -> Q`、`P <-> Q` | `P ⟶ Q`、`P ⟷ Q` | `P \<longrightarrow> Q`、`P \<longleftrightarrow> Q` | HOL bool；不等于 impp／iffp |
| 元层前提／全称 | 定理前提／`forall x, P x`；无独立 Pure 层记号 | `P ⟹ Q`、`⋀x. P x` | `P \<Longrightarrow> Q`、`\<And>x. P x` | Pure；不等于对象层量词 |
| HOL 全称／存在 | `forall x, P x`、`exists x, P x` | `∀x. P x`、`∃x. P x` | `\<forall>x. P x`、`\<exists>x. P x` | HOL；不等于 allp／exp |
| 函数类型／函数项 | `A -> B`、`fun x => f x` | `'a ⇒ 'b`、`λx. f x` | `'a \<Rightarrow> 'b`、`\<lambda>x. f x` | 类型箭头／HOL lambda |
| 成员／包含 | `x ∈ X`、`X ⊆ Y`（SetsNotation） | `x ∈ X`、`X ⊆ Y` | `x \<in> X`、`X \<subseteq> Y` | HOL set，或已证明的具体表示 |
| 集合并／交 | `X ∪ Y`、`X ∩ Y`（SetsNotation） | `X ∪ Y`、`X ∩ Y` | `X \<union> Y`、`X \<inter> Y` | HOL set，不自动选择抽象 SETS 字典 |
| 顺序比较 | `x <= y`、`x >= y`（数值 scope） | `x ≤ y`、`x ≥ y` | `x \<le> y`、`x \<ge> y` | HOL 顺序，不自动等于 setoid order |

## 5. MonadLib 的字典、程序与安全性语法

### 5.1 字典和具体分支

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 展开形式／条件 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| 指定字典绑定 | `x <- c ;; d`（字典由隐式实例提供） | `x <-[D] c;; d` | `x <-[D] c;; d` | `Monad.bind D c (λx. d)` | Monad.MonadNotation |
| 指定字典顺序执行 | `c ;; d`（隐式字典） | `c ;;[D] d` | `c ;;[D] d` | `Monad.bind D c (λ_. d)` | 同上 |
| 指定字典返回 | `return x`（隐式字典） | `return[D] x` | `return[D] x` | `Monad.ret D x` | 同上 |
| 指定 fmap 字典 | `f <$> x`（隐式字典） | `f <$>[D] x` | `f <$>[D] x` | `FMap.fmap D f x` | 同上 |
| 字典 operator／section | `(≫=) f c`、`(f ≫=.) c`、`(.≫= c) f`；BIND_* 是目标端适配名称 | `BIND_OP[D] f c`、`BIND_LEFT[f][D] c`、`BIND_RIGHT[c][D] f` | `BIND_OP[D] f c`、`BIND_LEFT[f][D] c`、`BIND_RIGHT[c][D] f` | 三者按当前位置展开为 `Monad.bind D c f` | 同上 |
| 具体分支绑定 | `x <- c ;; d`；pattern 为 `' pat <- c ;; d` | `x <- c;; d` | `x <- c;; d` | bind 使用选定 state_rel_monad 字典 | StateRelBasic.monad_syntax 或 MonadErrBasic.monad_syntax |
| 具体顺序执行／返回 | `c ;; d`、`return x` | `c;; d`、`return x` | `c;; d`、`return x` | 同一个具体字典 | 同上 |
| 中缀绑定 | `m ≫= f` | `m >>= f` | `m >>= f` | `Monad.bind D m f` | 同上 |
| operator／section | `(≫=)`、`(m ≫=.)`、`(.≫= f)` | `(>>=)`、`(m >>=.)`、`(.>>= f)` | `(>>=)`、`(m >>=.)`、`(.>>= f)` | 按 bundle 的 translations 选择 helper | 同上 |

两个 monad_syntax bundle 外观相同但选择的字典不同；不要同时启用而依赖解析器猜测。通用 Monad／FMap 是固定类型特化的 record，不等同于任意一等高阶类型构造器。

### 5.2 程序和安全性

下表中 A 代表 StateRelBasic，或 MonadErrBasic／MonadErrLoop 的对应操作。

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 展开形式 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| 更新状态 | `UPDATE s := e` | `UPDATE s := e` | `UPDATE s := e` | `A.update' (λs. e)` | StateRelBasic.prog_syntax／MonadErrLoop.progerr_syntax |
| 条件分支 | `IF s, b THEN c ELSE d FI` | `IF s, b THEN c ELSE d FI` | `IF s, b THEN c ELSE d FI` | `A.if_else (λs. b) c d` | 同上 |
| 单分支条件 | `WHEN s, b THEN c END` | `WHEN s, b THEN c END` | `WHEN s, b THEN c END` | `A.If (λs. b) c` | 同上 |
| while 循环 | `WHILE s, b DO c END` | `WHILE s, b DO c END` | `WHILE s, b DO c END` | `A.whileP (λs. b) c` | 同上 |
| 区间循环 | `FOR i FROM lo TO hi DO c END` | `FOR i FROM lo TO hi DO c END` | `FOR i FROM lo TO hi DO c END` | `A.range_iter lo hi (λi _. c) ()` | 同上 |
| 无初值循环 | `LOOP c END` | `LOOP c END` | `LOOP c END` | `A.repeat_break_noin c` | 同上 |
| 有初值循环 | `REPEAT ' p FROM a DO c END` | `REPEAT ' p FROM a DO c END` | `REPEAT ' p FROM a DO c END` | `A.repeat_break (λp. c) a` | 同上 |
| 退出／继续值 | `BREAK a`、`NEXT a` | `BREAK a`、`NEXT a` | `BREAK a`、`NEXT a` | `A.break a`、`A.continue a` | 同上 |
| unit 继续 | `CONTINUE` | `CONTINUE` | `CONTINUE` | `A.continue ()` | 同上 |
| 非确定选择 | `CHOOSE { c1 \| c2 \| … }`（2至6项） | `CHOOSE { c1 \| c2 \| … }` | `CHOOSE { c1 \| c2 \| … }` | choice 的右嵌套；支持2至6项 | 同上 |
| 指定结果安全性 | `P -@ c -⥅ Q ♯ a` | `P -@ c -~> Q # a` | `P -@ c -~> Q # a` | `hs_eval c P Q a` | safeexec_lib.safety_syntax／monadesafe_lib.safety_syntax |
| 存在结果安全性 | `P -@ c -→ Q` | `P -@ c --> Q` | `P -@ c --> Q` | `∃a. hs_eval c P Q a` | 同上 |

变量 s／i／p 在程序语法中形成实际 binder，不能随意替换为普通字符串；输出应避免捕获。`P -@ c --> Q` 中的 --> 是 bundle 内完整 mixfix 的一部分，不是对象逻辑 impp。

### 5.3 Option、List 与 Set

以下 bundle 必须按分支选择，MAP、CHOOSE 等同形记号不能同时启用后依靠短名称推断实例。

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 展开形式／条件 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| Option 映射 | `MAP e FOR x IN m` | `MAP e FOR x IN m` | `MAP e FOR x IN m` | `OptionBasic.option_map (λx. e) m` | OptionBasic.optprog_scope |
| List 映射 | `MAP e FOR x IN l` | `MAP e FOR x IN l` | `MAP e FOR x IN l` | `List.map (λx. e) l` | ListBasic.listprog_scope |
| List 选择 | `CHOOSE {a \| b \| …}`，2至6项 | `CHOOSE {a \| b \| …}` | `CHOOSE {a \| b \| …}` | 列表连接，保留顺序与重复项 | 同上 |
| Set 测试 | `assume P` | `assume P` | `assume P` | `SetBasic.test P`，结果为 unit 的谓词程序 | SetBasic.setprog_scope |
| Set 绑定／返回 | `x <- c ;; d`、`c ;; d`、`return x` | `x <- c;; d`、`c;; d`、`return x` | `x <- c;; d`、`c;; d`、`return x` | SetMonad.bind／ret，不带状态参数 | 同上 |
| Set 选择 | `CHOOSE {a \| b \| …}`，2至6项 | `CHOOSE {a \| b \| …}` | `CHOOSE {a \| b \| …}` | SetBasic.choice 的右嵌套 | 同上 |
| Set 循环 | `REPEAT ' p FROM a DO c END` | `REPEAT p FROM a DO c END` | `REPEAT p FROM a DO c END` | `SetBasic.repeat_break (λp. c) a`，p 可为 tuple pattern | 同上 |
| Set 累加区间循环 | `FOR i FROM lo TO hi WITH ' p := a DO c END` | `FOR i FROM lo TO hi WITH p := a DO c END` | `FOR i FROM lo TO hi WITH p := a DO c END` | `SetBasic.range_iter lo hi (λi p. c) a`，自然数半开区间 | 同上 |
| Set 退出／继续 | `BREAK b`、`NEXT a`、`CONTINUE` | `BREAK b`、`NEXT a`、`CONTINUE` | `BREAK b`、`NEXT a`、`CONTINUE` | break／continue；CONTINUE 为 continue () | 同上 |

计算与绑定展开测试见 [Container_Branches_Test](../MonadLib/Tests/Containers/Container_Branches_Test.thy)
及 [Set_Branch_Test](../MonadLib/Tests/Containers/Set_Branch_Test.thy)。

## 6. SimpleC_SL 的表达式和断言

Printer 的 `qcp_c_notation` 局部复用 `simplec_c_notation`，不叠加另一份
`&(...)` 地址语法。`qcp_integer_notation` 提供截断商 `x \<div> y`、
截断余数 `x % y` 和标准位运算语法；策略 floor division 仍使用独立的
`qcp_strategy_div`。显式外部 term 对应可使用 input-only 局部简名，展开后必须
保留原先指定的完整函数及 operation 实参；不能按短名称猜测实例。

### 6.1 CNotation 表面语法

此语法由 `simplec_c_notation` bundle 提供；sizeof 和地址求值还要求对应的实际 operation context。
printer 在选定的 `qcp_selected_env` 下，用 `field_address_for_arch` 和 `sizeof_for_arch`
打印字段地址和大小，指针大小取自当前架构。普通查询直接返回值；缺失的大小为 0，
字段地址回退到当前基址，字段类型回退到所属对象类型。需要区分缺失和合法偏移 0 时使用
`*_opt`，需要同时检查架构时使用 `checked_*`。
它不改变上述通用 bundle 的含义，避免较大生成公式反复展开重合的 C 表达式解析路径。

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 展开形式／条件 |
| --- | --- | --- | --- | --- |
| 空指针 | `NULL`（常量） | `NULL` | `NULL` | CNotation.NULL |
| 基本类型大小 | `sizeof(INT)`、`sizeof(BOOL)` 等 | `sizeof(INT)`、`sizeof(BOOL)` 等 | `sizeof(INT)`、`sizeof(BOOL)` 等 | `sizeof_front_end_type FET_int`、FET_bool 等 |
| 命名类型大小 | `sizeof(struct n)`、`sizeof(union n)`、`sizeof(n)` | `sizeof(struct n)`、`sizeof(union n)`、`sizeof(n)` | `sizeof(struct n)`、`sizeof(union n)`、`sizeof(n)` | FET_struct／FET_union／FET_alias；未知大小为 0 |
| 类型标签 | `p # INT`、`p # BOOL` 等 | `p # INT`、`p # BOOL` 等 | `p # INT`、`p # BOOL` 等 | `RE_const p FET_int`、FET_bool 等 |
| 命名类型标签 | `p # struct n`、`p # n` | `p # struct n`、`p # n` | `p # struct n`、`p # n` | `RE_const p (FET_struct n)`／FET_alias |
| 指针字段 | `p ->ₛ f`（custom lvalue entry） | `p ->ₛ f` | `p ->ₛ f` | `LE_arrow_field p f`；ₛ 为当前原始 Unicode token |
| 普通字段 | `p .ₛ f`（custom lvalue entry） | `p .ₛ f` | `p .ₛ f` | `LE_dot_field p f`；同上 |
| 数组下标 | `p[i]` | `p[i]` | `p[i]` | `LE_array_subst p i` |
| 指针加／减 | `p + i`、`p - i`（custom rvalue entry） | `p + i`、`p - i` | `p + i`、`p - i` | `RE_add_pi p i`／RE_sub_pi；在 C 表达式非终结符中 |
| 取地址 | `&(p)`（表达式／求值入口依 scope 区分） | `&(p)` | `&(p)` | 地址表达式为 RE_addr_of；求值入口使用 eval_addr_expr |

基本类型 token 包括 INT、BOOL、CHAR、INT64、SHORT、UINT、UCHAR、UINT64、INT128、UINT128、USHORT、FLOAT、DOUBLE、LONGDOUBLE 和 PTR。字符串变量的取地址路径先构造 LE_var；地址表达式与求值结果不能混为一谈。

`+`、`-`、`#` 和 `&(...)` 的解释受 C 表达式类别及期望类型约束。在语法有歧义的位置使用括号、类型标注或显式 constructor；bundle 并不证明地址契约相容或消除有效性条件。

### 6.2 断言记号

| 含义 | Rocq 对照 | Isabelle 显示 | Isabelle plain 编码 | 显式形式 | 作用范围 |
| --- | --- | --- | --- | --- | --- |
| 纯断言 | `“ P ”`（sac_scope） | `⌈P⌉ₚ` | `\<lceil>P\<rceil>\<^sub>p` | coq_prop P | DerivedPred_Operations |
| 断言合取 | `P && Q` | `P && Q` | `P && Q` | andp P Q | 同上 |
| 断言析取 | `P \|\| Q` | `P \|\| Q` | `P \|\| Q` | orp P Q | 同上及相关数组 context |
| 分离合取 | `P ** Q`（sac_scope） | `P ⋆ₚ Q` | `P \<star>\<^sub>p Q` | sepcon P Q | 同上 |
| entailment | `P \|-- Q` | `P \|-- Q` | `P \|-- Q` | derivable1 P Q | DerivedPred_Operations／存储证明 context |
| 断言等价 | `P --\|\|-- Q` | `P --\|\|-- Q` | `P --\|\|-- Q` | logic_equiv P Q | 同上 |
| 真断言 | `TT` | `TT` | `TT` | truep | DerivedPred_Operations |

这些断言复用 Unifysl 的接口，但当前局部优先级可以不同。没有声明的 typed-store、数组或字符串 shorthand 使用实际函数名；不能因支持 `p # BOOL` 就宣称 `x # Bool |-> v` 也已支持。

CPredInterface 的 native 程序／策略输出使用已有的 `⌈P⌉ₚ` 表示纯命题注入，
不另定义逻辑操作。`qcp_sac` 中的 `PURE P` 写法仍可用于证明；生成公式优先使用表中的纯断言记号。
匿名证明上下文在解释当前 operations／rules 后也可局部启用 `qcp_sac`，使用 `**`、`-*`、`|--`、
`--||--`、`&&`、`||`、`TT`、`emp` 及两种纯命题注入写法。`emp` 和 `TT` 按原子项解析，
可直接作为函数实参；局部上下文结束后不向外层引入这些记号。

## 7. 优先级、启用与检查

- Unifysl：~~ 的参数优先级70；&&／⋆ₚ 左结合65，|| 左结合60；对象蕴含／wand 右结合55，iffp 非结合50。judgement 及满足关系为40，logic_equiv 为39。
- SimpleC DerivedPred_Operations：|| 右结合60，entailment 与 logic_equiv 为70；StoreAux 内另有40／39的局部声明。不能把 Unifysl 优先级统一套到所有断言 context。
- FP order／equiv 记号为50，三个参数要求51；rconcat 右结合12；respectful 右结合55。
- Monad 各 bundle 的语法优先级以源码 mixfix 为准，跨多种 bundle 的表达式宜显式加括号。

启用 bundle 的声明块示例：

```isabelle
context includes option_monad_scope
begin
  lemma check_example: "check True ; Some x = Some x"
    by simp
end
```

输入 plain 编码后 jEdit 可以显示其符号形式，两种写法引用相同操作。用户输入按表格中的拼写；mixfix 声明的引号转义、换行控制符 / 和 placeholder _ 属于语法声明本身。

实际解析及作用域检查分别见：

- [Unifysl Notation_Test](../unifysl/Tests/Notation_Test.thy)；
- [Common Notations_Test](../Common/Tests/Notations_Test.thy)；
- [Monad_Syntax_Test](../MonadLib/Tests/Monad_Syntax_Test.thy)、[Program_Syntax_Test](../MonadLib/Tests/Program_Syntax_Test.thy)；
- [CNotation_Syntax_Test](../SeparationLogic/Tests/CNotation_Syntax_Test.thy)、[CNotation_Expression_Syntax_Test](../SeparationLogic/Tests/CNotation_Expression_Syntax_Test.thy)。

未声明的记号使用显式函数接口。

## 8. Rocq 对照依据

Rocq 对照列区分原有记号、标准库／项目函数和目标端新增适配。隐式字典不出现于源记号外观，不意味着没有实际实例参数；HOL 数值／集合符号也不自动代替抽象 setoid／SETS 操作。

- 关系与 FP：[PartialOrder_Setoid.v](../../Rocq/fixedpoints/PartialOrder_Setoid.v)、[SetsFixedpoints.v](../../Rocq/fixedpoints/SetsFixedpoints.v)；`==>` 来自源 Morphisms 的 respectful 表述。
- Common／集合／更新：[Notations.v](../../Rocq/Common/Notations.v)、[SetsDomain.v](../../Rocq/sets/SetsDomain.v)、[VMap.v](../../Rocq/auxlibs/VMap.v)。
- Monad：[Monad.v](../../Rocq/MonadLib/Monad.v)、[StateRelBasic.v](../../Rocq/MonadLib/StateRelMonad/StateRelBasic.v)、[MonadErrLoop.v](../../Rocq/MonadLib/MonadErr/MonadErrLoop.v)。
- 安全性：[safeexec_lib.v](../../Rocq/MonadLib/StateRelMonad/safeexec_lib.v)、[monadesafe_lib.v](../../Rocq/MonadLib/MonadErr/monadesafe_lib.v)。
- SimpleC：[CNotation.v](../../Rocq/SeparationLogic/CNotation.v)、[CommonAssertion.v](../../Rocq/SeparationLogic/CommonAssertion.v)、[IntLib.v](../../Rocq/SeparationLogic/IntLib.v)。

## 9. MaxMinLib

启用 `maxmin_syntax` bundle。下表的 `R` 是实际顺序关系；显式写入方括号，
不根据元素类型猜测字典。所有形式仅提供输入展开，不对任意函数应用安装反向打印规则。
普通变量与 tuple 模式使用 `pttrn`；六条模式记号接受源式 `in-which ' (x,y)`，
也接受不带引号的 tuple 写法。14条源声明均有对应登记，但一般构造器模式尚未实现通用翻译，
不能把 tuple 测试视为覆盖任意 Rocq `pat`。
在 `MaxMin.thy` 的共享关系环境内，`≤` 和 `≥` 分别绑定当前 `le x y`、`le y x`；
环境外使用下表的 `[R]` 选择实例，不影响标准 HOL 顺序。

本库还使用 `maxmin_predicate_syntax` 对应导入的 SetsNotation：

| Rocq 记号 | Isabelle 输入 | Isabelle plain 编码 | 谓词集合展开 |
| --- | --- | --- | --- |
| `x ∈ P` | `x ∈ P` | `x \<in> P` | `P x` |
| `P ∪ Q` | `P ∪ Q` | `P \<union> Q` | `Sets.lift_union (∨) P Q` |
| `∅` | `∅` | `\<emptyset>` | `λ_. False` |
| `P == Q`（sets scope） | `P ≈ Q` | `P \<approx> Q` | `Sets.lift_equiv (=) P Q` |
| `[a]`（sets scope） | `[a]ₚ` | `[a]\<^sub>p` | `λx. a = x`，不是 HOL 列表 |

这组局部语法只对应 `A ⇒ bool` 的谓词集合，不是 HOL set 或任意 SETS 字典的全局替代。

| Rocq 记号 | Isabelle 输入 | Isabelle plain 编码 | 展开接口 |
| --- | --- | --- | --- |
| `x ≤ y` | `x ≤[R] y` | `x \<le>[R] y` | `R x y` |
| `x ≥ y` | `x ≥[R] y` | `x \<ge>[R] y` | `R y x` |
| `n is-the-max-of e in-which x satisfies P` | `n is-the-max-of[R] e in-which x satisfies P` | 同左，ASCII | `MaxMin.max_value_of_subset R (λx. P) (λx. e) n` |
| 上式的 `' pat` 形式 | `n is-the-max-of[R] e in-which ' (x,y) satisfies P` | 同左，ASCII | 两个函数都绑定同一 tuple 模式 |
| max 的 `with-default d`，普通／pattern | `n is-the-max-of[R] e in-which x satisfies P with-default d` | 同左，ASCII | `max_value_of_subset_with_default R (λx. P) (λx. e) d n` |
| `n is-the-min-of e in-which x satisfies P` | `n is-the-min-of[R] e in-which x satisfies P` | 同左，ASCII | `MaxMin.min_value_of_subset R (λx. P) (λx. e) n` |
| 上式的 `' pat` 形式 | `n is-the-min-of[R] e in-which ' (x,y) satisfies P` | 同左，ASCII | 两个函数都绑定同一 tuple 模式 |
| min 的 `with-default d`，普通／pattern | `n is-the-min-of[R] e in-which x satisfies P with-default d` | 同左，ASCII | `min_value_of_subset_with_default R (λx. P) (λx. e) d n` |
| `the-max-of e in-which x satisfies P`，普通／pattern | `the-max-of[R] e in-which x satisfies P` | 同左，ASCII | 返回最大值谓词，不选择某个值 |
| `the-min-of e in-which x satisfies P`，普通／pattern | `the-min-of[R] e in-which x satisfies P` | 同左，ASCII | 返回最小值谓词，不选择某个值 |

默认值和返回谓词的 pattern 形式同样在 `in-which` 后加 `'`。这些语法不增加最值存在性或顺序规律。
绑定、tuple、默认值、返回谓词及作用域检查见
[MaxMinLib Notation_Test](../MaxMinLib/Tests/Notation_Test.thy)；
源依据为 [MaxMin.v](../../Rocq/MaxMinLib/MaxMin.v)。

## 10. GraphLib

在声明块中用 `includes tarjan_tree_syntax` 启用，不全局覆盖 record 或函数语法。

| Rocq 记号 | Isabelle 输入 | Isabelle plain 编码 | 展开接口 |
| --- | --- | --- | --- |
| `t.(vset)` | `t.(vset)` | 同左，ASCII | `tarjan.RootedTreeType.vset t` |
| `t.(root)` | `t.(root)` | 同左，ASCII | `tarjan.RootedTreeType.theroot t` |
| `t.(parent)` | `t.(parent)` | 同左，ASCII | `tarjan.RootedTreeType.parent t` |
| `t.(edge)` | `t.(edge)` | 同左，ASCII | `tarjan.RootedTreeType.edge t` |

源各 Section 中的 `step`、`reachable`、`subtree`、`son`、`thelistV` 等是固定当前实参后的局部简写；目标使用相应 graph context 下的函数应用。
源 predicate-set 与最值语法复用 SetsClass／MaxMinLib 的接口，不把谓词集合与 HOL set 混为同一记号实例。
证明 method `destruct_equality` 的参数和有序残余目标测试见 [Graph_Automation_Test](../GraphLib/Tests/Graph_Automation_Test.thy)。
四项字段语法的实际展开和作用域测试见 [Graph_Model_Test](../GraphLib/Tests/Graph_Model_Test.thy)，源依据为 [tarjan.v](../../Rocq/GraphLib/examples/tarjan.v)。

## 11. TraceLib

使用 `trace_syntax` 启用有限轨迹记号；ghost 记号分别使用 `ghost_syntax` 与 `ghost_err_syntax`。
映射记号属于选定 EqDec operation 的 `trace_map_scope`，不能隐式更换字典。

| Rocq 记号 | Isabelle 输入 | Isabelle plain 编码 | 展开接口 |
| --- | --- | --- | --- |
| `t↑ t` | `t↑ t` | `t\<up> t` | `TraceLogic.tAtom t` |
| `s↑ P` | `s↑ P` | `s\<up> P` | `TraceLogic.sAtom P` |
| `ts↑ t P` | `ts↑ t P` | `ts\<up> t P` | `TraceLogic.tsAtom t P` |
| `S↑ P` | `S↑ P` | `S\<up> P` | `TraceLogic.sLift P` |
| `P t/\\ Q` | `P ∧ₜ Q` | `P \<and>\<^sub>t Q` | `TraceLogic.both P Q` |
| `P s/\\ Q` | `P ∧ₛ Q` | `P \<and>\<^sub>S Q` | `TraceLogic.bothS P Q` |
| `P t-> Q` | `P ⟶ₜ Q` | `P \<longrightarrow>\<^sub>t Q` | `TraceLogic.implies P Q` |
| `P s-> Q` | `P ⟶ₛ Q` | `P \<longrightarrow>\<^sub>S Q` | `TraceLogic.impliesS P Q` |
| `↑ P`（trace scope） | `↑ₜ P` | `\<up>\<^sub>t P` | `TraceLogic.lift P` |
| `tr \|= P` | `tr ⊨ₜ P` | `tr \<Turnstile>\<^sub>t P` | `TraceLogic.last_satisfy P tr` |
| `tr \|=S P` | `tr ⊨ₛ P` | `tr \<Turnstile>\<^sub>S P` | `TraceLogic.last_satisfyS P tr` |
| `↑ c`（ghost scope） | `↑ c` | `\<up> c` | `GhostCode.liftG c` |
| `↑ c`（MonadErr ghost scope） | `↑ₑ c` | `\<up>\<^sub>e c` | `GhostCodeErr.liftG c` |
| `_ !-> v` | `_ !-> v` | 同左，ASCII | `Trace_MapLib.t_empty v` |
| `k !-> v; m` | `k !-> v; m` | 同左，ASCII | 当前 `EqDec_Operations.t_set m k v` |

源 `tAtom`、`lift`、`sLift` 的 coercion 在目标中使用明确的类型转换调用或上述记号，
不注册一个可能误选实例的全局自动转换。`TR`、`STR`、`programT`、`programTS`、`programG`
使用对应类型别名。
源依据为 [TraceLogic.v](../../Rocq/tracelib/TraceLogic.v)、
[GhostCode.v](../../Rocq/tracelib/GhostCode.v) 和 [MapLib.v](../../Rocq/tracelib/MapLib.v)。

## 12. CDCLLib

两个源文件没有新增 Notation／Infix；目标复用 HOL 标准逻辑、列表和 record 记号，不建立专用 bundle。

| Rocq 写法 | Isabelle 输入 | Isabelle plain 编码 | 含义 |
| --- | --- | --- | --- |
| `l :: c`、`[]` | `l # c`、`[]` | 同左，ASCII | 列表构造，不改变重复项或顺序 |
| `In l c` | `l ∈ set c` | `l \<in> set c` | 列表成员 |
| `Forall P c` | `list_all P c` | 同左，ASCII | 全部列表元素满足 P |
| `Permutation c c'` | `mset c = mset c'` | 同左，ASCII | 保留重复次数的置换；[双向桥接证明](../cdcllib/Support/SAT_Permutation.thy) |
| `a.(assignment)` | `assignment a` | 同左，ASCII | 当前 CDCL record 的字段投影 |

源依据为 [sat_shared_lib.v](../../Rocq/cdcllib/sat_shared_lib.v) 和
[cdcl_shared_lib.v](../../Rocq/cdcllib/cdcl_shared_lib.v)。`Pos/Neg` 为构造器，不是逻辑否定的替代记号。

## 13. Algorithms

选中六文件新增的两条映射记号保持源实参顺序。空映射记号通过
`unbundle Algorithm_MapLib.map_scope` 局部开启；更新记号绑定当前 `Mapping eq_dec` 实例，
不默认为 HOL 相等判定，也不全局替换 TraceLib 的映射接口。

| Rocq 写法 | Isabelle 输入 | Isabelle plain 编码 | 含义 |
| --- | --- | --- | --- |
| `_ !-> v` | `_ !-> v` | 同左，ASCII | `Algorithm_MapLib.t_empty v` |
| `k !-> v; m` | `k !-> v; m` | 同左，ASCII | 当前 `Mapping.t_set m k v` |
| `step`／`reachable`（局部固定图） | `step g`／`reachable g` | 同左，ASCII | 图实例显式选定；不同图不合并 |
| `↑ c`、轨迹判断 | `↑ c`、`tr ⊨ₜ P` | `\<up> c`、`tr \<Turnstile>\<^sub>t P` | 复用 TraceLib 的局部 ghost／trace bundle |
| `x <- c;; k x` | `x <- c;; k x` | 同左，ASCII | 复用 StateRel 的局部 monad bundle |

源依据为 [MapLib.v](../../Rocq/algorithms/MapLib.v) 和
[DFS.v](../../Rocq/algorithms/DFS/DFS.v)。测试中的映射记号、record 更新和计算展开均经过内核检查。
