# QCP v2.2.1 Release Notes

本版本新增 Isabelle/HOL 后端，升级到 Rocq 9.1.0，并完善函数指针规约、结构体与整数表达式支持。

## What's New

### Isabelle/HOL 支持

- 提供分离逻辑、存储、数组和函数规约等形式化库，支持生成程序 VC、策略正确性目标及证明模板。
- 提供 Windows、Linux 的生成与检查脚本，接入统一验证流程，并补充教学、算法和 Codeforces 示例。
- 使用 Isabelle2025-2 与仓库锁定的 AFP 版本。安装和检查方式见 [Isabelle 指南](../Isabelle/README.md)；`project` 检查保留已登记的 external-auto 信任，`strict` 检查要求完整内核证明。

### Rocq 9.1.0

- 升级到 **Rocq 9.1.0、Stdlib 9.0.0、Dune 3.21.0**，同步迁移基础库、策略与示例证明。
- 更新生成文件的标准库导入、Windows 构建入口和 Docker 环境，VC 生成支持自动发现 Python。

### 语言与规约

- 支持注册函数指针规约并在 annotation 中引用，完善回调规约选择；Rocq 函数签名补齐浮点参数与返回值表示。
- 支持结构体复合字面量，完善结构体赋值、按值传参和临时存储处理。
- 支持前置、后置 `++` / `--` 表达式，按 C 优先级处理与解引用的组合。

## Improvements and Fixes

- 扩充比较器排序、哈希表、libc/stdlib 和 NOIP 示例；更新 Mini-GMP、MiniSAT 等应用证明。
- Rocq 数组库支持多个缺失元素的资源表示。
- 修复整数提升、窄化和 64 位有符号转换边界，对齐 ILP32／LP64 下的 `long`、字面量及 `sizeof` 类型。
- 修正移位安全条件、预处理条件求值，以及 Rocq／Lean 逻辑非输出。
- 修复结构体临时资源清理、回调类型复制和浮点数组谓词的内存管理。
- 修复 Isabelle 后置条件所需绑定的保留，以及 Rocq 元组参数和规约类型限定。

## Binary Downloads

QCP binaries are distributed separately through **qua.codes**; the GitHub
repository and GitHub Releases do not include them. Use the **2.2.1** tools
with this release's verification libraries and proof files. Binary licensing
terms are in [LICENSE](../LICENSE).

Download the archive for your operating system and architecture, together with
the current [SHA256SUMS.txt](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/SHA256SUMS.txt).
Save both files in `.tmp/qcp-downloads/` under the repository root. The archives
provide `symexec`, `StrategyCheck`, `lsp`, `mcp`, and `spec-check`.

| Platform | Download | Install directory |
| --- | --- | --- |
| Windows x86-64 | [qcp-v2-2-1-win-binary.zip](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-win-binary.zip) | `bin/windows/` |
| Linux x86-64 | [qcp-v2-2-1-linux-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-linux-binary.tar.gz) | `bin/linux/` |
| macOS Apple Silicon | [qcp-v2-2-1-mac-arm64-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-arm64-binary.tar.gz) | `bin/macos-arm64/` |
| macOS Intel | [qcp-v2-2-1-mac-x86-64-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-x86-64-binary.tar.gz) | `bin/macos-x86_64/` |


安装与 SHA-256 校验步骤见 [README](../README.md#download-qcp-binaries)。证明迁移步骤见 [2.2.1 迁移指南](V2-2-1.md)。
