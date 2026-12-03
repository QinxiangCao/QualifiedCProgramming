# Annotated SimpleC Lean

本仓库是 Annotated SimpleC 及其所需 Coq 子模块的 Lean 迁移版本。

本目录已同步到 QCP **2.2.0 正式版**，包括对应的库、生成文件和证明。
迁移说明见 [V2.2.0 Proof Porting Guide](../Version_Log/V2-2-0.md)。
从 2.2.0 开始，GitHub 不再提供 QCP binary；生成 `.lean` 文件前，请按
[下载与校验说明](../docs/binaries.md) 安装匹配的 binary。

在整个 QCP 仓库中，Lean 与 Rocq 是两种可选的证明后端。普通用户只需安装其中一种；
只有需要同时生成并检查 `.lean` 与 `.v` 文件时，才需要同时安装 Lean 和 Rocq。

本文中的“Lean 根目录”专指 QCP 仓库内的 `Lean/` 目录。若终端当前位于 QCP
仓库根目录，请先执行 `cd Lean`；或者使用 QCP 根目录下的
`scripts/build-lean.*` 包装脚本。

2.2.0 的同步来源见[正式版迁移指南](../Version_Log/V2-2-0.md)。此前的库迁移背景见
[2026-09-06 库同步记录](docs/lean_library_update_2026_09_06.md)。

## 共用数学接口

案例共用的 Coq 数学接口放在 `auxlibs/AUXLib`，可分别导入 `AUXLib.NumberTheory`、`AUXLib.Prime`、`AUXLib.RelPrime` 和 `AUXLib.ZParity`，也包含在 `import AUXLib` 中。最小公倍数、Bézout 关系和奇偶性保留 `Z.*` 名称；素数与互素接口分别使用 `AUXLib.Prime.*`、`AUXLib.RelPrime.*`。这些模块只依赖现有整数基础库，不依赖分离逻辑或案例目录。

## 环境要求

本仓库使用 Lean `v4.25.2`，需要 `git`、`curl`、`elan`，在 macOS/Linux
中还需要 `make`。PowerShell 用户可以直接使用仓库提供的 `scripts/build.ps1`，
不需要额外安装 `make`。
不需要单独安装 Lean、Lake 或 Mathlib。

Windows 用户应使用原生 PowerShell 流程。我们强烈不推荐 WSL，尤其不推荐初学者使用；
本仓库不提供基于 WSL 的安装步骤或入门排障支持。

尚未安装 Lean 相关环境的用户，请先阅读
[`INSTALL.md`](INSTALL.md) 中的 macOS、Linux 和 Windows 安装说明。
Windows PowerShell 用户在 `Lean/` 目录中运行：

```powershell
.\scripts\setup-windows.ps1
```

VS Code 用户可以参考 [`docs/vscode.md`](docs/vscode.md)，其中包含推荐扩展和
可直接运行的构建任务。

## 构建整个仓库

在 `Lean/` 目录中执行：

```sh
make
```

也可以显式执行：

```sh
make build
```

PowerShell 用户执行：

```powershell
.\scripts\build.ps1
```

或显式执行：

```powershell
.\scripts\build.ps1 -Task build
```

该脚本会自动使用 `setup-windows.ps1 -ManualFallback` 注册的本地 Lean toolchain，并对
Windows 上偶发的 Lean 原生进程崩溃进行包级重试。

该命令会按照依赖顺序构建全部正式库及各包的默认测试目标：

1. `compcert_lib`
2. `unifysl`
3. `auxlibs`
4. `sets`
5. `listlib`
6. `fixedpoints`
7. `maxminlib`
8. `sumlib`
9. `graphlib`
10. `flocq`（自动获取固定版本 Mathlib）
11. `SeparationLogic`
12. `MonadLib`
13. `examples`

`examples` 的默认目标是 `QCPDemosLLM` 和 `UpstreamVerificationExamples`。
其他已登记的示例目标需要显式指定，例如在 `Lean/examples/` 中执行
`lake build QCPDemosTutorial` 或 `lake build LLMBench`；它们不包含在上述默认构建中。

Lake 支持增量构建。再次执行 `make build` 时，只会重新编译受到源码变更影响的目标。

构建过程中可能出现已有的 linter 警告，这些警告不表示构建失败。成功时，每个包最终都会输出
`Build completed successfully`。

## 清理编译产物

清理全部包的 Lake 编译产物：

```sh
make clean
```

PowerShell 用户执行：

```powershell
.\scripts\build.ps1 -Task clean
```

执行一次完整的干净重建：

```sh
make clean
make build
```

PowerShell 用户执行：

```powershell
.\scripts\build.ps1 -Task clean
.\scripts\build.ps1 -Task build
```

`make clean` 只会删除生成的编译产物，不会删除源码、迁移文档或包配置。

## 单独构建一个包

每个组件本身也是一个独立的 Lake 包。例如：

```sh
cd SeparationLogic
lake build
```

`unifysl` 已设置默认 Lake 构建目标；只检查库主体时也可显式指定 `Unifysl`：

```sh
cd unifysl
lake build Unifysl
```

验证完整迁移结果时，应当在 `Lean/` 目录使用 `make build`。只在 `examples`
中执行 `lake build`，不会构建其依赖包各自拥有的全部测试目标。

## Coq 源码版本

QCP 2.2.0 同步提交和此前 Coq 迁移基线记录在
[`COQ_BASELINE.md`](COQ_BASELINE.md)。

更详细的迁移基线和已知兼容性差异分别记录在：

- [`docs/coq_source_baseline.md`](docs/coq_source_baseline.md)
- [`docs/migration_inconsistencies.md`](docs/migration_inconsistencies.md)
