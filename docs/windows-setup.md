# Windows 环境配置

本文面向原生 Windows PowerShell，不适用于 WSL。

## 一、Git 与系统长路径

克隆仓库前先安装 Git，并启用 Git 自身的长路径支持：

```powershell
winget install --id Git.Git -e --source winget
git config --global core.longpaths true
```

`git core.longpaths` 只影响 Git，不能解除 Python、PowerShell、Dune 或其他程序的传统路径限制。建议在
管理员 PowerShell 中同时启用 Windows 系统长路径：

```powershell
Set-ItemProperty `
  -Path 'HKLM:\SYSTEM\CurrentControlSet\Control\FileSystem' `
  -Name LongPathsEnabled `
  -Type DWord `
  -Value 1
```

修改系统设置后，重启相关程序。

打开新的 PowerShell 并确认 Git 可用：

```powershell
git --version
```

随后克隆仓库：

```powershell
git clone --recurse-submodules https://github.com/QinxiangCao/QualifiedCProgramming.git
cd QualifiedCProgramming
```

更新已有 checkout 时执行：

```powershell
git submodule sync --recursive
git submodule update --init --recursive
```

仅编译已有证明时可跳过此步。使用 QIDE 或生成 VC 前，需要安装 Windows x64 版 QCP 工具。
如果 QIDE 账号已有下载权限，请在仓库根目录运行以下命令（Python 3.8 及以上），按提示输入账号和密码。

```powershell
py -3 scripts/qcp-download.py -o .tmp/qcp-downloads
```

脚本默认下载 QCP 2.2.2 并自动校验 SHA-256。校验通过后，请按[安装步骤](../README.md#install-into-the-repository)将工具解压到 `bin/windows/`。
没有下载权限时，可[申请权限或安装包](../README.md#request-and-verify-a-package-manually)。

## 二、证明后端

选择并安装一个证明后端。不确定时选择 Rocq/Coq。

### Rocq/Coq

本仓库要求 **Rocq 9.1.0**（Stdlib 9.0.0、Dune 3.21.0）。推荐通过 winget 安装 Rocq Platform 2026.07.0，稳定版包名仍为 `Coq.CoqPlatform`。

```powershell
winget install --id Coq.CoqPlatform -e --source winget --version 2026.07.0
```

也可以直接下载同一版本的官方
[签名版 Windows x64 安装器](https://github.com/rocq-prover/platform/releases/download/2026.07.0/signed_Rocq-Platform-release-2026.07.0-version.9.1-Windows-x86_64.exe)。

重新打开 PowerShell，检查 Rocq 和 Dune 的版本。若找不到命令，请将安装目录下的 `bin` 加入用户环境变量 `Path`，再打开新终端。

```powershell
rocq --version
dune.exe --version
```

#### 构建 Rocq 文件

在仓库根目录使用 `.\dune.cmd`。先编译核心库，再检查一个示例：

```powershell
.\dune.cmd build Rocq/Verification/VCPrelude.vo -j4
.\dune.cmd build Rocq/examples/QCP_demos_tutorial/branch_destruct_goal_check.vo -j4
```

编译全部证明可运行 `.\dune.cmd build -j4`。内存不足时改用 `-j1`。

如果提示找不到 `rocq-runtime`，请用 `Get-Command rocq.exe` 确认当前使用的是上面安装的 Rocq Platform，并从仓库根目录运行 `.\dune.cmd`。

### Lean

在仓库根执行以下命令。setup script 安装 `elan`；pinned toolchain 提供 Lean 4.25.2 与 Lake。

```powershell
Set-ExecutionPolicy -Scope Process -ExecutionPolicy Bypass
.\scripts\setup-windows-lean-env.ps1
lean --version
lake --version
.\scripts\build-lean.ps1 -Task build
```

`lean --version` 必须报告 4.25.2。若 toolchain 下载报告 `CRYPT_E_REVOCATION_OFFLINE`，执行：

```powershell
.\scripts\setup-windows-lean-env.ps1 -ManualFallback
```

位于 QCP 根目录时，不要把命令缩写为 `.\scripts\setup-windows.ps1`；该短路径只在 `cd Lean` 后存在。

### Isabelle/HOL

使用 Isabelle2025-2 和项目锁定的 AFP。安装及 PowerShell 命令包装说明见
[`Isabelle/INSTALL.md`](../Isabelle/INSTALL.md)，无需同时安装 Rocq 或 Lean。
先确认 `isabelle version`，再从仓库根目录构建配套接口：

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_Printer_Interface_Tests
```

生成与证明检查见[快速开始](../Isabelle/docs/QUICKSTART.md)。统一 controller 可选择
`--backend isabelle`；使用 agent 时还需准备下节的 Python 环境。
VsRocq 是 Rocq 的可选编辑器工具，不是 Isabelle 证明所需依赖。

## 三、verification agent 的 Python 环境（可选）

verification controller 要求 Python 恰为 3.12，并要求解释器由 uv 管理。先安装 uv：

```powershell
winget install --id astral-sh.uv -e --source winget
```

仓库根目录存在 `_build` 时，controller 使用 Dune，否则使用 GNU Make。使用 Dune 时，
请先按上文构建 `VCPrelude.vo`。随后从仓库根为每个新 PowerShell 进程执行：

```powershell
Set-ExecutionPolicy -Scope Process -ExecutionPolicy Bypass
. .\scripts\setup-windows-env.ps1
& $env:UV_EXE sync --frozen --python 3.12
```

完成后按 [Windows agent 指南](../.agents/skills/verification-orchestrator/docs/windows.md)运行验证。

若 setup 报告 `.venv does not use a uv-managed Python`，先移走或删除旧 `.venv`，再执行：

```powershell
& $env:UV_EXE python install 3.12
& $env:UV_EXE sync --frozen --python 3.12
```

## 四、VS Code

- QIDE 配置见 [qide.md](qide.md)。
- VsRocq 配置见 [vsrocq-setup.md](vsrocq-setup.md)。

QIDE 用于 C 标注与符号执行；证明编辑器按所选后端配置。VsRocq 只适用于 Rocq，
Lean 与 Isabelle 用户分别参考各自后端的编辑器说明，无需为此安装 Rocq。

## 五、QCP 命令行工具

直接运行 Windows QCP binary：

```powershell
.\bin\windows\symexec.exe --help
```

生成 VC 时，`.\dune.cmd` 会自动查找 Python 3.10 或更高版本。具体命令见[生成指南](generation.md)。

只使用 Lean 时运行 `run-example-lean-windows.cmd`。命令行选项、预处理、CRules import 与
Rocq/Lean 生成示例见 [qcp-cli.md](qcp-cli.md)。

## 六、MCP

MCP 是可选组件，按 [mcp-setup.md](mcp-setup.md) 单独配置。基础 verification setup 不要求
`bin\windows\mcp.exe`，也不设置 `QCP_MCP_EXE`；需要 MCP 时才额外 dot-source：

```powershell
. .\scripts\setup-windows-mcp-env.ps1
```

该脚本使用 `QCP_MCP_BIN`，与 Rocq manual proof 和 Dune dependency preparation 相互独立。

## 七、agent 入口

Windows 上的 agent 入口规则见 [../AGENTS.md](../AGENTS.md)。执行单个 C verification case 前，
必须先完成本页的 verification Python 环境步骤，再按 AGENTS.md 路由读取 orchestrator skill 与 Windows
适配说明。
