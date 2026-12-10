# Installation and Build

Run commands from the QCP repository root. Supported printer and workflow
platforms are Windows and Linux x86-64.

## Requirements

- **Isabelle2025-2**, with its bundled components.
- **Python 3.12** for the scripts. The agent controller uses the repository's uv environment.
- **Git** and the AFP release specified in [afp.lock.json](afp.lock.json).

Automatic AFP installation also needs `tar`; Linux needs `curl` or `wget` and
`sha256sum` or `shasum`. These are not needed to download AFP again when reusing
a matching installation.

Install the matching [Isabelle distribution](https://isabelle.in.tum.de/website-Isabelle2025-2/index.html).
Rocq and Lean are not required for Isabelle generation or proof checking.

```text
isabelle version
python --version
```

Use `python3` where `python` is unavailable. Use the same Isabelle version for the
editor, command line, and build heaps.

## Windows

Install the Windows distribution. If `isabelle` is not on PATH, create an
`isabelle.cmd` in your tools directory:

```bat
@echo off
"C:\Isabelle2025-2\contrib\cygwin\bin\bash.exe" --login /cygdrive/c/Isabelle2025-2/bin/isabelle %*
```

Replace both installation paths and add the tools directory to PATH. This uses
Isabelle's bundled Cygwin, not WSL. Alternatively, pass `-Isabelle <command>` to the
build script or `--isabelle-command <command>` to the package checker.

If PowerShell blocks scripts, follow your machine's policy. Where permitted, a
process-local setting is sufficient:

```powershell
Set-ExecutionPolicy -Scope Process -ExecutionPolicy RemoteSigned
```

## Linux

Extract the Linux distribution and add its `bin` directory to PATH:

```sh
export PATH="/opt/Isabelle2025-2/bin:$PATH"
isabelle version
```

Replace the example path. Generation, library builds, and proof checks run
directly on Linux; Docker is not required. It is an optional development and
cross-platform test environment, for example when testing Linux from Windows.

The agent workflow additionally requires the systemd facilities described in the
[backend guide](../.agents/docs/isabelle-backend-en.md).

## Python environment

Check that the Python used by the scripts is 3.12, not merely that a Python 3.12
installation exists. If you use uv, create the repository environment:

```sh
uv sync --frozen --python 3.12
```

Then activate it in the terminal used for the remaining commands:

```powershell
.\.venv\Scripts\Activate.ps1
python --version
```

```sh
. .venv/bin/activate
python3 --version
```

See the [Windows](../docs/windows-setup.md) or [Linux](../docs/linux-setup.md)
setup guide for uv installation. A separately installed Python 3.12 on PATH is
also sufficient for standalone generation and checking.

## AFP

Build scripts prepare pinned AFP dependencies when needed. The default location
is `Isabelle/.deps/afp`. To reuse an existing matching installation, set
`QCP_AFP_ROOT` to the outer AFP installation directory:

Run the setup script once before checking generated packages. It verifies the
installation and registers its `thys/` directory with Isabelle. `QCP_AFP_ROOT`
and the script's output still refer to the outer installation directory.

```powershell
$env:QCP_AFP_ROOT = 'D:/AFP/afp-2026-07-15'
.\Isabelle\scripts\setup-afp.ps1
.\scripts\build-isabelle.ps1 -Session SimpleC_Printer_Interface_Tests
```

```sh
export QCP_AFP_ROOT=/opt/AFP/afp-2026-07-15
sh Isabelle/scripts/setup-afp.sh
sh scripts/build-isabelle.sh build SimpleC_Printer_Interface_Tests
```

For offline installation, use
`Isabelle/scripts/setup-afp.ps1 -Archive <file>` or
`sh Isabelle/scripts/setup-afp.sh --archive <file>`.
Avoid registering multiple paths to the same AFP installation.
Use `-NoRegister` / `--no-register` only when registration is deliberately managed
elsewhere, such as an isolated build passing the AFP theory directory explicitly.

## Build

The commands above build printer support, tests, and dependencies. Omit the
session to build all public libraries and functional tests. Select
`Library_Integration_Tests` for the combined library check.

Builds are incremental. To explicitly clean and rebuild a session, use
`-Task clean -Session <name>` in PowerShell or `clean <name>` in the Shell script.

## Editors

Windows convenience commands:

```powershell
.\scripts\open-isabelle-jedit.ps1 -Session SimpleC_SL
.\scripts\open-isabelle-vscode.ps1 -Session Unifysl
```

VS Code requires `code` and Isabelle editor support. These wrappers offer selected
library sessions; independent cases use their own ROOT and parent session.

## Troubleshooting

| Symptom | Check |
| --- | --- |
| Isabelle is missing or has the wrong version | PATH and the installation used by the wrapper |
| AFP session is missing | Pinned version, AFP root, and duplicate registration |
| Unknown case symbol | Case-library import and exact symbol registration |
| Successful build still contains `sorry` | Select the required [check mode](docs/VALIDATION.md) |
| Old proof fails after regeneration | Statement, types, assumptions, profile, and dependencies |

Continue with [Quick start](docs/QUICKSTART.md).
