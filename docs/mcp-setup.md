# MCP Setup

MCP setup is optional. Configure it only if you want an MCP-capable editor or
agent to call QCP or Rocq tools.

This repository has two MCP integrations:

- `qcp-mcp`: wraps the repository's QCP binary for annotated C and symbolic
  execution workflows.
- `rocq-mcp`: exposes Rocq/Coq proof tooling. This is useful only after the
  Rocq/Coq backend is installed.

All `/absolute/path/to/...` strings below are placeholders. Replace them with
the real QCP checkout path.

## Install `uv`

Linux/macOS:

```bash
curl -LsSf https://astral.sh/uv/install.sh | sh
export PATH="$HOME/.local/bin:$PATH"
uv --version
```

Windows PowerShell:

```powershell
powershell -ExecutionPolicy ByPass -c "irm https://astral.sh/uv/install.ps1 | iex"
$env:Path = "$env:USERPROFILE\.local\bin;$env:Path"
uv --version
```

## Configure `qcp-mcp`

Linux/macOS:

```bash
cd mcp/qcp-mcp
uv sync --python 3.12
cd ../..
```

Set `mcp/qcp-mcp/CONFIGURE` to the QCP `mcp` binary for your platform:

```ini
QCP_MCP_BIN=/absolute/path/to/qcp-binary-democases/bin/linux/mcp
```

```ini
QCP_MCP_BIN=/absolute/path/to/qcp-binary-democases/bin/macos-arm64/mcp
```

```ini
QCP_MCP_BIN=/absolute/path/to/qcp-binary-democases/bin/macos-x86_64/mcp
```

Windows PowerShell:

```powershell
cd mcp\qcp-mcp
uv venv --python 3.12 .venv-win
uv pip install --python .venv-win\Scripts\python.exe -e .
cd ..\..

$env:QCP_MCP_BIN = (Resolve-Path .\bin\windows\mcp.exe).Path
$env:QCP_MCP_PYTHON = (Resolve-Path .\mcp\qcp-mcp\.venv-win\Scripts\python.exe).Path
```

For Windows agent/tooling environment setup, see the
[Windows workflow guide](../.agents/skills/verification-orchestrator/docs/windows.md).

## Configure `rocq-mcp`

This is optional and applies only after the Rocq/Coq backend has been installed.
It is not part of the Lean-only setup.

On Linux/macOS, add the matching Petanque server to the `rocq-9.1.0` opam
switch from the [Linux](linux-setup.md) or
[macOS](macos-setup.md) setup guide:

```sh
eval $(opam env --switch=rocq-9.1.0)
opam install -y coq-lsp.0.2.5+9.1
pet --version
```

Launch the MCP server with this switch on its PATH so it sees the Rocq 9.1.0
commands and the matching `pet`.

Then install the MCP package:

```bash
cd mcp/rocq-mcp
uv tool install .
cd ../..
command -v rocq-mcp
```

For Windows, this document covers `qcp-mcp`. Use `rocq-mcp` there only if you
already have a working Windows Rocq/Coq MCP installation.

## VS Code Copilot MCP Example

Linux:

```json
{
  "servers": {
    "qcp": {
      "type": "stdio",
      "command": "/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/.venv/bin/python",
      "args": [
        "-m",
        "qcp_mcp.server"
      ],
      "env": {
        "PYTHONPATH": "/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/src",
        "QCP_MCP_CONFIG": "/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/CONFIGURE"
      }
    },
    "rocq-mcp": {
      "type": "stdio",
      "command": "rocq-mcp",
      "env": {
        "ROCQ_WORKSPACE": "${workspaceFolder}"
      }
    }
  }
}
```

macOS uses the same shape as Linux, with the macOS `QCP_MCP_BIN` path in
`mcp/qcp-mcp/CONFIGURE`.

Windows:

```json
{
  "servers": {
    "qcp": {
      "type": "stdio",
      "command": "D:/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/.venv-win/Scripts/python.exe",
      "args": ["-m", "qcp_mcp.server"],
      "env": {
        "PYTHONPATH": "D:/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/src",
        "QCP_MCP_BIN": "D:/absolute/path/to/qcp-binary-democases/bin/windows/mcp.exe"
      }
    }
  }
}
```

## Claude Code

Linux:

```bash
claude mcp add -s project qcp --env QCP_MCP_CONFIG=/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/CONFIGURE -- /absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/.venv/bin/python -m qcp_mcp.server
claude mcp add -s project rocq-mcp -- rocq-mcp
```

macOS uses the same commands as Linux. Claude's config directory is:

```text
~/Library/Application Support/Claude/
```

Linux config directory:

```text
~/.config/claude/
```

## Codex

Linux:

```bash
codex mcp add qcp --env PYTHONPATH=/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/src --env QCP_MCP_CONFIG=/absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/CONFIGURE -- /absolute/path/to/qcp-binary-democases/mcp/qcp-mcp/.venv/bin/python -m qcp_mcp.server
codex mcp add rocq-mcp -- rocq-mcp
```

Config file:

```text
~/.codex/config.toml
```
