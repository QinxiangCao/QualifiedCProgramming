# QIDE Setup

QIDE is the VS Code extension for annotated C files. It starts the
platform-specific QCP language server and lets you execute QCP incrementally
while inspecting assertion states.

Editor setup is optional for command-line builds.

## Install

First [download and install the QCP 2.2.0 binaries](binaries.md). Starting
with 2.2.0, GitHub does not include `lsp`; extracting the platform archive
provides the language server at the paths below.

Install `qide.vsix` from the repository root with `Extensions: Install from
VSIX...`, then configure `qide.lspBinPath` in `.vscode/settings.json`.

Windows:

```json
{
  "qide.lspBinPath": "D:/absolute/path/to/QualifiedCProgramming/bin/windows/lsp.exe",
  "qide.lspArg": ""
}
```

Linux:

```json
{
  "qide.lspBinPath": "/absolute/path/to/QualifiedCProgramming/bin/linux/lsp",
  "qide.lspArg": ""
}
```

macOS Apple Silicon:

```json
{
  "qide.lspBinPath": "/absolute/path/to/QualifiedCProgramming/bin/macos-arm64/lsp",
  "qide.lspArg": ""
}
```

macOS Intel:

```json
{
  "qide.lspBinPath": "/absolute/path/to/QualifiedCProgramming/bin/macos-x86_64/lsp",
  "qide.lspArg": ""
}
```

Replace the example prefix with the absolute path of your checkout.
`qide.lspArg` is a string, not a JSON array; leave it empty unless you need
additional QCP options. Forward slashes are valid in VS Code JSON on Windows
and avoid JSON backslash escaping.

## Usage

1. Open an annotated C program.
2. Move the cursor to the point you want QCP to execute to.
3. Press `Alt+RightArrow`.

You can change the keyboard shortcut in VS Code settings. You can also run the
`qide.interpretToPoint` command from the command palette.
