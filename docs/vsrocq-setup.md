# VsRocq Setup

Use QIDE for annotated C files and VsRocq for generated `.v` proofs.

## Install Extension

Pair the [VsRocq extension](https://marketplace.visualstudio.com/items?itemName=rocq-prover.vsrocq)
with the same version of `vsrocq-language-server`. Enable one Rocq editor
extension for the workspace at a time.

### Windows

Rocq Platform 2026.07.0 for Rocq 9.1.0 ships with `vsrocq-language-server`
**2.3.4**. In VS Code, use **Install Another Version…** to select VsRocq
**2.3.4** and turn off auto-update for that extension. Use the Platform's
bundled `vsrocqtop.exe`.

### Linux and macOS

Install the latest stable VsRocq extension. In the Extensions view, check its
version and substitute it for `X.Y.Z` below. If opam cannot install that version
with Rocq 9.1.0, use **Install Another Version…** to select the newest version
available for both.

```sh
eval $(opam env --switch=rocq-9.1.0)
opam install vsrocq-language-server.X.Y.Z
opam list --installed vsrocq-language-server
```

Check that the version shown by `opam list` matches the extension.

## Configure `vsrocq.path`

Set `vsrocq.path` to the absolute path of `vsrocqtop` from the same
environment that built the proof libraries. For example, on Windows:

```json
{
  "vsrocq.path": "D:/Rocq9.1/bin/vsrocqtop.exe"
}
```

On Linux/macOS, find the executable with `command -v vsrocqtop` after
activating the switch. Open the repository root in VS Code so the editor
can load `_CoqProject`.

## Optional Preferences

For manual proof stepping through the next command, add these workspace
settings:

```json
{
  "vsrocq.proof.mode": 0,
  "vsrocq.proof.pointInterpretationMode": 1,
  "vsrocq.proof.delegation": "None"
}
```
