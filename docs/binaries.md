# QCP 2.2.1 binary installation

QCP binaries are distributed separately from the source repository. For 2.2.1,
download the matching archive and checksum file from the
[GitHub Release Assets](https://github.com/QinxiangCao/QualifiedCProgramming/releases/tag/QCP-V2.2.1)
or from qua.codes using the links in the [README](../README.md#download-qcp-binaries). The release's
[SHA256SUMS.txt](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/SHA256SUMS.txt)
contains the SHA256 of each archive. Verify the downloaded archive before
extracting it, and use the same version of the binaries and Rocq/Lean sources.

The archives contain a `LICENSE` and a `bin/<platform>/` directory. The commands
below extract only `bin/` into the repository root, preserving the repository's
LICENSE. Keep the archive's LICENSE for the binary terms. Run these commands
from the repository root; downloads and installed binaries are ignored by Git.

## Windows (PowerShell)

```powershell
$ErrorActionPreference = 'Stop'
$qcpDownloadBase = 'https://www.qua.codes/downloads/binaries/qcp-v2-2-1'
$qcpArchive = 'qcp-v2-2-1-win-binary.zip'
New-Item -ItemType Directory -Force .tmp/qcp-2.2.1 | Out-Null
Invoke-WebRequest "$qcpDownloadBase/$qcpArchive" -OutFile ".tmp/qcp-2.2.1/$qcpArchive"
Invoke-WebRequest "$qcpDownloadBase/SHA256SUMS.txt" -OutFile .tmp/qcp-2.2.1/SHA256SUMS.txt
$qcpChecksumLine = Get-Content .tmp/qcp-2.2.1/SHA256SUMS.txt |
    Where-Object { ($_ -split '\s+')[-1] -eq $qcpArchive }
if (@($qcpChecksumLine).Count -ne 1) { throw 'Missing or ambiguous SHA256 entry' }
$qcpExpectedHash = ($qcpChecksumLine -split '\s+')[0]
$qcpActualHash = (Get-FileHash ".tmp/qcp-2.2.1/$qcpArchive" -Algorithm SHA256).Hash
if ($qcpActualHash -ne $qcpExpectedHash) { throw 'SHA256 mismatch; do not extract' }
Expand-Archive ".tmp/qcp-2.2.1/$qcpArchive" -DestinationPath .tmp/qcp-2.2.1/extracted -Force
New-Item -ItemType Directory -Force bin/windows | Out-Null
Copy-Item .tmp/qcp-2.2.1/extracted/bin/windows/* bin/windows/ -Force
.\bin\windows\symexec.exe --help
```

## Linux

Requires `curl`, `sha256sum`, and `tar`.

```bash
(
set -eu
qcp_download_base=https://www.qua.codes/downloads/binaries/qcp-v2-2-1
qcp_archive=qcp-v2-2-1-linux-binary.tar.gz
mkdir -p .tmp/qcp-2.2.1
cd .tmp/qcp-2.2.1
curl -fLO "$qcp_download_base/$qcp_archive"
curl -fLO "$qcp_download_base/SHA256SUMS.txt"
awk -v name="$qcp_archive" '$2 == name { print }' SHA256SUMS.txt > selected.sha256
test -s selected.sha256
sha256sum -c selected.sha256
tar -xzf "$qcp_archive" -C ../.. bin/linux
cd ../..
chmod +x bin/linux/*
bin/linux/symexec --help
)
```

## macOS

The following selects Apple Silicon or Intel using `uname -m`. It uses the
system `shasum` command for checksum verification.

```bash
(
set -eu
case "$(uname -m)" in
  arm64) qcp_archive=qcp-v2-2-1-mac-arm64-binary.tar.gz; qcp_platform=macos-arm64 ;;
  x86_64) qcp_archive=qcp-v2-2-1-mac-x86-64-binary.tar.gz; qcp_platform=macos-x86_64 ;;
  *) echo 'Unsupported architecture' >&2; exit 1 ;;
esac
qcp_download_base=https://www.qua.codes/downloads/binaries/qcp-v2-2-1
mkdir -p .tmp/qcp-2.2.1
cd .tmp/qcp-2.2.1
curl -fLO "$qcp_download_base/$qcp_archive"
curl -fLO "$qcp_download_base/SHA256SUMS.txt"
awk -v name="$qcp_archive" '$2 == name { print }' SHA256SUMS.txt > selected.sha256
test -s selected.sha256
shasum -a 256 -c selected.sha256
tar -xzf "$qcp_archive" -C ../.. "bin/$qcp_platform"
cd ../..
chmod +x "bin/$qcp_platform/"*
"bin/$qcp_platform/symexec" --help
)
```

## Existing checkouts and other installation locations

Replace the old tools for your platform when upgrading from 2.2.0 or an
earlier version. Installing proof backends alone does not install QCP binaries.
The platform setup guides, QIDE, MCP, and example commands use the `bin/` paths
above. A source-only checkout can build the checked-in proof files without
running QCP; generating new files requires the downloaded tools.

The Python generation scripts also accept `QCP_BIN_DIR` pointing directly to
the directory containing the executables (for example, `bin/windows`, not
`bin`). Configure QIDE/MCP paths separately if installing elsewhere.
