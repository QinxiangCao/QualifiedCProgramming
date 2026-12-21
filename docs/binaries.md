# Installing QCP 2.2.2 tools

Starting with 2.2.1, QCP binaries require approval. To request access or an
installation package, email [caoqinxiang@sjtu.edu.cn](mailto:caoqinxiang@sjtu.edu.cn)
with your operating system and CPU architecture. See [LICENSE](../LICENSE).
You can compile existing proofs without downloading the tools.

## Download and verify

From the repository root, use Python 3.8 or later and an approved QIDE account.

```powershell
# Windows PowerShell
py -3 scripts/qcp-download.py --version 2.2.2 -o .tmp/qcp-downloads
```

```sh
# Linux or macOS
python3 scripts/qcp-download.py --version 2.2.2 -o .tmp/qcp-downloads
```

Enter your credentials at the prompts. The downloader detects your platform
and verifies SHA-256 before saving the archive. If you received the package
directly, [verify the checksum manually](../README.md#request-and-verify-a-package-manually).

## Install

Follow the [platform-specific extraction commands](../README.md#install-into-the-repository)
to install only the tools under `bin/`. Keep the repository's license file intact.
For an older 2.2.1 checkout, use the downloader from this release with
`--version 2.2.1` and install the matching tools in that checkout.
