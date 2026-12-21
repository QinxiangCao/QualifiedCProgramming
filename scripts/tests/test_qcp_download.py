"""Exercise the QIDE downloader without network access or credentials."""

import hashlib
import importlib.util
import io
import sys
from pathlib import Path

import pytest


SCRIPT = Path(__file__).resolve().parents[1] / "qcp-download.py"
spec = importlib.util.spec_from_file_location("qcp_download", SCRIPT)
qcp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(qcp)


@pytest.mark.parametrize(("system", "machine", "args", "version", "package"), [
    ("Windows", "AMD64", [], "qcp-v2-2-2", "win-binary.zip"),
    ("Linux", "x86_64", ["-v", "2.2.1"], "qcp-v2-2-1", "linux-binary.tar.gz"),
    ("Darwin", "arm64", ["-v", "2.2.2"], "qcp-v2-2-2", "mac-arm64-binary.tar.gz"),
    ("Darwin", "x86_64", [], "qcp-v2-2-2", "mac-x86-64-binary.tar.gz"),
    ("Windows", "AMD64", ["--platform", "linux"], "qcp-v2-2-2", "linux-binary.tar.gz"),
])
def test_download(tmp_path, monkeypatch, system, machine, args, version, package):
    filename = f"{version}-{package}"
    base = f"https://ide.qua.codes/api/binary-preview/{version}/"
    archive = b"test archive"
    digest = hashlib.sha256(archive).hexdigest()
    responses = {
        base + "SHA256SUMS.txt": f"{digest}  {filename}\r\n".encode(),
        base + filename: archive,
    }
    monkeypatch.setattr(sys, "argv", [str(SCRIPT), "-u", "test", "-o", str(tmp_path), *args])
    monkeypatch.setattr(qcp.platform, "system", lambda: system)
    monkeypatch.setattr(qcp.platform, "machine", lambda: machine)
    monkeypatch.setattr(qcp, "login", lambda client, username: "test-token")
    monkeypatch.setattr(qcp, "fetch", lambda client, url, token: io.BytesIO(responses.pop(url)))

    qcp.main()
    assert not responses
    assert (tmp_path / filename).read_bytes() == archive
    with pytest.raises(qcp.DownloadError, match="already exists"):
        qcp.main()


@pytest.mark.parametrize("failure", ["mismatch", "missing", "duplicate"])
def test_force_keeps_previous_download_on_failure(tmp_path, monkeypatch, failure):
    target = tmp_path / "qcp-v2-2-2-win-binary.zip"
    target.write_bytes(b"previous")
    entry = f"{'0' * 64} *{target.name}\n".encode()
    manifest = {"mismatch": entry, "missing": b"", "duplicate": entry * 2}[failure]
    responses = iter([manifest, b"corrupt"])
    monkeypatch.setattr(qcp, "fetch", lambda *args: io.BytesIO(next(responses)))

    message = "SHA-256 mismatch" if failure == "mismatch" else "Missing or ambiguous"
    with pytest.raises(qcp.DownloadError, match=message):
        qcp.download(None, "", target, "test-token", force=True)
    assert target.read_bytes() == b"previous"
    assert list(tmp_path.iterdir()) == [target]
