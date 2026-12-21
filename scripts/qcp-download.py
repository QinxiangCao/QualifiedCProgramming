#!/usr/bin/env python3
"""Download a SHA-256 verified QCP archive. Python 3.8+, standard library only.

    python3 scripts/qcp-download.py -o .tmp/qcp-downloads
    py -3 scripts/qcp-download.py -o .tmp/qcp-downloads --version 2.2.1
    python3 scripts/qcp-download.py --platform mac-arm64 --output-dir packages

The default version is 2.2.2. Enter your QIDE password at the hidden prompt.
No credentials are saved. Archives are not extracted or executed.
"""
import argparse
import getpass
import hashlib
import hmac
import http.client
import json
import os
import platform
import re
import sys
import tempfile
import warnings
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import HTTPRedirectHandler, Request, build_opener

API = "https://ide.qua.codes/api/"
VERSIONS = {"2.2.1": "qcp-v2-2-1", "2.2.2": "qcp-v2-2-2"}
PACKAGES = {
    "linux": "linux-binary.tar.gz",
    "windows": "win-binary.zip",
    "mac-arm64": "mac-arm64-binary.tar.gz",
    "mac-x86-64": "mac-x86-64-binary.tar.gz",
}


class DownloadError(Exception):
    pass


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        # Only send the login request and bearer header to the fixed HTTPS host.
        return None


def detect_platform():
    system = platform.system()
    cpu = platform.machine().lower()
    if system == "Darwin" and cpu in ("arm64", "aarch64"):
        return "mac-arm64"
    if cpu in ("amd64", "x86_64", "x64"):
        target = {"Linux": "linux", "Windows": "windows", "Darwin": "mac-x86-64"}.get(system)
        if target:
            return target
    raise DownloadError(f"No native package for {system} {cpu}. Use --platform to download for another machine.")


def login(client, username):
    with warnings.catch_warnings():
        warnings.simplefilter("error", getpass.GetPassWarning)
        try:
            password = getpass.getpass("QIDE password: ")
        except getpass.GetPassWarning:
            raise DownloadError("A terminal with hidden password input is required.") from None
    if not password:
        raise DownloadError("Password cannot be empty.")
    body = json.dumps({"username": username, "password": password}).encode("utf-8")
    request = Request(API + "login", data=body, headers={"Content-Type": "application/json"})
    with client.open(request, timeout=30) as response:
        data = json.loads(response.read(65536))
    token = data.get("access_token") if isinstance(data, dict) else None
    if not isinstance(token, str) or not re.fullmatch(r"[A-Za-z0-9_.-]+", token) or data.get("status") != "success":
        raise DownloadError("Unexpected QIDE login response.")
    return token


def fetch(client, url, token):
    request = Request(url)
    request.add_unredirected_header("Authorization", "Bearer " + token)
    response = client.open(request, timeout=90)
    if response.status != 200:
        response.close()
        raise DownloadError(f"Unexpected HTTP response ({response.status}).")
    return response


def expected_digest(client, base, filename, token):
    with fetch(client, base + "SHA256SUMS.txt", token) as response:
        raw = response.read(65537)
    if len(raw) > 65536:
        raise DownloadError("Checksum file is too large.")
    matches = re.findall(r"^([a-fA-F0-9]{64})[ \t]+\*?" + re.escape(filename) + r"\r?$",
                         raw.decode("utf-8"), flags=re.MULTILINE)
    if len(matches) != 1:
        raise DownloadError(f"Missing or ambiguous checksum for {filename}.")
    return matches[0].lower()


def download(client, base, target, token, force):
    expected = expected_digest(client, base, target.name, token)
    digest = hashlib.sha256()
    print(f"Downloading {target.name} ...", flush=True)
    temp = None
    try:
        with fetch(client, base + target.name, token) as response:
            with tempfile.NamedTemporaryFile(dir=target.parent, prefix=".qcp-", suffix=".part", delete=False) as out:
                temp = Path(out.name)
                for chunk in iter(lambda: response.read(256 * 1024), b""):
                    digest.update(chunk)
                    out.write(chunk)
        if not hmac.compare_digest(digest.hexdigest(), expected):
            raise DownloadError("SHA-256 mismatch. The download was discarded. Please retry.")
        if force:
            os.replace(temp, target)
        else:
            # Reserve the filename exclusively, even if another download just finished.
            with target.open("xb"):
                pass
            try:
                os.replace(temp, target)
            except OSError:
                target.unlink(missing_ok=True)
                raise
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)
    print(f"SHA-256 verified: {expected}\nSaved: {target.absolute()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-u", "--user", help="QIDE username (prompted if omitted)")
    parser.add_argument("-v", "--version", choices=VERSIONS, default="2.2.2", help="default: %(default)s")
    parser.add_argument("-p", "--platform", choices=["auto", *PACKAGES], default="auto",
                        help="default: auto (Linux and Windows x86-64, macOS arm64 or Intel)")
    parser.add_argument("-o", "--output-dir", type=Path, default=Path.cwd(), help="default: current directory")
    parser.add_argument("--force", action="store_true", help="replace an existing file only after verification")
    args = parser.parse_args()
    system = detect_platform() if args.platform == "auto" else args.platform
    version = VERSIONS[args.version]
    target = args.output_dir.expanduser() / f"{version}-{PACKAGES[system]}"
    if not args.force and os.path.lexists(target):
        raise DownloadError(f"{target} already exists. Use --force to replace or -o to change directories.")
    target.parent.mkdir(parents=True, exist_ok=True)
    username = args.user or input("QIDE username: ").strip()
    if not username:
        raise DownloadError("Username cannot be empty.")
    client = build_opener(NoRedirect())
    token = login(client, username)
    download(client, API + "binary-preview/" + version + "/", target, token, args.force)


if __name__ == "__main__":
    try:
        main()
    except HTTPError as exc:
        exc.close()
        message = {
            400: "Login request rejected. Check your QIDE username and password.",
            401: "Invalid QIDE login or expired session. Please try again.",
            403: "This account has no download access. Contact caoqinxiang@sjtu.edu.cn.",
            404: "Package or checksum file not found.",
            429: "Too many requests. Please wait and retry.",
        }.get(exc.code, "Request failed. Please try again later.")
        sys.exit(f"HTTP {exc.code}: {message}")
    except DownloadError as exc:
        sys.exit(str(exc))
    except (KeyboardInterrupt, EOFError):
        sys.exit("Cancelled.")
    except (URLError, http.client.HTTPException, TimeoutError):
        sys.exit("Unable to complete the HTTPS request. Check the connection and retry.")
    except ValueError:
        sys.exit("Invalid response from the download service.")
    except OSError as exc:
        sys.exit(f"Unable to save the archive: {exc.strerror or 'I/O error'}.")
