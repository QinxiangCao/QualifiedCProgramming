#!/usr/bin/env sh
set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
isabelle_dir=$(CDPATH= cd -- "$script_dir/.." && pwd)
lock_file="$isabelle_dir/afp.lock.json"
afp_root=""
archive=""
isabelle_cmd="isabelle"
register=true

usage() {
  echo "usage: $0 [--afp-root DIR] [--archive FILE] [--isabelle CMD] [--no-register]" >&2
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --afp-root) [ "$#" -ge 2 ] || usage; afp_root=$2; shift 2 ;;
    --archive) [ "$#" -ge 2 ] || usage; archive=$2; shift 2 ;;
    --isabelle) [ "$#" -ge 2 ] || usage; isabelle_cmd=$2; shift 2 ;;
    --no-register) register=false; shift ;;
    *) usage ;;
  esac
done

python_cmd=""
for candidate in python3 python; do
  if command -v "$candidate" >/dev/null 2>&1 &&
     "$candidate" -c 'import sys; raise SystemExit(0 if sys.version_info[0] == 3 else 1)'; then
    python_cmd=$candidate
    break
  fi
done
[ -n "$python_cmd" ] || { echo "Python 3 is required to read afp.lock.json." >&2; exit 2; }

json_value() {
  "$python_cmd" -c 'import json,sys
x=json.load(open(sys.argv[1], encoding="utf-8"))
for part in sys.argv[2].split("."): x=x[part]
print(x)' "$lock_file" "$1"
}

canonical_path() {
  "$python_cmd" -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$1"
}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

validate_afp() {
  root=$(canonical_path "$1")
  [ -d "$root" ] || { echo "AFP directory does not exist: $root" >&2; return 1; }
  [ -f "$root/etc/version" ] || { echo "AFP version file is missing: $root/etc/version" >&2; return 1; }
  required_version=$(json_value afp_version)
  grep -Eq "^AFP_VERSION=${required_version}$" "$root/etc/version" || {
    echo "AFP version does not match required version $required_version." >&2; return 1;
  }

  "$python_cmd" -c 'import json,sys
x=json.load(open(sys.argv[1], encoding="utf-8"))
for path,digest in x["files"].items(): print(path+"\t"+digest)' "$lock_file" |
  while IFS="	" read -r relative expected; do
    file="$root/$relative"
    [ -f "$file" ] || { echo "Required AFP file is missing: $file" >&2; exit 1; }
    actual=$(sha256_file "$file")
    [ "$actual" = "$expected" ] || { echo "AFP file hash mismatch: $relative" >&2; exit 1; }
  done

  "$python_cmd" -c 'import json,sys
x=json.load(open(sys.argv[1], encoding="utf-8"))
print("\n".join(x["required_sessions"]))' "$lock_file" |
  while IFS= read -r session; do
    [ -f "$root/thys/$session/ROOT" ] || { echo "Required AFP session is missing: $session" >&2; exit 1; }
    grep -Fxq "$session" "$root/thys/ROOTS" || { echo "Session is not registered in AFP ROOTS: $session" >&2; exit 1; }
  done
  printf '%s\n' "$root"
}

if [ -z "$afp_root" ]; then
  if [ -n "${QCP_AFP_ROOT:-}" ]; then afp_root=$QCP_AFP_ROOT; else afp_root="$isabelle_dir/.deps/afp"; fi
fi
afp_root=$(canonical_path "$afp_root")

if [ ! -d "$afp_root" ]; then
  parent=$(dirname -- "$afp_root")
  mkdir -p "$parent"
  temporary=$(mktemp -d "$parent/.afp-install.XXXXXX")
  trap 'rm -rf -- "$temporary"' EXIT HUP INT TERM

  if [ -n "$archive" ]; then
    archive_path=$(canonical_path "$archive")
    [ -f "$archive_path" ] || { echo "AFP archive does not exist: $archive_path" >&2; exit 1; }
  else
    archive_path="$temporary/$(json_value archive.file_name)"
    partial="$archive_path.part"
    url=$(json_value archive.url)
    echo "Downloading AFP $(json_value snapshot) from $url" >&2
    if command -v curl >/dev/null 2>&1; then
      curl -L --fail --output "$partial" "$url"
    elif command -v wget >/dev/null 2>&1; then
      wget -O "$partial" "$url"
    else
      echo "curl or wget is required to download AFP." >&2; exit 2
    fi
    mv -- "$partial" "$archive_path"
  fi

  actual_size=$(wc -c < "$archive_path" | tr -d ' ')
  expected_size=$(json_value archive.size)
  [ "$actual_size" = "$expected_size" ] || { echo "AFP archive size mismatch." >&2; exit 1; }
  actual_hash=$(sha256_file "$archive_path")
  expected_hash=$(json_value archive.sha256)
  [ "$actual_hash" = "$expected_hash" ] || { echo "AFP archive SHA-256 mismatch." >&2; exit 1; }

  tar -tzf "$archive_path" | "$python_cmd" -c 'import sys
entries=list(sys.stdin)
if not entries: raise SystemExit("AFP archive is empty")
for raw in entries:
 p=raw.rstrip("\n").replace("\\","/")
 parts=p.split("/")
 if p.startswith("/") or (len(p)>1 and p[1]==":") or ".." in parts:
  raise SystemExit("Unsafe path in AFP archive: "+p)'

  extract_root="$temporary/extract"
  mkdir "$extract_root"
  tar -xzf "$archive_path" -C "$extract_root"
  extracted=$(find "$extract_root" -mindepth 1 -maxdepth 1 -type d -print)
  count=$(printf '%s\n' "$extracted" | sed '/^$/d' | wc -l | tr -d ' ')
  [ "$count" = 1 ] || { echo "AFP archive must contain exactly one top-level directory." >&2; exit 1; }
  validate_afp "$extracted" >/dev/null
  [ ! -e "$afp_root" ] || { echo "AFP target appeared while installing: $afp_root" >&2; exit 1; }
  mv -- "$extracted" "$afp_root"
  rm -rf -- "$temporary"
  trap - EXIT HUP INT TERM
fi

resolved_root=$(validate_afp "$afp_root")
if [ "$register" = true ]; then
  command -v "$isabelle_cmd" >/dev/null 2>&1 || {
    echo "Could not find '$isabelle_cmd'. Use --no-register in CI or --isabelle CMD." >&2; exit 2;
  }
  "$isabelle_cmd" components -u "$resolved_root/thys" >&2
  echo "Registered AFP theories: $resolved_root/thys" >&2
fi

printf '%s\n' "$resolved_root"
