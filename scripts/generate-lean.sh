#!/usr/bin/env bash
set -euo pipefail
script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
scope=all
if [[ $# -gt 0 && "$1" != --* ]]; then
  scope="$1"
  shift
fi
exec "${PYTHON:-python3}" "$script_dir/generate_lean.py" --scope "$scope" "$@"
