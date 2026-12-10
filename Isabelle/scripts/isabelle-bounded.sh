#!/usr/bin/env bash
# Process-local resource limits only: no changes to user settings or proof mode.
if [ -n "${QCP_ISABELLE_HOME:-}" ]; then
  export ISABELLE_HOME="$QCP_ISABELLE_HOME"
elif [ -z "${ISABELLE_HOME:-}" ]; then
  qcp_isabelle_bin="$(command -v isabelle)" || {
    echo "Isabelle not found; set QCP_ISABELLE_HOME or add Isabelle/bin to PATH" >&2
    exit 2
  }
  export ISABELLE_HOME="$(cd "$(dirname "$qcp_isabelle_bin")/.." && pwd)"
fi
source "$ISABELLE_HOME/lib/scripts/getsettings" || exit 2
export ML_OPTIONS="${QCP_ML_OPTIONS:---minheap 500 --maxheap 3000}"
export ISABELLE_TOOL_JAVA_OPTIONS="${QCP_JAVA_OPTIONS:--Djava.awt.headless=true -Xms256m -Xmx1536m -Xss16m}"
exec "$ISABELLE_HOME/bin/isabelle" "$@"
