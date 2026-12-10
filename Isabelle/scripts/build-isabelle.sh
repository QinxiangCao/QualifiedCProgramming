#!/usr/bin/env sh
set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
isabelle_root=$(CDPATH= cd -- "$script_dir/.." && pwd)
unifysl_root="$isabelle_root/unifysl"
common_root="$isabelle_root/Common"
listlib_root="$isabelle_root/listlib"
compcert_root="$isabelle_root/compcert_lib"
sets_root="$isabelle_root/sets"
maxmin_root="$isabelle_root/MaxMinLib"
graphlib_root="$isabelle_root/GraphLib"
algorithms_root="$isabelle_root/algorithms"
fixedpoints_root="$isabelle_root/fixedpoints"
auxlibs_root="$isabelle_root/auxlibs"
sumlib_root="$isabelle_root/SumLib"
integration_root="$isabelle_root/integration"
monadlib_root="$isabelle_root/MonadLib"
tracelib_root="$isabelle_root/tracelib"
cdcllib_root="$isabelle_root/cdcllib"
monad_examples_root="$monadlib_root/Examples"
simplec_root="$isabelle_root/SeparationLogic"
printer_root="$isabelle_root/CPredInterface"
ieee_root="$isabelle_root/SeparationLogic/Support/ieee_support"
task="${1:-build}"
session="${2:-}"
timeout="${3:-}"

case "$session" in
  Algorithms|Algorithms_Tests)
    afp_root=$(sh "$script_dir/setup-afp.sh" --no-register)
    afp_thys="$afp_root/thys"
    ;;
  ""|CompCert_Lib|CompCert_Lib_Tests|GraphLib|GraphLib_Tests|AUXLib|AUXLib_Tests|SumLib|SumLib_Tests|TraceLib|TraceLib_Tests|Library_Integration_Tests|IEEE_Floating_Point|SimpleC_SL|SimpleC_SL_Tests|SimpleC_IEEE_Support|SimpleC_Printer_Interface|SimpleC_Printer_Interface_Tests)
    afp_root=$(sh "$script_dir/setup-afp.sh" --no-register)
    afp_thys="$afp_root/thys"
    ;;
  *) afp_thys="" ;;
esac

if [ -z "$session" ]; then
  set -- -d "$afp_thys" \
    -D "$common_root" -D "$listlib_root" -D "$compcert_root" \
    -D "$sets_root" -D "$maxmin_root" -D "$graphlib_root" -D "$algorithms_root" -D "$fixedpoints_root" -D "$auxlibs_root" -D "$sumlib_root" -D "$ieee_root" -D "$simplec_root" -D "$printer_root" -D "$integration_root" -D "$monadlib_root" -D "$tracelib_root" -D "$cdcllib_root" -D "$monad_examples_root" -D "$unifysl_root"
else
  case "$session" in
    IEEE_Floating_Point)
      set -- -d "$afp_thys" "$session"
      ;;
    SimpleC_SL|SimpleC_SL_Tests|SimpleC_IEEE_Support|SimpleC_Printer_Interface|SimpleC_Printer_Interface_Tests)
      set -- -d "$afp_thys" -d "$common_root" -d "$listlib_root" -d "$compcert_root" \
        -d "$sets_root" -d "$fixedpoints_root" -d "$auxlibs_root" -d "$unifysl_root" \
        -d "$monadlib_root" -d "$ieee_root" -d "$simplec_root" -d "$printer_root" "$session"
      ;;
    SimpleC_Common|SimpleC_Common_Tests)
      set -- -d "$common_root" "$session"
      ;;
    ListLib|ListLib_Tests)
      set -- -d "$listlib_root" "$session"
      ;;
    CDCLLib|CDCLLib_Tests)
      set -- -d "$listlib_root" -d "$cdcllib_root" "$session"
      ;;
    CompCert_Lib|CompCert_Lib_Tests)
      set -- -d "$afp_thys" -d "$compcert_root" "$session"
      ;;
    SetsClass|SetsClass_Tests)
      set -- -d "$sets_root" "$session"
      ;;
    MaxMinLib|MaxMinLib_Tests)
      set -- -d "$sets_root" -d "$maxmin_root" "$session"
      ;;
    GraphLib|GraphLib_Tests)
      set -- -d "$afp_thys" -d "$listlib_root" -d "$sets_root" -d "$maxmin_root" -d "$graphlib_root" "$session"
      ;;
    FP|FP_Tests)
      set -- -d "$sets_root" -d "$fixedpoints_root" "$session"
      ;;
    MonadLib|MonadLib_Tests)
      set -- -d "$sets_root" -d "$fixedpoints_root" -d "$monadlib_root" "$session"
      ;;
    MonadLib_Examples|MonadLib_Examples_Tests)
      set -- -d "$sets_root" -d "$fixedpoints_root" -d "$listlib_root" \
        -d "$monadlib_root" -d "$monad_examples_root" "$session"
      ;;
    SumLib|SumLib_Tests|TraceLib|TraceLib_Tests|Algorithms|Algorithms_Tests)
      set -- -d "$afp_thys" -d "$isabelle_root" "$session"
      ;;
    AUXLib|AUXLib_Tests)
      set -- -d "$afp_thys" -d "$common_root" -d "$listlib_root" \
        -d "$compcert_root" -d "$sets_root" -d "$fixedpoints_root" \
        -d "$auxlibs_root" "$session"
      ;;
    Library_Integration_Tests)
      set -- -d "$afp_thys" -d "$common_root" -d "$listlib_root" \
        -d "$compcert_root" -d "$sets_root" -d "$maxmin_root" -d "$graphlib_root" -d "$fixedpoints_root" \
        -d "$auxlibs_root" -d "$sumlib_root" -d "$monadlib_root" -d "$tracelib_root" -d "$cdcllib_root" -d "$algorithms_root" -d "$unifysl_root" \
        -d "$ieee_root" -d "$simplec_root" -d "$printer_root" -d "$integration_root" "$session"
      ;;
    Unifysl_Declaration_Audit)
      set -- -d "$unifysl_root" -d "$isabelle_root/declaration_audit/isabelle" "$session"
      export QCP_DECL_AUDIT_ISABELLE_VERSION=Isabelle2025-2
      export QCP_DECL_AUDIT_SCOPE=unifysl
      export ML_OPTIONS="--minheap 512M --maxheap 2G"
      ;;
    *) set -- -d "$unifysl_root" "$session" ;;
  esac
fi

if [ -z "$session" ]; then
  set -- -D "$isabelle_root/proper_support" "$@"
else
  set -- -d "$isabelle_root/proper_support" "$@"
fi

case "$task" in
  build)
    if [ -n "$timeout" ]; then
      isabelle build -o quick_and_dirty=false -o threads=1 -o parallel_proofs=0 \
        -o "timeout=$timeout" "$@"
    else
      isabelle build -o quick_and_dirty=false -o threads=1 -o parallel_proofs=0 "$@"
    fi
    ;;
  clean) isabelle build -c "$@" ;;
  *) echo "usage: $0 [build|clean] [session] [timeout-seconds]" >&2; exit 2 ;;
esac
