#!/usr/bin/env bash
# Check the proofs and regenerate proof/generated/ from them.
#
#   proof/build.sh                  # build ALBF_Spec, ALBF_Math and ALBF_Verified
#   proof/build.sh ALBF_Spec        # build only the named sessions
#   ALBF_ISABELLE_JOBS=1 proof/build.sh
#
# The first run also builds HOL-Analysis and the Isabelle-LLVM with Time
# framework, including its AFP dependencies. That takes a while; later runs
# reuse the heaps cached in .tools/home.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
jobs=${ALBF_ISABELLE_JOBS:-2}
threads=${ALBF_ISABELLE_THREADS:-4}
[ "$#" -gt 0 ] || set -- ALBF_Spec ALBF_Math ALBF_Verified

exec "$root/proof/isabelle.sh" build -b -v -j "$jobs" -o threads="$threads" \
  -d "$root/.tools/afp-2022/thys" \
  -d "$root/proof/third_party/isabelle_llvm_time/thys" \
  -d "$root/proof" \
  "$@"
