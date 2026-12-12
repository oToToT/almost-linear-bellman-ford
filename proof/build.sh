#!/usr/bin/env bash
# Check the proofs and regenerate proof/generated/ from them.
#
#   proof/build.sh                  # build every session, up to the checked entry points
#   proof/build.sh Mikan_Spec        # build only the named sessions
#   Mikan_ISABELLE_JOBS=1 proof/build.sh
#
# The first run also builds HOL-Analysis and the Isabelle-LLVM with Time
# framework, including its AFP dependencies. That takes a while; later runs
# reuse the heaps cached in .tools/home.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
jobs=${Mikan_ISABELLE_JOBS:-2}
threads=${Mikan_ISABELLE_THREADS:-4}
[ "$#" -gt 0 ] || set -- Mikan_Spec Mikan_Math Mikan_Verified Mikan_Solver Mikan_Top Mikan_Entry Mikan_Staged Mikan_Residue Mikan_Residue_LLVM Mikan_Adaptive Mikan_Band Mikan_RAM Mikan_RAM_LLVM

exec "$root/proof/isabelle.sh" build -b -e -v -j "$jobs" -o threads="$threads" \
  -d "$root/.tools/afp-2022/thys" \
  -d "$root/proof/third_party/isabelle_llvm_time/thys" \
  -d "$root/proof" \
  "$@"
