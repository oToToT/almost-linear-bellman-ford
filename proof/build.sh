#!/usr/bin/env bash
# Check the proofs and regenerate proof/generated/ from them.
#
#   proof/build.sh                   # build every session in proof/ROOT
#   proof/build.sh Mikan_Spec        # build only the named sessions
#   MIKAN_BUILD_TIMEOUT=300s proof/build.sh Mikan_Solver
#   MIKAN_ISABELLE_JOBS=1 proof/build.sh
#
# The first run also builds HOL-Analysis and the Isabelle-LLVM with Time
# framework, including its AFP dependencies. That takes a while; later runs
# reuse the heaps cached in .tools/home.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
jobs=${MIKAN_ISABELLE_JOBS:-2}
threads=${MIKAN_ISABELLE_THREADS:-4}
# -D selects all sessions in ROOT. With explicit targets, -d only registers them.
directory_option=-d
if [ "$#" -eq 0 ]; then
  directory_option=-D
fi

set -- "$root/proof/isabelle.sh" build -b -e -v -j "$jobs" -o threads="$threads" \
  -d "$root/.tools/afp-2022/thys" \
  -d "$root/proof/third_party/isabelle_llvm_time/thys" \
  "$directory_option" "$root/proof" \
  "$@"

if [ -n "${MIKAN_BUILD_TIMEOUT:-}" ]; then
  exec timeout "$MIKAN_BUILD_TIMEOUT" "$@"
fi
exec "$@"
