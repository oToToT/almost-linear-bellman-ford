#!/usr/bin/env bash
set -euo pipefail

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../.." && pwd)
if [[ $# -gt 1 ]]; then
    echo 'usage: export.sh [output.ll]' >&2
    exit 2
fi
out=${1:-"$root/.tools/mikan-llvm/mikan_verified.ll"}
mkdir -p -- "$(dirname -- "$out")"
out=$(CDPATH= cd -- "$(dirname -- "$out")" && pwd)/$(basename -- "$out")
scratch=$(mktemp "${out}.XXXXXX")
trap 'rm -f -- "$scratch"' EXIT

cd -- "$root"
MIKAN_LLVM_OUTPUT=$scratch proof/isabelle.sh process \
    -d .tools/afp-2022/thys -d proof/third_party/isabelle_llvm_time/thys -d proof \
    -l Mikan_MIKAN_LLVM -o threads=2 -o parallel_proofs=0 -T proof/mikan_llvm/Mikan_Export
test -s "$scratch"
mv -- "$scratch" "$out"
printf 'Exported %s\n' "$out"
