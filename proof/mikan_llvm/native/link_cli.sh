#!/usr/bin/env bash
set -euo pipefail

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../../.." && pwd)
if [[ $# -gt 2 ]]; then
    echo 'usage: link_cli.sh [solver.ll] [executable]' >&2
    exit 2
fi
ir=${1:-"$root/.tools/mikan-llvm/mikan_verified.ll"}
exe=${2:-"$root/.tools/mikan-llvm/mikan_verified_cli"}

python3 "$here/check_abi.py" "$ir"
mkdir -p -- "$(dirname -- "$exe")"
"${CLANG:-clang}" -O0 -Wno-override-module -Wall -Wextra -Werror \
    "$ir" "$here/mikan_cli_abi.ll" "$here/mikan_cli.c" "$here/mikan_runtime.c" \
    -o "$exe"
printf 'Linked %s\n' "$exe"
