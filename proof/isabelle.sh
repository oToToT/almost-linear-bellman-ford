#!/usr/bin/env bash
# Run the pinned Isabelle2022 with all of its state inside the repository:
# settings and heaps under .tools/home, temporary files under .tools/tmp.
#
#   proof/isabelle.sh build ...      # see proof/build.sh
#   proof/isabelle.sh jedit -d .tools/afp-2022/thys \
#     -d proof/third_party/isabelle_llvm_time/thys -d proof -l Isabelle_LLVM_Time
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
tools="$root/.tools"
isabelle="$tools/Isabelle2022.app/bin/isabelle"

if [ ! -x "$isabelle" ]; then
  echo "Isabelle2022 is not installed. Run proof/setup.sh first." >&2
  exit 1
fi

export HOME="$tools/home"
export TMPDIR="$tools/tmp"
mkdir -p "$HOME" "$TMPDIR"
exec "$isabelle" "$@"
