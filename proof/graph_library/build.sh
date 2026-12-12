#!/usr/bin/env bash
# Check that the contract agrees with the Isabelle Graph Library (Library_Agreement.thy).
# Run setup.sh in this directory first. The first run also builds the library and its
# AFP dependencies; later runs reuse the heaps cached in .tools/home.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
tools="$root/.tools"
isabelle="$tools/Isabelle2025-2.app/bin/isabelle"
jobs=${Mikan_ISABELLE_JOBS:-2}
threads=${Mikan_ISABELLE_THREADS:-4}

if [ ! -x "$isabelle" ]; then
  echo "Isabelle2025-2 is not installed. Run proof/graph_library/setup.sh first." >&2
  exit 1
fi

export HOME="$tools/home"
export TMPDIR="$tools/tmp"
mkdir -p "$HOME" "$TMPDIR"
exec "$isabelle" build -b -v -j "$jobs" -o threads="$threads" \
  -d "$tools/afp-2025-2/thys" \
  -d "$tools/graph-library" \
  -d "$root/proof/graph_library" \
  Mikan_Graph_Library
