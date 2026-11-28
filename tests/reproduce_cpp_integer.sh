#!/bin/sh
# Write the original cases or the --baselines comparison to stdout with fresh timings.
set -eu
repo=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/albf-benchmark.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
trap 'exit 1' HUP INT TERM

"${CXX:-c++}" -std=c++17 -O3 -DNDEBUG -I"$repo/include" \
    "$repo/src/almost_linear.cpp" "$repo/src/bellman_ford.cpp" \
    "$repo/tests/benchmark_integer.cpp" -o "$build/benchmark"
"$build/benchmark" "$@"
