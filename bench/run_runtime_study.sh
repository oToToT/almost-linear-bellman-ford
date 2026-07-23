#!/usr/bin/env bash

set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/.." && pwd)"
build_dir="${ALBF_RUNTIME_BUILD_DIR:-${repo_root}/build-runtime}"
output_dir="${ALBF_RUNTIME_OUTPUT_DIR:-${repo_root}/bench/results/runtime-study}"
plot_project="${repo_root}/bench/runtime-study"
plot_script="${plot_project}/plot_runtime.py"

# Keep small instances for the unguarded construction regime, then continue
# far enough to expose when the engineering resource caps switch the candidates
# to their exact fallback paths.  The old study stopped at n=64.
sizes_text="${ALBF_RUNTIME_SIZES:-8 16 32 48 64 96 128 256 512 1024 2048}"
seeds_text="${ALBF_RUNTIME_SEEDS:-1 2}"
repeats="${ALBF_RUNTIME_REPEATS:-3}"
edges_per_vertex="${ALBF_RUNTIME_EDGES_PER_VERTEX:-6}"
edge_budget="${ALBF_RUNTIME_EDGE_BUDGET:-250000}"
almost_b="${ALBF_RUNTIME_ALMOST_B:-2}"
almost_h="${ALBF_RUNTIME_ALMOST_H:-1}"
almost_base="${ALBF_RUNTIME_ALMOST_BASE:-1}"
vertex_limit="${ALBF_RUNTIME_VERTEX_LIMIT:-250000}"
edge_limit="${ALBF_RUNTIME_EDGE_LIMIT:-1000000}"

read -r -a sizes <<< "${sizes_text}"
read -r -a seeds <<< "${seeds_text}"

require_positive_integer() {
    local label="$1"
    local value="$2"
    if ! [[ "${value}" =~ ^[1-9][0-9]*$ ]]; then
        echo "${label} must be a positive integer; got '${value}'" >&2
        exit 2
    fi
}

require_unsigned_integer() {
    local label="$1"
    local value="$2"
    if ! [[ "${value}" =~ ^[0-9]+$ ]]; then
        echo "${label} must be an unsigned integer; got '${value}'" >&2
        exit 2
    fi
}

if ((${#sizes[@]} == 0 || ${#seeds[@]} == 0)); then
    echo "ALBF_RUNTIME_SIZES and ALBF_RUNTIME_SEEDS must not be empty" >&2
    exit 2
fi
for size in "${sizes[@]}"; do
    require_positive_integer "vertex size" "${size}"
done
for seed in "${seeds[@]}"; do
    require_unsigned_integer "seed" "${seed}"
done
require_positive_integer "ALBF_RUNTIME_REPEATS" "${repeats}"
require_positive_integer "ALBF_RUNTIME_EDGES_PER_VERTEX" "${edges_per_vertex}"
require_unsigned_integer "ALBF_RUNTIME_EDGE_BUDGET" "${edge_budget}"
require_positive_integer "ALBF_RUNTIME_ALMOST_B" "${almost_b}"
require_positive_integer "ALBF_RUNTIME_ALMOST_H" "${almost_h}"
require_positive_integer "ALBF_RUNTIME_ALMOST_BASE" "${almost_base}"
require_unsigned_integer "ALBF_RUNTIME_VERTEX_LIMIT" "${vertex_limit}"
require_unsigned_integer "ALBF_RUNTIME_EDGE_LIMIT" "${edge_limit}"

export UV_CACHE_DIR="${UV_CACHE_DIR:-${repo_root}/.cache/uv}"
export UV_PYTHON_INSTALL_DIR="${UV_PYTHON_INSTALL_DIR:-${repo_root}/.cache/uv-python}"
export UV_PROJECT_ENVIRONMENT="${UV_PROJECT_ENVIRONMENT:-${repo_root}/.cache/runtime-study-venv}"
export MPLCONFIGDIR="${MPLCONFIGDIR:-${repo_root}/.cache/matplotlib}"

mkdir -p "${output_dir}"
temporary_root="${TMPDIR:-/tmp}"
work_dir="$(mktemp -d "${temporary_root%/}/albf-runtime-study.XXXXXX")"
trap 'rm -rf -- "${work_dir}"' EXIT

raw_csv="${output_dir}/raw.csv"
summary_csv="${output_dir}/summary.csv"
summary_markdown="${output_dir}/summary.md"
figure_png="${output_dir}/runtime-scaling.png"
figure_svg="${output_dir}/runtime-scaling.svg"
figure_html="${output_dir}/runtime-scaling.html"
metadata="${output_dir}/metadata.txt"
raw_temporary="${work_dir}/raw.csv"

echo "Configuring Release benchmark in ${build_dir}" >&2
cmake -S "${repo_root}" -B "${build_dir}" -G Ninja \
    -DCMAKE_BUILD_TYPE=Release -DALBF_BUILD_TESTS=OFF
cmake --build "${build_dir}" --target albf_benchmark --parallel

benchmark="${build_dir}/albf_benchmark"
header_written=0
for seed in "${seeds[@]}"; do
    for size in "${sizes[@]}"; do
        edge_count=$((size * edges_per_vertex))
        run_csv="${work_dir}/n-${size}-seed-${seed}.csv"
        echo "Capturing n=${size}, m=${edge_count}, seed=${seed}, repeats=${repeats}" >&2
        "${benchmark}" \
            --vertices "${size}" \
            --edges "${edge_count}" \
            --repeats "${repeats}" \
            --seed "${seed}" \
            --edge-budget "${edge_budget}" \
            --almost-b "${almost_b}" \
            --almost-h "${almost_h}" \
            --almost-base "${almost_base}" \
            --materialized-vertex-limit "${vertex_limit}" \
            --materialized-edge-limit "${edge_limit}" \
            > "${run_csv}"
        if ((header_written == 0)); then
            cp "${run_csv}" "${raw_temporary}"
            header_written=1
        else
            sed '1d' "${run_csv}" >> "${raw_temporary}"
        fi
    done
done
mv "${raw_temporary}" "${raw_csv}"

echo "Resolving the pinned uv environment and rendering with Matplotlib" >&2
uv sync --project "${plot_project}" --locked
uv run --project "${plot_project}" --locked python "${plot_script}" \
    "${raw_csv}" \
    --summary "${summary_csv}" \
    --markdown "${summary_markdown}" \
    --png "${figure_png}" \
    --svg "${figure_svg}" \
    --html "${figure_html}"

{
    echo "captured_utc=$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
    echo "repository=${repo_root}"
    echo "build_type=Release"
    echo "cmake_generator=Ninja"
    echo "sizes=${sizes_text}"
    echo "seeds=${seeds_text}"
    echo "repeats=${repeats}"
    echo "edges_per_vertex=${edges_per_vertex}"
    echo "edge_budget=${edge_budget}"
    echo "almost_b=${almost_b}"
    echo "almost_h=${almost_h}"
    echo "almost_base=${almost_base}"
    echo "materialized_vertex_limit=${vertex_limit}"
    echo "materialized_edge_limit=${edge_limit}"
    echo "timing_scope=solver_call_only"
    echo "uname=$(uname -a)"
    if command -v sysctl >/dev/null 2>&1; then
        echo "cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || sysctl -n hw.model 2>/dev/null || echo unavailable)"
    fi
    echo "cmake=$(cmake --version | sed -n '1p')"
    echo "compiler=$(c++ --version | sed -n '1p')"
    echo "uv=$(uv --version)"
    uv run --project "${plot_project}" --locked python "${plot_script}" --version-info
    if git_commit="$(git -C "${repo_root}" rev-parse --verify HEAD 2>/dev/null)"; then
        echo "git_commit=${git_commit}"
        echo "git_dirty_files=$(git -C "${repo_root}" status --porcelain | wc -l | tr -d ' ')"
    else
        echo "git_commit=unavailable"
    fi
} > "${metadata}"

echo "Runtime study complete:" >&2
echo "  ${raw_csv}" >&2
echo "  ${summary_csv}" >&2
echo "  ${figure_png}" >&2
