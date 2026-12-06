#!/usr/bin/env bash
# Build paper/paper.pdf with the LaTeX pinned in flake.nix. Auxiliary files
# and every cache stay in .tools/ inside the repository.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tools="$root/.tools"
nix build "$root#tex" --out-link "$tools/tex"
mkdir -p "$tools/paper" "$tools/tex-home"
export HOME="$tools/tex-home" TEXMFVAR="$tools/tex-home/texmf-var" \
  TEXMFCONFIG="$tools/tex-home/texmf-config" TMPDIR="$tools/tex-home"
cd "$root/paper"
"$tools/tex/bin/latexmk" -pdf -interaction=nonstopmode -halt-on-error \
  -outdir="$tools/paper" paper.tex
cp "$tools/paper/paper.pdf" "$root/paper/paper.pdf"
echo "$root/paper/paper.pdf"
