#!/usr/bin/env bash
# Fetch the pinned proof toolchain into .tools/ (gitignored). Safe to rerun;
# finished steps are skipped. Nothing is written outside the repository except
# nix store paths, which stay alive through the links in .tools/nix.
#
#   - Isabelle-LLVM with Time, a git submodule pinned in this repository
#   - AFP for Isabelle2022, pinned to the last commit of its release branch
#   - Isabelle2022 for macOS, with native arm64 replacements for its x86-64 helpers:
#       z3 4.4.0pre    Isabelle's rebuilt component (same z3 release Isabelle2022 uses)
#       veriT          from nixpkgs (flake.nix), the same 2021.06.2-rmx release
#       bash_process   compiled here from the source Isabelle2022 ships
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
tools="$root/.tools"

if [ "$(uname -s)-$(uname -m)" != Darwin-arm64 ]; then
  echo "setup.sh supports macOS on Apple silicon only." >&2
  exit 1
fi

afp_url=https://github.com/isabelle-prover/mirror-afp-2022
afp_commit=4027b3a8a24c05c903d0221495cb1e1493ba74da
isabelle_url=https://isabelle.in.tum.de/website-Isabelle2022/dist/Isabelle2022_macos.tar.gz
isabelle_sha256=28444505089e1e88da5c659b3e9b68cf7a234fb8ad9fa74345beacb352cf042d
z3_url=https://isabelle.in.tum.de/components/z3-4.4.0pre-8.tar.gz
z3_sha256=3a763c07ac2ddee4398f7e19183ec8cb646fd4b941ee245171ef1bfc6301432f

# fetch URL SHA256 FILE: download with resume (the Isabelle server sometimes
# resets long transfers) and check the checksum.
fetch() {
  local url=$1 sha=$2 file=$3
  mkdir -p "$(dirname "$file")"
  if [ -f "$file" ] && [ "$(shasum -a 256 "$file" | cut -d' ' -f1)" = "$sha" ]; then
    return
  fi
  for attempt in 1 2 3 4 5 6; do
    curl -fsSL -C - -o "$file" "$url" && break
    echo "    download interrupted, resuming ($attempt)"
  done
  if [ "$(shasum -a 256 "$file" | cut -d' ' -f1)" != "$sha" ]; then
    echo "checksum mismatch for $file" >&2
    rm -f "$file"
    exit 1
  fi
}

echo "==> Isabelle-LLVM with Time submodule"
git -C "$root" submodule update --init proof/third_party/isabelle_llvm_time

echo "==> AFP-2022 at ${afp_commit:0:12}"
afp="$tools/afp-2022"
if [ "$(git -C "$afp" rev-parse HEAD 2>/dev/null || true)" != "$afp_commit" ]; then
  rm -rf "$afp"
  mkdir -p "$afp"
  git -C "$afp" init -q
  git -C "$afp" fetch -q --depth 1 "$afp_url" "$afp_commit"
  git -C "$afp" checkout -q FETCH_HEAD
fi

echo "==> Isabelle2022"
isabelle_home="$tools/Isabelle2022.app"
if [ ! -x "$isabelle_home/bin/isabelle" ]; then
  fetch "$isabelle_url" "$isabelle_sha256" "$tools/dist/isabelle/Isabelle2022_macos.tar.gz"
  tar -xzf "$tools/dist/isabelle/Isabelle2022_macos.tar.gz" -C "$tools"
fi
# One JVM, started while Isabelle reads its settings, ignores every options
# variable. Stop it from registering under the system temp directory.
getsettings="$isabelle_home/lib/scripts/getsettings"
if ! grep -q 'isabelle_jdk java -XX:-UsePerfData' "$getsettings"; then
  sed -i '' 's/isabelle_jdk java -classpath/isabelle_jdk java -XX:-UsePerfData -classpath/' "$getsettings"
fi

echo "==> z3 4.4.0pre for arm64"
z3_home="$tools/components/z3-4.4.0pre-8"
if [ ! -x "$z3_home/arm64-darwin/z3" ]; then
  fetch "$z3_url" "$z3_sha256" "$tools/dist/z3/z3-4.4.0pre-8.tar.gz"
  mkdir -p "$tools/components"
  tar -xzf "$tools/dist/z3/z3-4.4.0pre-8.tar.gz" -C "$tools/components"
fi

echo "==> bash_process for arm64"
bash_process="$tools/components/bash_process/bash_process"
mkdir -p "$(dirname "$bash_process")"
cc -Wall -O2 "$isabelle_home/contrib/bash_process-1.3/bash_process.c" -o "$bash_process"

echo "==> veriT from nixpkgs"
nix build "$root#verit" --out-link "$tools/nix/verit"

echo "==> Isabelle user settings"
# proof/isabelle.sh runs Isabelle with HOME=.tools/home, so these settings and
# every heap Isabelle builds stay inside the repository. They are read after the
# bundled components, so they replace the x86-64 helpers.
user_home="$tools/home/.isabelle/Isabelle2022"
mkdir -p "$user_home/etc"
echo "$z3_home" > "$user_home/etc/components"
cat > "$user_home/etc/settings" <<EOF
ISABELLE_BASH_PROCESS="$bash_process"
ISABELLE_VERIT="$tools/nix/verit/bin/veriT"
# Isabelle's own temporary files default to /tmp/isabelle-\$USER.
ISABELLE_TMP_PREFIX="\$TMPDIR/isabelle"
# Java takes user.home and its temp directory from the account, not from HOME
# and TMPDIR, and registers each JVM under the system temp directory. Keep all
# of that inside the repository. Scala tools such as build read only the
# TOOL options; other Java programs read only the SYSTEM options.
mikan_java_options="-Duser.home=\$USER_HOME -Djava.io.tmpdir=\$TMPDIR -XX:-UsePerfData"
ISABELLE_JAVA_SYSTEM_OPTIONS="\$ISABELLE_JAVA_SYSTEM_OPTIONS \$mikan_java_options"
ISABELLE_TOOL_JAVA_OPTIONS="\$ISABELLE_TOOL_JAVA_OPTIONS \$mikan_java_options"
EOF

echo "==> Check"
"$root/proof/isabelle.sh" getenv ML_PLATFORM Z3_SOLVER ISABELLE_VERIT ISABELLE_BASH_PROCESS
"$("$root/proof/isabelle.sh" getenv -b Z3_SOLVER)" -version

echo "Done. Next: proof/build.sh"
