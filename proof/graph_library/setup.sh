#!/usr/bin/env bash
# Fetch the toolchain for the Graph Library check into .tools/ (gitignored). Safe to
# rerun; finished steps are skipped. Nothing is written outside the repository.
#
#   - Isabelle2025-2 for macOS (its helpers are native on arm64)
#   - AFP for Isabelle2025-2, pinned to the last commit of its release branch
#   - the Isabelle Graph Library, pinned
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
tools="$root/.tools"

if [ "$(uname -s)-$(uname -m)" != Darwin-arm64 ]; then
  echo "setup.sh supports macOS on Apple silicon only." >&2
  exit 1
fi

isabelle_url=https://isabelle.in.tum.de/website-Isabelle2025-2/dist/Isabelle2025-2_macos.tar.gz
isabelle_sha256=8f187496e295f169952e944745af9e4ae00c9c1cd2ed4cadbcf7d898e444913e
afp_url=https://github.com/isabelle-prover/mirror-afp-2025-2
afp_commit=fa30b560ab754bfbb7a721ee45a921d4b3c04358
library_url=https://github.com/mabdula/Isabelle-Graph-Library
library_commit=a757f36c1ab6ffd7636893d127b114bd6a2d6d2d

# fetch URL SHA256 FILE: download with resume and check the checksum.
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

# checkout DIR URL COMMIT: a shallow clone of one commit.
checkout() {
  local dir=$1 url=$2 commit=$3
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" != "$commit" ]; then
    rm -rf "$dir"
    mkdir -p "$dir"
    git -C "$dir" init -q
    git -C "$dir" fetch -q --depth 1 "$url" "$commit"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
}

echo "==> Isabelle2025-2"
isabelle_home="$tools/Isabelle2025-2.app"
if [ ! -x "$isabelle_home/bin/isabelle" ]; then
  fetch "$isabelle_url" "$isabelle_sha256" "$tools/dist/isabelle/Isabelle2025-2_macos.tar.gz"
  tar -xzf "$tools/dist/isabelle/Isabelle2025-2_macos.tar.gz" -C "$tools"
fi
# One JVM, started while Isabelle reads its settings, ignores every options
# variable. Stop it from registering under the system temp directory.
getsettings="$isabelle_home/lib/scripts/getsettings"
if ! grep -q 'isabelle_jdk java -XX:-UsePerfData' "$getsettings"; then
  sed -i '' 's/isabelle_jdk java -classpath/isabelle_jdk java -XX:-UsePerfData -classpath/' "$getsettings"
fi

echo "==> AFP-2025-2 at ${afp_commit:0:12}"
checkout "$tools/afp-2025-2" "$afp_url" "$afp_commit"

echo "==> Isabelle Graph Library at ${library_commit:0:12}"
checkout "$tools/graph-library" "$library_url" "$library_commit"
# The library's sessions build PDF documents, which needs LaTeX. A session's own
# options win over `isabelle build -o`, so switch the documents off in the checkout.
find "$tools/graph-library" -name ROOT -exec sed -i '' 's/document = pdf/document = false/' {} +

echo "==> Isabelle user settings"
# build.sh runs Isabelle with HOME=.tools/home, so these settings and every heap
# Isabelle builds stay inside the repository.
user_home="$tools/home/.isabelle/Isabelle2025-2"
mkdir -p "$user_home/etc"
cat > "$user_home/etc/settings" <<EOF
# Isabelle's own temporary files default to /tmp/isabelle-\$USER.
ISABELLE_TMP_PREFIX="\$TMPDIR/isabelle"
# Java takes user.home and its temp directory from the account, not from HOME
# and TMPDIR, and registers each JVM under the system temp directory. Keep all
# of that inside the repository.
mikan_java_options="-Duser.home=\$USER_HOME -Djava.io.tmpdir=\$TMPDIR -XX:-UsePerfData"
ISABELLE_JAVA_SYSTEM_OPTIONS="\$ISABELLE_JAVA_SYSTEM_OPTIONS \$mikan_java_options"
ISABELLE_TOOL_JAVA_OPTIONS="\$ISABELLE_TOOL_JAVA_OPTIONS \$mikan_java_options"
EOF

echo "Done. Next: proof/graph_library/build.sh"
