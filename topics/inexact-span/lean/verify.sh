#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/inexact-span/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build InexactClaim
"$tools/leanexport" InexactClaim -- Inexact.Claim > statement.ndjson
rc=0
build Benchmark || rc=1
build ProfileShape || rc=1
build ProfileScale || rc=1
build Profiles || rc=1
build OracleBasic || rc=1
build OracleSmooth || rc=1
build Minimize || rc=1
build Support || rc=1
build Span || rc=1
exit "$rc"
