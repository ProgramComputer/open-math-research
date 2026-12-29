#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/quadratic-dominance/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build CongestionClaim
"$tools/leanexport" CongestionClaim -- Congestion.Claim > statement.ndjson
rc=0
build SlackDefs || rc=1
build Moments || rc=1
build SlackPoly || rc=1
build Slack || rc=1
build Load || rc=1
build Users || rc=1
build Tests || rc=1
build Aggregate || rc=1
build Upper || rc=1
build Bernstein || rc=1
build Indifference || rc=1
build Orbit || rc=1
exit "$rc"
