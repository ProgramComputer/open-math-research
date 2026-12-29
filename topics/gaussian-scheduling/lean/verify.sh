#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/gaussian-scheduling/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build GaussianClaim
"$tools/leanexport" GaussianClaim -- Sensor.Claim > statement.ndjson
rc=0
for mod in GaussianPolicy GaussianMoments; do
  if [[ -e "$mod.lean" ]]; then
    build "$mod" || rc=1
  fi
done
exit "$rc"
