#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/bernoulli-region/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build TiltClaim
"$tools/leanexport" TiltClaim -- Tilt.Claim > statement.ndjson
rc=0
build Definitions || rc=1
build Shape || rc=1
build Hyper || rc=1
build Ratio || rc=1
build BasicTilt || rc=1
build Cap || rc=1
build SignAlgebra || rc=1
build TiltInverse || rc=1
build Ramp || rc=1
build Bend || rc=1
build Slice || rc=1
build Sign || rc=1
build Endpoints || rc=1
build Support || rc=1
build Resolution || rc=1
exit "$rc"
