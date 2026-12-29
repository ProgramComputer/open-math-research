#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/seven-channels/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build ChannelClaim
"$tools/leanexport" ChannelClaim -- Channels.Claim > statement.ndjson
rc=0
build Sequence || rc=1
build ReturnTime || rc=1
build Average || rc=1
build Expectation || rc=1
exit "$rc"
