#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/extra-machines/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build MachineModel
build MachineClaim
"$tools/leanexport" MachineClaim -- Extra.Claim > statement.ndjson
rc=0
build Scale || rc=1
build Blocks || rc=1
build History || rc=1
build Padding || rc=1
build Prefix || rc=1
build Law || rc=1
build Integral || rc=1
exit "$rc"
