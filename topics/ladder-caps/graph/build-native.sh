#!/usr/bin/env bash
set -euo pipefail

: "${LADDER_LEAN_NATIVE_BIN:?Set this to the pinned Lean bin directory}"
: "${LADDER_LEAN_NATIVE_PACKAGES:?Set this to the compatible .lake/packages directory}"

export PATH="$LADDER_LEAN_NATIVE_BIN:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
cd "${1:?Pass a freshly prepared staging directory}"
mkdir obj
export LEAN_PATH="$PWD/obj"
for package in "$LADDER_LEAN_NATIVE_PACKAGES"/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version
while IFS= read -r module; do
    printf '\nBuilding %s\n' "$module"
    lean -o "obj/$module.olean" "$module.lean"
done <modules.list
