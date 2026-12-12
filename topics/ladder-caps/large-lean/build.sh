#!/usr/bin/env bash
set -euo pipefail

cd "${1:?Pass the prepared staging directory}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
output=.lake/build/lib/lean
mkdir -p "$output"

for list in modules.list large.modules; do
    while IFS= read -r module; do
        printf 'Building %s\n' "$module"
        lake env lean -s 64000 -o "$output/$module.olean" "$module.lean"
    done <"$list"
done
