#!/usr/bin/env bash
set -euo pipefail

cd "${1:?Pass the prepared staging directory}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
output=.lake/build/lib/lean
mkdir -p "$output"

build_module() {
    printf 'Building %s\n' "$1"
    lake env lean -s 64000 -o "$output/$1.olean" "$1.lean"
}

build_module CapScalarChecks
for list in modules.list large.modules; do
    while IFS= read -r module; do
        [[ "$module" == CapScalarChecks ]] && continue
        build_module "$module"
    done <"$list"
done
