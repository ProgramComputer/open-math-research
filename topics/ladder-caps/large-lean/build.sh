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

for module in CapScalarChecks CapCubic CapRootProduct CapScalarMajorant CapEndpointChecks CapEndpoint; do
    build_module "$module"
done
for list in modules.list large.modules; do
    while IFS= read -r module; do
        case "$module" in
            CapScalarChecks|CapCubic|CapRootProduct|CapScalarMajorant|CapEndpointChecks|CapEndpoint) continue ;;
        esac
        build_module "$module"
    done <"$list"
done
