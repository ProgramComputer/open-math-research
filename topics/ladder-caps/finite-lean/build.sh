#!/usr/bin/env bash
set -euo pipefail

cd "${1:?Pass the prepared staging directory}"
mode=${2:-all}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
objects=.lake/build/lib/lean
mkdir -p "$objects"

build_module() {
    printf 'Building %s\n' "$1"
    lake env lean -s 64000 -o "$objects/$1.olean" "$1.lean"
}

build_list() {
    local module
    while IFS= read -r module; do
        build_module "$module"
    done <"$1"
}

case "$mode" in
    base) build_list modules.list; build_list finite-base.modules ;;
    endpoint) build_module FiniteGraphRange ;;
    all)
        build_list modules.list
        build_list finite-base.modules
        for list in FiniteAbs*.modules; do build_list "$list"; done
        build_module FiniteGraphRange
        ;;
    *) build_list "$mode.modules" ;;
esac
