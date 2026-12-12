#!/usr/bin/env bash
set -euo pipefail

cd "${1:?Pass the prepared staging directory}"
mapfile -t imports < <(
    { awk '/^import Mathlib/{print $2}' *.lean; echo Mathlib.Tactic.IntervalCases; } | sort -u
)
lake exe cache get "${imports[@]}"
actual_revision=$(git -C .lake/packages/mathlib rev-parse HEAD)
expected_revision=$(python3 -I -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"] == "mathlib"))')
test "$actual_revision" = "$expected_revision"
