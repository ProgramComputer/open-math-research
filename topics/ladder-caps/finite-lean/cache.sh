#!/usr/bin/env bash
set -euo pipefail

pins=${2:?Pass the tracked publication Lake manifest}
expected_revision=$(python3 -I -c 'import json,sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib"))' "$pins")

cd "${1:?Pass the prepared staging directory}"
imports=()
while IFS= read -r module; do
    imports+=("$module")
done < <({
    find . -name .lake -prune -o -name '*.lean' -type f -exec awk '/^import Mathlib/{print $2}' {} +
    echo Mathlib.Tactic.IntervalCases
} | sort -u)
lake exe cache get "${imports[@]}"
actual_revision=$(git -C .lake/packages/mathlib rev-parse HEAD)
test "$actual_revision" = "$expected_revision"
