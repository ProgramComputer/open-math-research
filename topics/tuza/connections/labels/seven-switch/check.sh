#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -f "$out"/{gen,rows,counts} && rmdir "$out"' EXIT
c++ -O2 -std=c++17 gen.cpp -o "$out/gen"
"$out/gen" >"$out/rows" 2>"$out/counts"
cmp reps.txt "$out/rows"
cmp summary.log "$out/counts"
python3 -B screen.py | diff -u screen.log -
python3 -B review/verify.py | diff -u review/check.log -
echo PASS
