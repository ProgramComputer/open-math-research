#!/bin/sh
set -eu
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cxx=${CXX:-c++}
"$cxx" -O3 -std=c++20 "$dir/domain.cpp" -o "$temp/domain"
"$cxx" -O3 -std=c++20 "$dir/price.cpp" -o "$temp/price"
for shape in hole full; do
    python3 -B "$dir/check.py" "$shape" --columns > "$temp/columns"
    "$temp/domain" "$shape" > "$temp/graphs"
    "$temp/price" "$temp/columns" < "$temp/graphs" > "$temp/prices"
    python3 -B "$dir/check.py" "$shape" < "$temp/prices"
done
