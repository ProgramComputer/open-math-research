#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -f "$dir"/{strong,thresholds,examples} && rmdir "$dir"' EXIT
python3 -B localization/examples.py
python3 -B localization/review/check.py | diff -u localization/review/check.log -
python3 -B localization/review/trade.py | diff -u localization/review/trade.log -
python3 -B rounding/test.py | diff -u rounding/test.log -
python3 -B rounding/orbit.py | diff -u rounding/orbit.log -
python3 -B rounding/check_six.py | diff -u rounding/check_six.log -
c++ -std=c++17 -O3 rounding/strong.cpp -o "$dir/strong"
"$dir/strong" >"$dir/thresholds" 2>"$dir/examples"
diff -u rounding/strong.log "$dir/thresholds"
diff -u rounding/examples.log "$dir/examples"
python3 -B fixed-seven/seven.py | diff -u fixed-seven/seven.log -
python3 -B fixed-seven/independent.py | diff -u fixed-seven/independent.log -
python3 -B fixed-seven/glue.py | diff -u fixed-seven/glue.log -
echo PASS
