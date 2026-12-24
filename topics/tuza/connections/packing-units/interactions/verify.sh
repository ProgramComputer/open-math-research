#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work"/{forest,four,verify.log,construction} && rmdir "$work"' EXIT
c++ -O3 -std=c++17 four/verify.cpp -o "$work/four"
"$work/four" | tee "$work/verify.log"
diff -u four/verify.log "$work/verify.log"
python3 -B four-review/check.py
c++ -O3 -std=c++17 forest/check.cpp -o "$work/forest"
"$work/forest"
python3 -B forest/witnesses.py
python3 -B apex/split.py
python3 -B apex-audit/covers.py
python3 -B apex-audit/exchanges.py
python3 -B activecheck/tests.py
python3 -B cycle-audit/check.py
python3 -B cycle-audit/local.py
python3 -B cycle-audit/separate.py
c++ -O3 -std=c++17 construction-review.cpp -o "$work/construction"
"$work/construction"
python3 -B switch/verify_switches.py | diff -u switch/verify_switches.log -
python3 -B switch/outside.py | diff -u switch/outside.log -
python3 -B cayley/check.py
python3 -B all-leg/verify.py | diff -u all-leg/verify.log -
python3 -B all-leg/review/verify_review.py | diff -u all-leg/review/review.log -
python3 -B two-leg/check.py | diff -u two-leg/check.log -
python3 -B packed-hinges/check.py | diff -u packed-hinges/check.log -
python3 -B freehinges/verify_exchanges.py | diff -u freehinges/verify_exchanges.log -
python3 -B freehinges/verify_payments.py | diff -u freehinges/verify_payments.log -
echo PASS
