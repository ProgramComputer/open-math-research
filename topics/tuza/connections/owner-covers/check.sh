#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B -c 'import sys
if sys.version_info < (3,10) or not __debug__: raise SystemExit("Use Python 3.10 or later with assertions enabled")'
python3 -B fee.py | diff -u fee.log -
python3 -B joint.py | diff -u joint.log -
for test in pair-audit pair-obstruction pair-bipartite bipartite-review; do
    python3 -B "$test.py" | diff -u "$test.log" -
done
python3 -B stars/rows.py | diff -u stars/rows.log -
python3 -B stars/audit.py | diff -u stars/audit.log -
python3 -B priority-audit.py | diff -u priority-audit.log -
python3 -B block-check.py | diff -u block-check.log -
python3 -B isolated-check.py | diff -u isolated-check.log -
python3 -B slots.py | diff -u slots.log -
python3 -B donor-check.py | diff -u donor-check.log -
echo PASS
