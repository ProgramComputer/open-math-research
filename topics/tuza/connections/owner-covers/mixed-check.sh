#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B -c 'import sys
if sys.version_info < (3, 10) or not __debug__:
    raise SystemExit("Use Python 3.10 or later with assertions enabled")'
for name in vreview-pages eqgeom-local eaudit-local eaudit-glue eaudit-alias combined-alias vreview-budget mixed-prices mixed-recount; do
  python3 -B "$name.py" | diff -u "$name.log" -
done
echo "PASS enlarged demands"
