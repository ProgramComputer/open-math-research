#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B adjacent-review/check-girth-five.py
python3 -B adjacent/double-test.py
python3 -B adjacent/check.py
python3 -B path-review/review.py
python3 -B thick-slots-review/stress.py
python3 -B thick-slots-review/double.py
python3 -B branches-review/audit.py
python3 -B five-review/audit.py
python3 -B four-obstruction/check.py
echo "PASS. All nine checks completed."
