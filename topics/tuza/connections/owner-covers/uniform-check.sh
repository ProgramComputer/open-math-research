#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B -c 'import sys
if sys.version_info < (3, 10) or not __debug__:
    raise SystemExit("Use Python 3.10 or later with assertions enabled")'
for test in eight-cost-check uniform-check uniform-review oriented-contact-review oriented-check oriented-review; do
    python3 -B "$test.py" | diff -u "$test.log" -
done
python3 -B two-units-review.py --impact | diff -u two-units-review.log -
echo 'PASS uniform cover'
