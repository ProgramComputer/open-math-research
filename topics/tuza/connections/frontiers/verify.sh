#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for task in flags/check flags/review/independent exchange/check exchange/review/independent \
            ergodic/check ergodic/review/recheck sos/verify sos/auxiliary sos/review/recheck \
            minors/example minors/obstruction minors/clique_facts minors/review/check
do
  echo "Running $task"
  (cd "$(dirname "$task")" && python3 -B "$(basename "$task").py")
done
(cd transport && python3 -B verify.py | diff -u verify.log - && python3 -B review/check.py | diff -u review/check.log -)
bash ../labels/seven-switch/check.sh
echo PASS
