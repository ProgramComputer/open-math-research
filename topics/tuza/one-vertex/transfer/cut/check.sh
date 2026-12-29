#!/usr/bin/env bash
# Run from the directory containing this file with Python 3.10+.
set -euo pipefail
( cd obstructions && python3 -B cut-check.py | diff -u cut-check.txt - )
( cd forests && python3 -B six.py | diff -u six.txt - )
python3 -B check-six.py | diff -u check-six.txt -
for file in menger-review.md menger-column-review.md
do
    sed -n '/^~~~python$/,/^~~~$/p' "$file" | sed '1d;$d'
done | python3 -B | diff -u <(sed -n '/^~~~text$/,/^~~~$/p' menger-column-review.md | sed '1d;$d') -
python3 -I -B global-stress.py | diff -u global-stress.txt -
python3 -I -B obstructions/network.py | diff -u obstructions/network.txt -
echo "PASS: obstruction, two matchings and independent reviews"
