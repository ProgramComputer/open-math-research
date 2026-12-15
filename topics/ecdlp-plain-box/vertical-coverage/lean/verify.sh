#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.0"
cp shared/lean/finite-fiber-counts/{PrimeCorrelation,VerticalMoment}.lean \
   topics/ecdlp-plain-box/vertical-coverage/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
for mod in PrimeCorrelation VerticalMoment VerticalCore VerticalStatement VerticalVariance \
           VerticalChord VerticalEnergy VerticalTarget VerticalSolution; do
  "$tools/lean" -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
done
grep -Fxq "'Vertical.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
"$tools/leanexport" VerticalSolution -- Vertical.coverage > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Vertical.coverage Prescribed.Statement | tee summary.json
"$tools/leanchecker" --from-export solution.ndjson 2>&1 | tee leanchecker.log
grep -Fxq 'Lean default kernel accepts the solution' leanchecker.log
"$tools/nanoda_bin" "$release/nanoda.json" < solution.ndjson 2>&1 | tee nanoda.log
count="$(python3 -I -c 'import json; print(json.load(open("summary.json"))["declaration_count"])')"
grep -Fxq "Checked $count declarations with no errors" nanoda.log
echo "PASS: Vertical.coverage : Prescribed.Statement, both kernels."
