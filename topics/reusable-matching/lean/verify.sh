#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.0"
cp topics/reusable-matching/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
for mod in RmBase RmModel RmDynModel RmRaw RmAv RmLPBase RmQuestion RmRanks RmDynGreedy RmDynLaw RmProjection RmDynRaw RmLP RmLPAvg RmDynLoad RmDynProfile RmCapture RmThresholdCore RmThreshold RmSignal RmConditional RmTotals RmAggregateBase RmAggregate RmCharge RmAuxiliary RmBound RmResolution; do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
done
grep -Fxq "'Reuse.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
"$tools/leanexport" RmResolution -- Reuse.resolution > solution.ndjson
python3 -I "$release/check.py" solution.ndjson Reuse.resolution Reuse.SampleFree | tee summary.json
"$tools/leanchecker" --from-export solution.ndjson 2>&1 | tee leanchecker.log
grep -Fxq 'Lean default kernel accepts the solution' leanchecker.log
"$tools/nanoda_bin" "$release/nanoda.json" < solution.ndjson 2>&1 | tee nanoda.log
count="$(python3 -I -c 'import json; print(json.load(open("summary.json"))["declaration_count"])')"
grep -Fxq "Checked $count declarations with no errors" nanoda.log
"$tools/lean4lean" --import solution.ndjson 2>&1 | tee lean4lean.log
grep -Eq '^checked [1-9][0-9]* declarations$' lean4lean.log
echo "PASS: Reuse.resolution : Reuse.SampleFree, Lean, Nanoda and Lean4Lean."
