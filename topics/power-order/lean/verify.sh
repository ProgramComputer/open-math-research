#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/power-order/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
for mod in PowerQuestion PowerConverse PowerBase PowerSlope PowerLists PowerConvex PowerPrefix PowerEndpoints PowerSecant PowerRatio PowerMixture PowerShort PowerResolution; do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  if [[ "$mod" == PowerQuestion ]]; then
    "$tools/leanexport" PowerQuestion -- PowerOrder.Claim > statement.ndjson
  fi
done
grep -Fxq "'PowerOrder.concave_step' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
grep -Fxq "'PowerOrder.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
"$tools/leanexport" PowerResolution -- PowerOrder.resolution > solution.ndjson
python3 -I - <<'PY' | tee statement.log
from pathlib import Path
import hashlib
data = Path("statement.ndjson").read_bytes()
with open("solution.ndjson", "rb") as proof:
    if not data or proof.read(len(data)) != data:
        raise ValueError("Statement export differs from proof prefix")
print("Exact statement prefix", len(data), hashlib.sha256(data).hexdigest())
PY
python3 -I "$release/check.py" solution.ndjson PowerOrder.resolution PowerOrder.Claim | tee summary.json
"$tools/leanchecker" --from-export solution.ndjson 2>&1 | tee leanchecker.log
grep -Fxq 'Lean default kernel accepts the solution' leanchecker.log
"$tools/nanoda_bin" "$release/nanoda.json" < solution.ndjson 2>&1 | tee nanoda.log
count="$(python3 -I -c 'import json; print(json.load(open("summary.json"))["declaration_count"])')"
grep -Fxq "Checked $count declarations with no errors" nanoda.log
"$tools/lean4lean" --import solution.ndjson 2>&1 | tee lean4lean.log
grep -Eq '^checked [1-9][0-9]* declarations$' lean4lean.log
echo "PASS: PowerOrder.resolution : PowerOrder.Claim, Lean, Nanoda and Lean4Lean."
