#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/kakeya-gauge/lean/{GaugeDefs,GaugeGrowth,GaugeTracks}.lean topics/kakeya-exact/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
for mod in ExactQuestion GaugeDefs GaugeGrowth GaugeTracks ExactBase ExactRates ExactProfile ExactPacking ExactWindows ExactCell ExactWindowCover ExactTransfer ExactUpper ExactAngleGrid ExactAngleShell ExactIncidence ExactDensity ExactLower ExactSample ExactResolution; do
  "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  if [[ "$mod" == ExactQuestion ]]; then
    "$tools/leanexport" ExactQuestion -- ExactGauge.Claim > statement.ndjson
  fi
done
grep -Fxq "'ExactGauge.classification' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
grep -Fxq "'ExactGauge.resolution' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
"$tools/leanexport" ExactResolution -- ExactGauge.resolution > solution.ndjson
python3 -I - <<'PY' | tee statement.log
from pathlib import Path
import hashlib
data = Path("statement.ndjson").read_bytes()
with open("solution.ndjson", "rb") as proof:
    if not data or proof.read(len(data)) != data:
        raise ValueError("Statement export differs from proof prefix")
print("Exact statement prefix", len(data), hashlib.sha256(data).hexdigest())
PY
python3 -I "$release/check.py" solution.ndjson ExactGauge.resolution ExactGauge.Claim | tee summary.json
"$tools/leanchecker" --from-export solution.ndjson 2>&1 | tee leanchecker.log
grep -Fxq 'Lean default kernel accepts the solution' leanchecker.log
"$tools/nanoda_bin" "$release/nanoda.json" < solution.ndjson 2>&1 | tee nanoda.log
count="$(python3 -I -c 'import json; print(json.load(open("summary.json"))["declaration_count"])')"
grep -Fxq "Checked $count declarations with no errors" nanoda.log
"$tools/lean4lean" --import solution.ndjson 2>&1 | tee lean4lean.log
grep -Eq '^checked [1-9][0-9]* declarations$' lean4lean.log
echo "PASS: ExactGauge.resolution : ExactGauge.Claim, Lean, Nanoda and Lean4Lean."

# The corollary is a separate module. The original two exports above stay fixed.
"$tools/lean" -DwarningAsError=true -s 64000 -o ExactSigma.olean ExactSigma.lean 2>&1 | tee sigma-build.log
grep -Fxq "'ExactGauge.noSigmaFinite' depends on axioms: [propext, Classical.choice, Quot.sound]" sigma-build.log
"$tools/leanexport" ExactSigma -- ExactGauge.noSigmaFinite > sigma.ndjson
python3 -I "$release/check.py" sigma.ndjson ExactGauge.noSigmaFinite ExactGauge.SigmaClaim | tee sigma-summary.json
sigma_count="$(python3 -I - <<'PY'
import json
from pathlib import Path
r = json.loads(Path("sigma-summary.json").read_text())
if r["axioms"] != ["Classical.choice", "Quot.sound", "propext"]:
    raise SystemExit("Unexpected axiom in the corollary")
if r["reachable_declarations"] != r["declaration_count"]:
    raise SystemExit("Extra declaration outside the proof closure")
print(r["declaration_count"])
PY
)"
"$tools/leanchecker" --from-export sigma.ndjson 2>&1 | tee sigma-leanchecker.log
grep -Fxq 'Lean default kernel accepts the solution' sigma-leanchecker.log
"$tools/nanoda_bin" "$release/nanoda.json" < sigma.ndjson 2>&1 | tee sigma-nanoda.log
grep -Fxq "Checked $sigma_count declarations with no errors" sigma-nanoda.log
"$tools/lean4lean" --import sigma.ndjson 2>&1 | tee sigma-lean4lean.log
grep -Eq '^checked [1-9][0-9]* declarations$' sigma-lean4lean.log
echo "PASS: ExactGauge.noSigmaFinite : ExactGauge.SigmaClaim, Lean, Nanoda and Lean4Lean."
