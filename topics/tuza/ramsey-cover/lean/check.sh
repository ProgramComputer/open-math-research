#!/usr/bin/env bash
# From a clean checkout, supply an empty directory for build artifacts.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
shared="$root/shared/lean/release-4.37.1"
if [[ $# != 1 || -e "$1" ]]; then
  echo 'Supply a new path to create for the build.' >&2
  exit 2
fi
mkdir -p "$1"
cd "$1"
out=$(pwd -P)
cp "$here"/*.lean .
source "$shared/environment.sh" "$out"
test "$(cat "$here/lean-toolchain")" = "$ELAN_TOOLCHAIN"
for module in Threshold Cut Account Budgets Conflict Fractional Transfer Specification Comparison; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
lean -DwarningAsError=true Audit.lean | tee Audit.log
python3 -I - <<'PYREPORT'
from pathlib import Path
import re
reports = {}
for file in ["Comparison.log", "Audit.log"]:
    for name, data in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", Path(file).read_text(), re.M):
        reports[name] = set(data.split(", "))
        if reports[name] != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Unexpected axiom report for {name}")
expected = {"TriangleThreshold." + s for s in
            ("cut two_colors affordable small_cover cut_budget conflict_free "
             "ramseySaving arbitraryDenominator").split()} | {"RamseyCover.verified"}
if set(reports) != expected:
    raise SystemExit(f"Unexpected set of reports: {set(reports) ^ expected}")
print("Checked 9 axiom reports.")
PYREPORT
leanexport Comparison -- RamseyCover.verified >proof.ndjson
python3 -I "$shared/check.py" proof.ndjson RamseyCover.verified RamseyCover.Claim | tee report.json
cmp "$here/../export.json" report.json
n=$(python3 -I - <<'PY'
import json
r = json.load(open("report.json"))
if r["axioms"] != ["Classical.choice", "Quot.sound", "propext"]:
    raise SystemExit("Nonstandard axiom in closure")
if r["reachable_declarations"] != r["declaration_count"]:
    raise SystemExit("Declaration outside the proof's closure")
print(r["declaration_count"])
PY
)
leanchecker --from-export proof.ndjson 2>&1 | tee official.log
grep -Fxq 'Lean default kernel accepts the solution' official.log
nanoda_bin "$shared/nanoda.json" <proof.ndjson 2>&1 | tee nanoda.log
grep -Fxq "Checked $n declarations with no errors" nanoda.log
echo "PASS RamseyCover.verified, both statements and both kernels"
