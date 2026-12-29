#!/usr/bin/env bash
# Run at the repository root with one unused output directory.
set -euo pipefail
mkdir "$1"
out="$(cd "$1" && pwd -P)"
release="$PWD/shared/lean/release-4.37.1"
cp topics/truthful-pair/lean/*.lean "$out/"
source "$release/environment.sh" "$out"
cd "$out"
# Export the separately written specification before building any of the proofs.
build() {
  local mod
  for mod in "$@"; do
    "$tools/lean" -DwarningAsError=true -s 64000 -o "$mod.olean" "$mod.lean" 2>&1 | tee -a build.log
  done
}
build FacilityRate
build FacilityClaim
"$tools/leanexport" FacilityClaim -- TwoFacility.Claim > statement.ndjson
rc=0
build Bundle || rc=1
build Coefficients || rc=1
build FacilitySlack || rc=1
build FacilityColumns || rc=1
build FacilitySites || rc=1
build FacilityStrategies || rc=1
build FacilityLoss || rc=1
build FacilityPair || rc=1
build FacilityBundles || rc=1
build FacilityMixed || rc=1
build FacilitySingles || rc=1
build FacilityBoundary || rc=1
build FacilityTwo || rc=1
build FacilityUpper || rc=1
build VotingCore || rc=1
build VotingWins || rc=1
build Voting || rc=1
build Star || rc=1
build Sides || rc=1
build Forced || rc=1
build Separation || rc=1
build Tests || rc=1
build HardDraw || rc=1
build Aggregate || rc=1
build Lower || rc=1
build Resolution || rc=1
if [[ $rc != 0 ]]; then exit "$rc"; fi

audit() {
  local mod="$1" theorem="$2" spec="$3" prefix="$4"
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" build.log
  "$tools/leanexport" "$mod" -- "$theorem" > "${prefix}solution.ndjson"
  python3 -I - "$prefix" <<'PYTHON' | tee "${prefix}statement.log"
from pathlib import Path
import hashlib, sys
prefix = sys.argv[1]
data = Path(prefix + "statement.ndjson").read_bytes()
with open(prefix + "solution.ndjson", "rb") as proof:
    if not data or proof.read(len(data)) != data:
        raise ValueError("Statement export differs from proof prefix")
print("Exact statement prefix", len(data), hashlib.sha256(data).hexdigest())
PYTHON
  "$tools/leanchecker" --from-export "${prefix}solution.ndjson" 2>&1 | tee "${prefix}leanchecker.log"
  grep -Fxq 'Lean default kernel accepts the solution' "${prefix}leanchecker.log"
  python3 -I "$release/check.py" "${prefix}solution.ndjson" "$theorem" "$spec" | tee "${prefix}summary.json"
  local count
  count="$(python3 -I - "${prefix}summary.json" <<'PYTHON'
import json, sys
r = json.load(open(sys.argv[1]))
if r["axioms"] != ["Classical.choice", "Quot.sound", "propext"]:
    raise SystemExit("Unexpected axiom")
if r["reachable_declarations"] != r["declaration_count"]:
    raise SystemExit("Extra declarations")
print(r["declaration_count"])
PYTHON
)"
  "$tools/nanoda_bin" "$release/nanoda.json" < "${prefix}solution.ndjson" 2>&1 | tee "${prefix}nanoda.log"
  grep -Fxq "Checked $count declarations with no errors" "${prefix}nanoda.log"
  "$tools/lean4lean" --import "${prefix}solution.ndjson" 2>&1 | tee "${prefix}lean4lean.log"
  grep -Eq '^checked [1-9][0-9]* declarations$' "${prefix}lean4lean.log"
  echo "PASS $theorem : $spec, Lean, Nanoda and Lean4Lean."
}
audit Resolution TwoFacility.resolution TwoFacility.Claim ""
