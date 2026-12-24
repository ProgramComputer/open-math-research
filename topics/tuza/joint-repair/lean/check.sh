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
pin=dafa2cb67fde0e1308f706c8b42c87e2c7840f61
if [[ -n "${TUZA_SRC:-}" ]]; then
  src="$TUZA_SRC"
else
  src="$out/source"
  git init -q "$src"
  git -C "$src" remote add origin https://github.com/AaKanrui/math.git
  git -C "$src" fetch --depth=1 origin "$pin"
fi
test "$(git -C "$src" rev-parse "$pin:Tuza")" = 6d0f2c6d5c725faaead81fa35eb12445f71e2567
git -C "$src" archive "$pin" Tuza/TuzaLean | tar -xf - --strip-components=1
python3 -I "$here/compat.py" TuzaLean
cp "$here"/*.lean .
awk '/^import Mathlib\./ {print $1,$2}' TuzaLean/*.lean TuzaLean/Local/*.lean | LC_ALL=C sort -u >Imports.lean
source "$shared/environment.sh" "$out"
python3 -I "$here/build.py"
leanexport VerifiedRepair -- TuzaJoint.verifiedRepair >proof.ndjson
python3 -I "$shared/check.py" proof.ndjson TuzaJoint.verifiedRepair TuzaJoint.Claim | tee report.json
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
echo "PASS TuzaJoint.verifiedRepair, both statements and both kernels"
