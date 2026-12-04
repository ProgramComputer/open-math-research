#!/usr/bin/env bash
# Run only after all proof modules have built in the pinned workspace.
set -euo pipefail
ulimit -Sn 65536
here="$(cd "$(dirname "$0")" && pwd -P)"
repo="$(cd "$here/../../../.." && pwd -P)"
wd="$(cd "$1" && pwd -P)"
mkdir -p "$2"
out="$(cd "$2" && pwd -P)"
cp "$wd/modules.json" "$out/"
cd "$wd"
export LEAN_PATH="$wd/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
cat > "$out/Check.lean" <<'LEAN'
import AuditLongCycleAll
#print RepositoryQuotientAudit.OriginalLongCycleExcedanceConjecture
#print LiteralCycleLengthStatement.row
#print LiteralCycleLengthStatement.consecutive
#print AuditLongCycleAll.polynomial
#print AuditLongCycleAll.claim
#print AuditLongCycleAll.comparison
#print axioms RepositoryQuotientAudit.original_long_cycle_excedance_conjecture
#print axioms AuditLongCycleAll.comparison
#print axioms AuditLongCycleAll.original
LEAN
lake env lean "$out/Check.lean" | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import sys,re
text=open(sys.argv[1]).read()
for name in ['RepositoryQuotientAudit.original_long_cycle_excedance_conjecture',
             'AuditLongCycleAll.comparison','AuditLongCycleAll.original']:
    row=re.search("'"+re.escape(name)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text)
    if not row or set((row[1] or '').replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Missing or unexpected axiom report for '+name)
PY
df -h .
free -h
prefix="$(lake env lean --print-prefix)"
lean --version | tee "$out/toolchain.txt"
grep -Fq '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' "$out/toolchain.txt"
git -C .lake/packages/mathlib rev-parse HEAD | tee -a "$out/toolchain.txt"
grep -Fxq 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' "$out/toolchain.txt"
sha256sum "$prefix/bin/"{lean,leanexport,leanchecker,nanoda_bin} | tee -a "$out/toolchain.txt"
roots=(RepositoryQuotientAudit.original_long_cycle_excedance_conjecture AuditLongCycleAll.comparison AuditLongCycleAll.original)
/usr/bin/time -v lake env "$prefix/bin/leanexport" AuditLongCycleAll -- "${roots[@]}" > "$out/solution.ndjson"
(cd "$out" && sha256sum solution.ndjson | tee export.sha256)
/usr/bin/time -v python3 -I "$repo/shared/lean/publication/audit_export.py" "$out/solution.ndjson" "${roots[@]}" > "$out/dependencies.json"
python3 -I - "$out" <<'PY' | tee "$out/summary.json"
import json,sys,pathlib
out=pathlib.Path(sys.argv[1])
d=json.loads((out/'dependencies.json').read_text())
if d['export_sha256']!=(out/'export.sha256').read_text().split()[0]:
    raise SystemExit('Export hash mismatch')
for r in d['roots'].values():
    del r['reachable_declarations']
print(json.dumps(d,indent=2,sort_keys=True))
PY
if [[ ${3:-both} == export-only ]]; then exit 0; fi
bash "$here/check-export.sh" "$out" nanoda
bash "$here/check-export.sh" "$out" leanchecker
