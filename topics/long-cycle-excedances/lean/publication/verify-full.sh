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
/usr/bin/time -v bash "$repo/shared/lean/publication/replay-kernel.sh" "$wd" "$out" long-cycle AuditLongCycleAll -- \
  RepositoryQuotientAudit.original_long_cycle_excedance_conjecture AuditLongCycleAll.comparison AuditLongCycleAll.original
sha256sum "$out/long-cycle/solution.ndjson" | tee "$out/export.sha256"
