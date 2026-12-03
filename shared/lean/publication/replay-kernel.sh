#!/usr/bin/env bash
# Replay the declaration-closed export from an already built v4.36.0 workspace.
set -euo pipefail

if [[ $# -lt 3 ]]; then
  echo 'Usage: replay-kernel.sh BUILD ARTIFACTS TOPIC [MODULE ... -- THEOREM ...]' >&2
  exit 2
fi

script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
workspace="$(cd -- "$1" && pwd -P)"
mkdir -p -- "$2"
artifact_root="$(cd -- "$2" && pwd -P)"
topic="$3"
shift 3
if [[ ! "$topic" =~ ^[a-z][a-z0-9-]*$ ]]; then
  echo "Invalid audit label: $topic" >&2
  exit 2
fi
if [[ $# -gt 0 ]]; then
  modules=()
  while [[ $# -gt 0 && "$1" != -- ]]; do
    modules+=("$1")
    shift
  done
  if [[ ${#modules[@]} -eq 0 || $# -lt 2 ]]; then
    echo 'Provide at least one module and one theorem, separated by --.' >&2
    exit 2
  fi
  shift
  theorems=("$@")
  for name in "${modules[@]}" "${theorems[@]}"; do
    if [[ ! "$name" =~ ^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z0-9_][A-Za-z0-9_]*)*$ ]]; then
      echo "Invalid module or theorem name: $name" >&2
      exit 2
    fi
  done
else
  case "$topic" in
  prism)
    modules=(PrismDimensions PrismFamilyInterlacing AuditPrismExportType AuditPrismSourceBridge)
    theorems=(PrismSplit.finBoxSplitCounterexample PrismFamily.familyBoxSplitCounterexample AuditExportType.prismSix AuditExportType.prismFamily AuditReference.prismSourcePublished AuditReference.prismSourceAdmissible)
    ;;
  catalan)
    modules=(CatalanStrictPeaksAllInterlacing AuditCatalanExportType AuditCatalanWordBridge AuditCatalanFullSource)
    theorems=(CatalanStrictPeaks.strict_peaks_all_lengths AuditExportType.catalan AuditReference.catalanPolynomial_eq AuditReference.catalanSourcePublished AuditReference.catalanSourceOriginal)
    ;;
  ribbon-foundation)
    modules=(RibbonNarayana AuditRibbonSource)
    theorems=(Ribbon.Source.IsRibbonPresentation.narayana AuditRibbonSource.original AuditRibbonSource.published AuditRibbonSource.rankZero)
    ;;
  *)
    echo "Unknown audit topic: $topic" >&2
    exit 2
    ;;
  esac
fi

artifact_dir="$artifact_root/$topic"
mkdir -- "$artifact_dir"
cd -- "$workspace"
mathlib_expected=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
mathlib_actual="$(git -C .lake/packages/mathlib rev-parse HEAD)"
if [[ "$mathlib_actual" != "$mathlib_expected" ]]; then
  echo "Wrong Mathlib revision: $mathlib_actual" >&2
  exit 1
fi

lean_prefix="$(lake env lean --print-prefix)"
lean_version="$("$lean_prefix/bin/lean" --version)"
if [[ "$lean_version" != *'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'* ]]; then
  echo "Wrong Lean version: $lean_version" >&2
  exit 1
fi
exporter="$lean_prefix/bin/leanexport"
official_checker="$lean_prefix/bin/leanchecker"
independent_checker="$lean_prefix/bin/nanoda_bin"
for tool in "$exporter" "$official_checker" "$independent_checker"; do
  [[ -x "$tool" ]] || { echo "Missing release executable: $tool" >&2; exit 1; }
done
{
  echo "$lean_version"
  echo "Mathlib commit $mathlib_actual"
  echo 'Bundled Nanoda source 4c544ed4099c8227f07d5de77ad1e69fb0740a27'
  sha256sum -- "$lean_prefix/bin/lean" "$exporter" "$official_checker" "$independent_checker"
} > "$artifact_dir/toolchain.txt"

export_file="$artifact_dir/solution.ndjson"
lake env "$exporter" "${modules[@]}" -- "${theorems[@]}" \
  > "$export_file" 2> "$artifact_dir/export.stderr"
if [[ -s "$artifact_dir/export.stderr" ]]; then
  cat -- "$artifact_dir/export.stderr" >&2
fi
python3 -I "$script_dir/audit_export.py" "$export_file" "${theorems[@]}" \
  > "$artifact_dir/dependencies.json"

"$official_checker" --from-export "$export_file" 2>&1 | tee "$artifact_dir/leanchecker.log"
grep -Fxq 'Lean default kernel accepts the solution' "$artifact_dir/leanchecker.log"

cat > "$artifact_dir/nanoda.json" <<'EOF'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 1,
  "print_axioms": false,
  "print_success_message": true
}
EOF
"$independent_checker" "$artifact_dir/nanoda.json" < "$export_file" \
  2>&1 | tee "$artifact_dir/nanoda.log"
declaration_count="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["declaration_count"])' \
  "$artifact_dir/dependencies.json")"
grep -Fxq "Checked $declaration_count declarations with no errors" "$artifact_dir/nanoda.log"
printf '%s\n' 'PASS: exact export passed the official Lean kernel and independent Rust Nanoda.' \
  | tee "$artifact_dir/VERDICT.txt"
python3 -I - "$artifact_dir/dependencies.json" <<'PYTHON' | tee "$artifact_dir/summary.json"
import json, sys
with open(sys.argv[1]) as source:
    report = json.load(source)
for root in report["roots"].values():
    root.pop("reachable_declarations")
print(json.dumps(report, sort_keys=True))
PYTHON
