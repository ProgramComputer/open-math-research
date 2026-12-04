#!/usr/bin/env bash
# Recheck one complete NDJSON file. Both checkers consume the same authenticated bytes.
set -euo pipefail
out="$(cd "$1" && pwd -P)"
file="$out/solution.ndjson"
prefix="$(lean --print-prefix)"
lean --version | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
(cd "$out" && sha256sum --check export.sha256)
case "$2" in
  nanoda)
    # The parallel workers have fixed 16 MiB stacks. Use the main thread.
    ulimit -s 1048576
    cat > "$out/nanoda.json" <<'JSON'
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
JSON
    count="$(python3 -I -c 'import sys,json;print(json.load(open(sys.argv[1]))["declaration_count"])' "$out/summary.json")"
    sha256sum "$prefix/bin/nanoda_bin"
    /usr/bin/time -v "$prefix/bin/nanoda_bin" "$out/nanoda.json" < "$file" 2>&1 | tee "$out/nanoda.log"
    grep -Fxq "Checked $count declarations with no errors" "$out/nanoda.log"
    ;;
  leanchecker)
    sha256sum "$prefix/bin/leanchecker"
    /usr/bin/time -v "$prefix/bin/leanchecker" --from-export "$file" 2>&1 | tee "$out/leanchecker.log"
    grep -Fxq 'Lean default kernel accepts the solution' "$out/leanchecker.log"
    ;;
  *) exit 2 ;;
esac
echo "PASS $2"
