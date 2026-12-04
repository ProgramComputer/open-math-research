#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
lane="$1"
lanes="${2:-16}"
mode="${3:-all}"
pin=4c544ed4099c8227f07d5de77ad1e69fb0740a27
if [[ ! -d nanoda/.git ]]; then
  git init -q nanoda
  git -C nanoda fetch -q --depth 1 https://github.com/ammkrn/nanoda_lib.git "$pin"
  git -C nanoda checkout --detach -q FETCH_HEAD
fi
test "$(git -C nanoda rev-parse HEAD)" = "$pin"
test -z "$(git -C nanoda status --porcelain --untracked-files=no)"
if [[ $mode == arithmetic ]]; then
  git -C nanoda apply "$here/opaque-theorems.patch"
fi
mkdir -p nanoda/src/bin
cp "$here/nanoda-lanes.rs" nanoda/src/bin/lanes.rs
cargo --version
rustc --version
cargo build --release --locked --manifest-path nanoda/Cargo.toml --bin lanes
sha256sum nanoda/target/release/lanes
mkdir "lane-$lane"
cd "lane-$lane"
echo '55aee3352a8f8d61ac21ea9904a9485731b4bb7cd7fdec65a3be7a980ab774de  ../solution.ndjson' > export.sha256
sha256sum -c export.sha256
cat > nanoda.json <<'JSON'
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
/usr/bin/time -v ../nanoda/target/release/lanes "$lane" "$lanes" nanoda.json "$mode" < ../solution.ndjson
sha256sum order.txt > order.sha256
if [[ $mode == arithmetic ]]; then
  git -C ../nanoda apply --reverse "$here/opaque-theorems.patch"
fi
