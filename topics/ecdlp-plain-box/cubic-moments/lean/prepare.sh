#!/usr/bin/env bash
set -euo pipefail
out=.cubic-moments
mkdir "$out"
cp shared/lean/publication/{lean-toolchain,lake-manifest.json} "$out/"
cp shared/lean/finite-fiber-counts/*.lean topics/ecdlp-plain-box/cubic-moments/lean/*.lean "$out/"
cat > "$out/lakefile.toml" <<'TOML'
name = "cubicMoments"
version = "0.1.0"
[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOML
for f in "$out"/*.lean; do
  printf '[[lean_lib]]\nname = "%s"\n' "$(basename "$f" .lean)" >> "$out/lakefile.toml"
done
