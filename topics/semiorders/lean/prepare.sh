#!/usr/bin/env bash
set -euo pipefail
shared=shared/lean/publication
out=.semiorder
mkdir -p "$out/OpenMathResearch"
cp "$shared"/{lake-manifest.json,lean-toolchain} "$out/"
for m in AlternatingSignRoots OrientedNegativeInterlace; do
  cp "shared/lean/OpenMathResearch/$m.lean" "$out/OpenMathResearch/"
  patch "$out/OpenMathResearch/$m.lean" < "$shared/ports/OpenMathResearch.$m.patch"
done
cp topics/semiorders/lean/*.lean "$out/"
cat > "$out/lakefile.toml" <<'TOML'
name = "semiorder"
version = "0.1.0"
[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
[[lean_lib]]
name = "OpenMathResearch"
[[lean_lib]]
name = "Endpoint"
TOML
