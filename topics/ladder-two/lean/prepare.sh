#!/usr/bin/env bash
set -euo pipefail
shared=shared/lean/publication
out=.ladder
mkdir -p "$out/OpenMathResearch"
cp "$shared"/{lake-manifest.json,lean-toolchain} "$out/"
for m in AlternatingSignRoots OrientedNegativeInterlace; do
  cp "shared/lean/OpenMathResearch/$m.lean" "$out/OpenMathResearch/"
  patch "$out/OpenMathResearch/$m.lean" < "$shared/ports/OpenMathResearch.$m.patch"
done
cp shared/lean/Endpoint.lean "$out/"
cp topics/ladder-two/lean/*.lean "$out/"
cat > "$out/lakefile.toml" <<'TOML'
name = "ladder"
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
for f in "$out"/*.lean; do
  module=$(basename "$f" .lean)
  if [ "$module" != Endpoint ]; then
    printf '[[lean_lib]]\nname = "%s"\n' "$module" >> "$out/lakefile.toml"
  fi
done
