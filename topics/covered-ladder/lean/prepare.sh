#!/usr/bin/env bash
set -euo pipefail
shared=shared/lean/publication
out=.covered
mkdir -p "$out/OpenMathResearch"
cp "$shared"/{lake-manifest.json,lean-toolchain} "$out/"
for m in AlternatingSignRoots OrientedNegativeInterlace; do
  cp "shared/lean/OpenMathResearch/$m.lean" "$out/OpenMathResearch/"
  patch "$out/OpenMathResearch/$m.lean" < "$shared/ports/OpenMathResearch.$m.patch"
done
# Match the publication branch's helper visibility on both branches.
src="$out/OpenMathResearch/AlternatingSignRoots.lean"
sed 's/^theorem opposite_signs /private theorem opposite_signs /' "$src" > "$src.tmp"
mv "$src.tmp" "$src"
cp shared/lean/Endpoint.lean "$out/"
cp topics/ladder-three/lean/LadderRoots.lean "$out/"
# The cap-three initial rows are unused by the coefficient arithmetic.
sed '1s/import LadderData/import Mathlib.Data.Real.Basic/' topics/ladder-three/lean/LadderPoly.lean > "$out/LadderPoly.lean"
cp topics/ladder-six/lean/Six{Connectivity,Graph,Grid,Grow,Insert,Observe,Parts,State,Statement,Sum,Transfer,Union,Weight}.lean "$out/"
cp topics/covered-ladder/lean/*.lean "$out/"
cat > "$out/lakefile.toml" <<'TOML'
name = "covered"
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
