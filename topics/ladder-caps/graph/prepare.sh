#!/usr/bin/env bash
set -euo pipefail

package=$(cd "$(dirname "$0")" && pwd)
repository=${1:-"$package/../../.."}
out=${2:-"$repository/.ladder-caps-graph"}
pins="$repository/shared/lean/publication"

mkdir -p "$out"
cp "$pins"/{lean-toolchain,lake-manifest.json} "$out/"
mathlib_revision=$(python3 -c 'import json, sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib"))' "$out/lake-manifest.json")

cat >"$out/lakefile.toml" <<TOML
name = "ladder_caps_graph"
version = "0.1.0"
defaultTargets = ["CapMarkedPolynomial", "GapBridge"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "$mathlib_revision"
TOML

while IFS= read -r module; do
    case "$module" in
        Six*) source="$repository/topics/ladder-six/lean/$module.lean" ;;
        FreeGraph) source="$repository/topics/covered-ladder/lean/$module.lean" ;;
        *) source="$package/$module.lean" ;;
    esac
    cp "$source" "$out/"
    printf '\n[[lean_lib]]\nname = "%s"\n' "$module" >>"$out/lakefile.toml"
done <"$package/modules.list"
cp "$package/modules.list" "$out/"
