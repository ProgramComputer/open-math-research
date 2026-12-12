#!/usr/bin/env bash
set -euo pipefail

package=$(cd "$(dirname "$0")" && pwd)
repository=$(cd "${1:-"$package/../../.."}" && pwd)
out=${2:-"$repository/.ladder-caps-large"}

bash "$package/../graph/prepare.sh" "$repository" "$out"
while IFS= read -r module; do
    cp "$package/$module.lean" "$out/"
    printf '\n[[lean_lib]]\nname = "%s"\n' "$module" >>"$out/lakefile.toml"
done <"$package/large.modules"
cp "$package/large.modules" "$out/"
