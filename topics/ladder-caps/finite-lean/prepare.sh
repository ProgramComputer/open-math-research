#!/usr/bin/env bash
set -euo pipefail

package=$(cd "$(dirname "$0")" && pwd)
repository=$(cd "${1:-"$package/../../.."}" && pwd)
out=${2:-"$repository/.ladder-caps"}
mode=${3:-all}
certificates=("$package/small-marked.json" "$package/../finite.json")

if [[ "$mode" == matrix ]]; then
    python3 -I "$package/generate.py" "$out" "${certificates[@]}" --matrix
    exit
fi

bash "$package/../graph/prepare.sh" "$repository" "$out"
while IFS= read -r module; do
    case "$module" in
        SixJet|SixCalc|SixCalcRows) source="$repository/topics/ladder-six/lean/$module.lean" ;;
        SevenEightWitness) continue ;;
        *) source="$package/$module.lean" ;;
    esac
    cp "$source" "$out/"
done <"$package/finite-base.modules"
cp "$package/finite-base.modules" "$out/"
case "$mode" in
    base|all)
        (cd "$out" && python3 -I "$package/generate-seven-eight.py")
        ;;
esac

case "$mode" in
    base) ;;
    all) python3 -I "$package/generate.py" "$out" "${certificates[@]}" ;;
    endpoint) python3 -I "$package/generate.py" "$out" "${certificates[@]}" --endpoint ;;
    *) python3 -I "$package/generate.py" "$out" "${certificates[@]}" --shard "$mode" ;;
esac
