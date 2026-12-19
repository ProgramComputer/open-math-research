# Source this file from a build script with strict shell settings.
# $1 is the absolute directory for build products, populated with .lean sources.
stage="$1"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
export MATHLIB_NO_CACHE_ON_UPDATE=1
prefix="$(lean --print-prefix)"
tools="$prefix/bin"
version="$("$tools/lean" --version)"
[[ "$version" == *"6be762c4573d467cf3159beda61a8e74cc269a36"* ]]
ml="${MATHLIB_SRC:-$stage/mathlib}"
rev=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
if [[ ! -d "$ml" ]]; then
  git clone --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git "$ml"
fi
ml="$(cd "$ml" && pwd -P)"
test "$(git -C "$ml" rev-parse HEAD)" = "$rev"
git -C "$ml" diff --quiet HEAD --
{
  echo "$version"
  echo "mathlib $rev"
  echo "Bundled Nanoda 8de7e0c4ed3052745a7f8725164efd9e76d84c56"
  sha256sum "$tools"/{lean,leanexport,leanchecker,nanoda_bin,lean4lean}
} | tee "$stage/toolchain.txt"
(
  cd "$ml"
  # Build just the imports used by the proof with the matching stable compiler.
  imports=()
  while read -r mod; do imports+=("+$mod:olean"); done < <(
    awk '/^import Mathlib\./ {print $2}' "$stage"/*.lean | LC_ALL=C sort -u
  )
  if [[ "${USE_MATHLIB_CACHE:-0}" == 1 ]]; then
    names=()
    for arg in "${imports[@]}"; do
      name="${arg#+}"
      names+=("${name%:olean}")
    done
    "$tools/lake" exe cache get "${names[@]}" || echo "Building missing imports from source"
  fi
  "$tools/lake" build "${imports[@]}"
  python3 -I - <<'PY'
import json, pathlib, subprocess
for dep in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    d = pathlib.Path(".lake/packages") / dep["name"]
    sha = subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip()
    if sha != dep["rev"]:
        raise SystemExit(f"wrong dependency revision for {d}")
    subprocess.run(["git", "-C", d, "diff", "--quiet", "HEAD", "--"], check=True)
PY
)
export LEAN_PATH="$stage:$ml/.lake/build/lib/lean:$(printf '%s\n' "$ml"/.lake/packages/*/.lake/build/lib/lean | paste -sd: -)"
