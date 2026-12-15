# Source this file from a build script with strict shell settings.
# $1 is the absolute directory for build products, populated with .lean sources.
stage="$1"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0
export MATHLIB_NO_CACHE_ON_UPDATE=1
prefix="$(lean --print-prefix)"
tools="$prefix/bin"
version="$("$tools/lean" --version)"
[[ "$version" == *"8ace68f13a4e75a6379035dc8cb6366221ca8c1d"* ]]
ml="${MATHLIB_SRC:-$stage/mathlib}"
rev=0c200c9b54fe785fbaeea52be8f47c60245788bc
if [[ ! -d "$ml" ]]; then
  git clone --depth 1 --branch v4.37.0-rc2 https://github.com/leanprover-community/mathlib4.git "$ml"
fi
ml="$(cd "$ml" && pwd -P)"
test "$(git -C "$ml" rev-parse HEAD)" = "$rev"
git -C "$ml" diff --quiet HEAD --
{
  echo "$version"
  echo "mathlib $rev"
  echo "Bundled Nanoda 8de7e0c4ed3052745a7f8725164efd9e76d84c56"
  sha256sum "$tools"/{lean,leanexport,leanchecker,nanoda_bin}
} | tee "$stage/toolchain.txt"
(
  cd "$ml"
  # Compile this exact mathlib source with the stable kernel, ignoring its RC toolchain.
  imports=()
  while read -r mod; do imports+=("+$mod:olean"); done < <(
    awk '/^import Mathlib\./ {print $2}' "$stage"/*.lean | LC_ALL=C sort -u
  )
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
