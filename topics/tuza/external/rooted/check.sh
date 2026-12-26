#!/usr/bin/env bash
# Rebuild only the author's ten local lemmas on a disposable x86-64 Linux runner.
# With --source-only, inspect the pinned files without executing them or fetching Lean.
set -euo pipefail
case "$*" in
    ""|--source-only) ;;
    *) echo 'usage: bash check.sh [--source-only]' >&2; exit 2 ;;
esac
root=$(mktemp -d)
trap 'rm -rf -- "$root"' EXIT
cd "$root"
mkdir note
pin=1bf2df1bfe0d29d3dcf78bb575e9a44777417e8c
curl --proto '=https' --proto-redir '=https' -fsSL --retry 3 --max-filesize 131072 \
    -o gist.json "https://api.github.com/gists/f869b3dcec423417e1a25ca7a3330675/$pin"
python3 -B - "$pin" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import sys

response = json.loads(Path("gist.json").read_bytes())
expected = {
    "Root.lean": "2e7be08e2d7c86ec159b61c779d57611c1f25440c6e4a3cdb640a5360605442f",
    "verify.sh": "21f8f2001eeffffd083907b24e50912ceb55af7a0197c6103384f85549fab97e",
    "proof.md": "b91b12ac5e421793a5090223523e9c9dfeb9cecc1ee490312ef2163f0487e69e",
}
files = response["files"]
if (response["history"][0]["version"] != sys.argv[1]
        or response["owner"]["login"] != "Magicalliuning" or files.keys() != expected.keys()):
    raise SystemExit("Unexpected Gist revision, author or file list")
for name, digest in expected.items():
    entry = files[name]
    data = entry["content"].encode()
    if entry["truncated"] or len(data) != entry["size"] or hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected source bytes for {name}")
    print(digest, name)
    (Path("note") / name).write_bytes(data)

names = ("survive no_entry dirty_bound two_exits replace_two residual cyclic_reduction "
         "side_counts even_path distinct_ports").split()
source = files["Root.lean"]["content"]
if (re.findall(r"^theorem (\w+)", source, re.M) != names
        or re.findall(r"^#print axioms RootedPacking\.(\w+)$", source, re.M) != names
        or re.findall(r"^import (.*)$", source, re.M) != ["Mathlib.Tactic"]):
    raise SystemExit("Unexpected declarations or imports")
with Path("note/Inspect.lean").open("w") as output:
    print("import Root", file=output)
    for name in names:
        print("#check @RootedPacking." + name, file=output)
        print("#print axioms RootedPacking." + name, file=output)
PY
bash -n note/verify.sh
echo 'Checked source hashes, declarations and shell syntax.'
if [[ "$*" == --source-only ]]; then exit 0; fi
test "$(uname -sm)" = 'Linux x86_64'
df -h .
curl --proto '=https' --proto-redir '=https' -fsSL --retry 3 -o lean.tar.zst \
    https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  lean.tar.zst' | sha256sum -c -
tar --zstd -xf lean.tar.zst
rm lean.tar.zst
export PATH="$root/lean-4.33.1-linux/bin:$PATH"
export LEAN_NUM_THREADS=2
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
mathlib=0df444a360eaa60ab8c11dca51a86af692955474
git init -q mathlib
cd mathlib
git remote add origin https://github.com/leanprover-community/mathlib4.git
git fetch --depth=1 origin "$mathlib"
git checkout --detach "$mathlib"
test "$(git rev-parse HEAD)" = "$mathlib"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
echo '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -
lake exe cache get Mathlib.Tactic
lake env bash "$root/note/verify.sh" --local-only
lake env bash -eu -c '
    cd "$1"
    lean -j2 -DwarningAsError=true -o Root.olean Root.lean
    LEAN_PATH="$PWD:$LEAN_PATH" lean -j2 -DwarningAsError=true Inspect.lean
' bash "$root/note"
git diff --exit-code HEAD -- lake-manifest.json lean-toolchain
python3 -B - <<'PY'
import json
from pathlib import Path
import subprocess

for package in json.loads(Path("lake-manifest.json").read_bytes())["packages"]:
    name = package["name"]
    commit = subprocess.check_output(
        ["git", "-C", ".lake/packages/" + name, "rev-parse", "HEAD"], text=True).strip()
    if commit != package["rev"]:
        raise SystemExit("Unexpected dependency commit for " + name)
    print(name, commit)
PY
