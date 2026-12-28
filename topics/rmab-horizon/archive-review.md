# Review of the restless bandit proof archive

**Pass.** On 28 December 2026 an independent agent-assisted review compared [Zenodo version 1.0](https://doi.org/10.5281/zenodo.25733458) with [the published proof sources](https://github.com/ProgramComputer/open-math-research/tree/1506e9f2719263a8a0f5e48a454f8ae9e50c057c/topics/rmab-horizon/lean). This review checked the public files and metadata. It did not rerun the [proof build or kernel replays](https://github.com/ProgramComputer/open-math-research/blob/1506e9f2719263a8a0f5e48a454f8ae9e50c057c/topics/rmab-horizon/verification.md#clean-build-and-kernel-replay).

The DOI resolved to record 25733458. The [public API](https://zenodo.org/api/records/25733458) listed one file, `rmab-horizon-Lean.zip` (10,433 bytes). Its MD5 matched Zenodo's `018e3f80ff42c8f367ce6e9a229bb00a`. Its SHA-256 was `c7acffe9d5cb1786c36da3d3704ac69fe3a5afbada7248da989f91511b3d425a`. All seven members matched the published files byte for byte. The ZIP comment matched the repository's ISC license.

Theorem `Bandit.resolution : Bandit.Counterexample` is in `BResolution`. It imports `BClaim`, `BDrift`, `BArm` and `BGain`. The drift proof imports `BJoint`. The claim, arm, gain and joint modules import `BQuestion`. Its five explicit imports are all from mathlib. No shared repository proof module is missing. The shared files used by the build are verification tools.

The Zenodo description, [build environment](https://github.com/ProgramComputer/open-math-research/blob/1506e9f2719263a8a0f5e48a454f8ae9e50c057c/shared/lean/release-4.37.1/environment.sh) and verification record agree on Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`) and mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. That mathlib revision pins the same toolchain and supplies the dependency lockfile. The published `export.json` gives the same theorem type and Lean revision. The record identifies Nanoda and Lean4Lean and links to their revisions through the verification report.

All five description links returned HTTP 200. The four GitHub links point to the verified commit, including the build heading in `verification.md`, the verification record itself, the topic README and the blind review. The fifth identifies Narasimha and Gast's arXiv version 2. The creator ProgramComputer and the description of OpenAI Codex assistance match the manuscript byline and disclosure.

## Reproduce the comparison

Use Python 3, curl and network access. Run this command in a shell. It reads public endpoints in memory and prints the archive hash, the seven filenames and the five mathlib imports.

```sh
python3 - <<'PY'
import hashlib, io, json, re, subprocess, zipfile

def get(url):
    return subprocess.check_output(["curl", "-fsSL", url])

repo = "ProgramComputer/open-math-research"
rev = "1506e9f2719263a8a0f5e48a454f8ae9e50c057c"
base = f"https://raw.githubusercontent.com/{repo}/{rev}/"
topic = "topics/rmab-horizon/"
api = f"https://api.github.com/repos/{repo}/contents/{topic}lean?ref={rev}"
record = json.loads(get("https://zenodo.org/api/records/25733458"))
assert record["doi"] == "10.5281/zenodo.25733458"
item, = record["files"]
data = get(item["links"]["self"])
assert len(data) == item["size"] == 10433
assert "md5:" + hashlib.md5(data).hexdigest() == item["checksum"]
print(hashlib.sha256(data).hexdigest())
z = zipfile.ZipFile(io.BytesIO(data))
assert z.testzip() is None and z.comment == get(base + "LICENSE")
files = sorted(f["name"] for f in json.loads(get(api)) if f["name"].endswith(".lean"))
assert sorted(z.namelist()) == files
for name in files:
    assert z.read(name) == get(base + topic + "lean/" + name)
todo, seen, external = ["BResolution"], set(), set()
while todo:
    name = todo.pop()
    if name.startswith("Mathlib."):
        external.add(name)
    elif name not in seen:
        seen.add(name)
        todo.extend(re.findall(r"^import (\S+)$", z.read(name + ".lean").decode(), re.M))
assert sorted(name + ".lean" for name in seen) == files
print(files, sorted(external))
desc = record["metadata"]["description"]
for url in re.findall(r'href="([^"]+)"', desc):
    get(url)
assert "## Clean build and kernel replay" in get(base + topic + "verification.md").decode()
env = get(base + "shared/lean/release-4.37.1/environment.sh").decode()
export = json.loads(get(base + topic + "export.json"))
assert export["checked_type"] == "Bandit.resolution : Bandit.Counterexample"
ml = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
for pin in (rev, ml, export["meta"]["lean"]["githash"]):
    assert pin in desc and (pin == rev or pin in env)
mathlib = f"https://raw.githubusercontent.com/leanprover-community/mathlib4/{ml}/"
assert get(mathlib + "lean-toolchain").strip() == b"leanprover/lean4:v4.37.1"
assert json.loads(get(mathlib + "lake-manifest.json"))["packages"]
PY
```
