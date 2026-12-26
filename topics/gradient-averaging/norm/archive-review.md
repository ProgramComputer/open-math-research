# Public archive review for the three-step gradient-norm disproof

**Pass, 26 December 2026.** Independent agent-assisted review of [version 1.0](https://doi.org/10.5281/zenodo.25660411) against [commit 143eee23b37d6d41065fdfd8668ed481846df9d8](https://github.com/ProgramComputer/open-math-research/commit/143eee23b37d6d41065fdfd8668ed481846df9d8). I checked the public files, attribution, theorem scope and verification evidence. I did not rerun Lean or the kernel replays.

## Record and sources

The DOI resolved to [record 25660411](https://zenodo.org/records/25660411). The [badge](https://zenodo.org/badge/DOI/10.5281/zenodo.25660411.svg) displays this version DOI. DataCite reports reciprocal links between the [version](https://api.datacite.org/dois/10.5281/zenodo.25660411) and [concept](https://api.datacite.org/dois/10.5281/zenodo.25660410). The [public metadata](https://zenodo.org/api/records/25660411) identifies open software under the ISC license. Zenodo credits ProgramComputer and discloses OpenAI Codex assistance, consistent with the [manuscript](paper.tex) and review records. All four commit-pinned links returned HTTP 200. I checked the build anchor in the rendered verification record.

The sole [ZIP](https://zenodo.org/records/25660411/files/gradient-averaging-norm-Lean.zip?download=1) matched the API download, the published size of 27,311 bytes and MD5 `22ca5ccfeaf757100dbb767ce6fd273e`. Its SHA-256 was `aaccab793ec8579eec0a62ca74615d0fb62ca33efce128719af4afea9a5452f8`. Every CRC passed. The archive comment matches the repository license. The 21 regular files total 59,992 bytes and match both Git objects and public raw sources byte for byte. Following imports from `NResolution` gives exactly the 15 norm modules and six shared modules in the ZIP. All nine external imports exist at the pinned mathlib revision.

## Theorem and verification evidence

I compared [the question](lean/NQuestion.lean) with §§2 and 15 of [Anonymous, version 0.1.0-candidate](https://doi.org/10.5281/zenodo.25459872), Table 2 and Conjecture 1. The gradient-norm score fixes the weights before taking the supremum over positive finite dimensions and instances. [`Stationarity.resolution`](lean/NResolution.lean) proves [`Stationarity.Disproof`](lean/NTarget.lean). At unit smoothness and radius, the [steps](lean/NData.lean) 14/9, 11/6 and 978/719 give a worst-case squared gradient norm at the last iterate above the Huber benchmark. Every other fixed convex combination has a strictly higher worst-case score. Fixed-dimension and longer-schedule extensions remain paper results.

The metadata matches [the environment](../../../shared/lean/release-4.37.1/environment.sh) for Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [public job](https://github.com/ProgramComputer/open-math-research/actions/runs/51966424057/job/160671105466) passed the [driver](lean/verify.sh) with Lean, Nanoda and Lean4Lean, then matched the [separate statement prefix](statement.txt) and [export summary](export.json). The summary gives the exact theorem type, 11,204 reachable declarations and only `Classical.choice`, `Quot.sound` and `propext`.

## Reproduce the archive comparison

Use Git, curl, Python 3.10 or newer with assertions enabled and a checkout containing the commit. Run at the repository root with network access. Expect `PASS 21 59992`.

~~~sh
python3 -B - <<'PY'
import hashlib, io, re, stat, subprocess, zipfile
rev = '143eee23b37d6d41065fdfd8668ed481846df9d8'
url = 'https://zenodo.org/api/records/25660411/files/gradient-averaging-norm-Lean.zip/content'
data = subprocess.check_output(['curl', '-qfsSL', '--retry', '3', url])
assert hashlib.sha256(data).hexdigest() == 'aaccab793ec8579eec0a62ca74615d0fb62ca33efce128719af4afea9a5452f8'
def read(path):
    return subprocess.check_output(['git', 'show', rev + ':' + path])
z = zipfile.ZipFile(io.BytesIO(data))
assert z.testzip() is None and z.comment == read('LICENSE')
assert all(stat.S_ISREG(i.external_attr >> 16) for i in z.infolist())
todo, files = ['NResolution'], set()
while todo:
    name = todo.pop() + '.lean'
    if name in files:
        continue
    files.add(name)
    folder = 'lean/' if name.startswith('G') else 'norm/lean/'
    src = read('topics/gradient-averaging/' + folder + name)
    assert z.read(name) == src
    for mod in re.findall(r'^import +(\S+)$', src.decode(), re.M):
        if not mod.startswith('Mathlib.'):
            todo.append(mod)
assert sorted(z.namelist()) == sorted(files)
print('PASS', len(files), sum(i.file_size for i in z.infolist()))
PY
~~~
