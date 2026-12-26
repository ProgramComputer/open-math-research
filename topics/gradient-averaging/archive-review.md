# Public archive review for the three-step objective-gap disproof

**Pass, 26 December 2026.** Independent agent-assisted audit of the published [version DOI 10.5281/zenodo.25659842](https://doi.org/10.5281/zenodo.25659842) against [commit d013e68095ee8cce71697b39b3baa8bef1141c58](https://github.com/ProgramComputer/open-math-research/commit/d013e68095ee8cce71697b39b3baa8bef1141c58). I used public HTTP requests and read-only Git object queries. This checks the archive, its attribution, and the exact statement against the verified sources. I did not repeat the Lean build or kernel replays.

## Published record and files

The DOI resolved to [Zenodo record 25659842](https://zenodo.org/records/25659842). [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25659842) lists it as findable and relates it to the distinct concept DOI `10.5281/zenodo.25659841`. The [public records API](https://zenodo.org/api/records/25659842) reports published, open software, version 1.0, issued 26 December 2026. The title identifies the three-step worst-case gap and the Lean sources. The sole creator is ProgramComputer. The description credits OpenAI Codex assistance with research, writing, formalization and independent agent-assisted reviews, consistent with the [manuscript byline and credits](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/paper.tex#L279-L280). The ISC license matches the repository.

I followed all four commit-pinned GitHub links in the description. The [build instructions](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/verification.md#clean-build-and-kernel-replay), [verification record](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/verification.md), [theorem and written proof index](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/README.md) and [blind review](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/blind-review.md) returned HTTP 200. The build anchor is present. All three linked documents also matched the public raw files byte for byte. The description links to the README for the paper, and that README links to the manuscript.

The [ZIP](https://zenodo.org/records/25659842/files/gradient-averaging-Lean.zip?download=1) is the only published file. The download link and the API content link yielded the same SHA-256. Zenodo’s MD5 matched. The ZIP contains exactly 16 distinct regular files totaling 38,813 uncompressed bytes. I checked the CRC of every member and compared every byte against both Git objects and public commit-pinned GitHub raw files. The ZIP comment is byte-identical to the repository LICENSE. No extra member, directory, symbolic link, per-member comment or extra field occurs. The only file excluded from the source directory is the [build driver](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/lean/verify.sh), as expected for a proof-only deposit.

| Item | Value |
| --- | --- |
| ZIP size | 18,860 bytes |
| ZIP MD5 | `55706a880196049c7807d51e5dda25a0` |
| ZIP SHA-256 | `115aad66156b1cda906032c3b48cc4dd519cad76374269db4cc0d8cbe4c7c0be` |
| Git tree for the Lean directory including the driver | `cf38931f932bb64d391c56e3647832d5034aa561` |
| Independent GQuestion.lean SHA-256 | `ddc269cb351dfed0730b0f737acfe1929220d98204e37c241b72e3ae3e4e8da1` |
| GTarget.lean SHA-256 | `3baad0c938410e98288c10c72d7dac6fb53ac87b0ad363913a5ada1be61c82d8` |
| GResolution.lean SHA-256 | `873c472ff03b689d8c26e7e49157144dd448c590f6ac82999fbc443b200b0a3c` |

## Scope and dependency check

I read the archived [independent statement](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/lean/GQuestion.lean) against §§2 and 15 of Anonymous, [version 0.1.0-candidate](https://doi.org/10.5281/zenodo.25459872), dated 20 December 2026. I used `paper/averaging.tex` in the [source ZIP](https://zenodo.org/records/25459872/files/gradient-descent-averaging-two-steps-0.1.0-candidate.zip?download=1), whose MD5 `34ec70f72e2f84556cb557355de31d29` matched its public record. The independent conjecture uses the exact strict comparison for the objective gap. It quantifies over positive lengths, positive smoothness and radius, and arbitrary positive schedules. For each fixed simplex vector it takes the supremum of gaps normalized by $2/(LR^2)$ across all positive finite dimensions and admissible instances. The infimum over weights is outside this supremum. The benchmark is $1/(1+2\sum_i h_i)$. Global supporting tangents and the Lipschitz condition give the stated smooth convex model, as explained in the verification record.

[The target](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/lean/GTarget.lean) is exactly `¬ Average.Conjecture`. [Average.resolution](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/lean/GResolution.lean) has type `Average.Disproof` and specializes to three steps with $L=R=1$. The [step definition](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/lean/GUpper.lean) gives $(14/9,24/11,12/11)$. The separation theorem gives a positive penalty for any positive weight on earlier points. The metadata correctly distinguishes the converse in [Luner and Grimmer, §3.2.1, p. 12](https://arxiv.org/pdf/2402.12493v4#page=12) from the displayed conjecture’s stricter benchmark comparison. It limits formal scope to the dimension-free objective gap. The gradient norm and the paper’s longer-schedule and fixed-dimension statements are outside this archive claim.

The local dependency closure of GTarget consists of GBase, GQuestion and GTarget. GResolution reaches all 16 files. Each of the nine distinct external imports names a Mathlib module present at the recorded revision. No shared repository proof module is omitted. The metadata agrees with Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36` and mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The [statement prefix record](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/statement.txt) and [joint export record](https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/export.json) describe separate export artifacts. Their hashes are distinct from source and ZIP hashes. The build driver exports the specification first, then checks its prefix, the exact theorem type, the three standard axioms and the kernel replays.

## Reproduction

Use a Git checkout containing the verified commit, Python 3.10 or newer with assertions enabled, curl 7.71 or newer, and network access. Run at the repository root. The script prints each file’s SHA-256 and direct imports, then `PASS 16 9 38813`. Some public Zenodo requests initially timed out or returned HTTP 504. Retrying them succeeded.

~~~sh
python3 -B - <<'PY'
import concurrent.futures, hashlib, io, json, re, stat, subprocess, zipfile

rev = 'd013e68095ee8cce71697b39b3baa8bef1141c58'
topic = 'topics/gradient-averaging/'
doi = '10.5281/zenodo.25659842'
mathlib = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
raw = 'https://raw.githubusercontent.com/ProgramComputer/open-math-research/' + rev + '/'
blob = 'https://github.com/ProgramComputer/open-math-research/blob/' + rev + '/' + topic
def git(*args):
    return subprocess.check_output(['git', *args])
def read(path):
    return git('show', rev + ':' + path)
def get(url):
    return subprocess.check_output(['curl', '-qfsSL', '--max-time', '25',
                                    '--retry', '3', '--retry-all-errors', url])

z = json.loads(get('https://zenodo.org/api/records/25659842'))
dc = json.loads(get('https://api.datacite.org/dois/' + doi))['data']['attributes']
md = z['metadata']
assert z['status'] == 'published' and md['access_right'] == 'open'
assert z['doi'] == md['doi'] == dc['doi'] == doi and dc['state'] == 'findable'
assert z['conceptdoi'] == '10.5281/zenodo.25659841'
assert any(t['relationType'] == 'IsVersionOf' and t['relatedIdentifier'] == z['conceptdoi']
           for t in dc['relatedIdentifiers'])
assert md['title'] == dc['titles'][0]['title']
assert md['version'] == dc['version'] == '1.0' and md['publication_date'] == '2026-12-26'
assert [a['name'] for a in md['creators']] == [a['name'] for a in dc['creators']] == ['ProgramComputer']
assert md['resource_type']['type'] == 'software' and md['license']['id'] == 'isc-license'
for s in (rev, mathlib, '6be762c4573d467cf3159beda61a8e74cc269a36', 'Lean 4.37.1',
          'Average.resolution proves Average.Disproof', 'OpenAI Codex'):
    assert s in md['description']
for p in ['README.md', 'blind-review.md', 'verification.md',
          'verification.md#clean-build-and-kernel-replay']:
    assert 'href="' + blob + p + '"' in md['description']
assert b'## Clean build and kernel replay' in read(topic + 'verification.md')
assert b'\\author{ProgramComputer}' in read(topic + 'paper.tex')

item, = z['files']
assert item['key'] == 'gradient-averaging-Lean.zip'
data = get(item['links']['self'])
assert len(data) == item['size'] == 18860
assert 'md5:' + hashlib.md5(data).hexdigest() == item['checksum']
assert hashlib.sha256(data).hexdigest() == '115aad66156b1cda906032c3b48cc4dd519cad76374269db4cc0d8cbe4c7c0be'
arc = zipfile.ZipFile(io.BytesIO(data))
assert arc.testzip() is None and arc.comment == read('LICENSE')
assert all(stat.S_ISREG(i.external_attr >> 16) and not i.extra and not i.comment
           for i in arc.infolist())
paths = git('ls-tree', '-r', '--name-only', rev + ':' + topic + 'lean').decode().splitlines()
names = sorted(p for p in paths if p.endswith('.lean'))
assert len(names) == 16 and sorted(arc.namelist()) == names
assert set(paths) - set(names) == {'verify.sh'}
mods = {}
ext = set()
for name in names:
    src = arc.read(name)
    assert src == read(topic + 'lean/' + name)
    imports = re.findall(r'^import +(\S+)$', src.decode(), re.M)
    mods[name[:-5]] = {m for m in imports if not m.startswith('Mathlib.')}
    ext.update(m for m in imports if m.startswith('Mathlib.'))
    print(hashlib.sha256(src).hexdigest(), name, *imports)
def reach(start):
    seen = set()
    todo = [start]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(mods[x])
    return seen
assert reach('GTarget') == {'GBase','GQuestion','GTarget'}
assert reach('GResolution') == set(mods)
assert 'def Average.Disproof : Prop := ¬ Average.Conjecture' in arc.read('GTarget.lean').decode()
assert b'theorem resolution : Disproof := by' in arc.read('GResolution.lean')
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    files = ['lean/' + p for p in names] + ['README.md','verification.md','blind-review.md']
    for path, source in zip(files, pool.map(get, [raw + topic + p for p in files])):
        assert source == read(topic + path)
    urls = ['https://raw.githubusercontent.com/leanprover-community/mathlib4/' + mathlib +
            '/' + m.replace('.', '/') + '.lean' for m in ext]
    assert all(pool.map(get, urls))
print('PASS', len(names), len(ext), sum(i.file_size for i in arc.infolist()))
PY
~~~

For the DOI and rendered-page checks, run the following from the same shell. Expect HTTP 200 on the final target for each link.

~~~sh
root=https://github.com/ProgramComputer/open-math-research/blob/d013e68095ee8cce71697b39b3baa8bef1141c58/topics/gradient-averaging/
for link in https://doi.org/10.5281/zenodo.25659842 \
            https://doi.org/10.5281/zenodo.25459872 \
            "${root}README.md" \
            "${root}blind-review.md" \
            "${root}verification.md" \
            "${root}verification.md#clean-build-and-kernel-replay"
do
  curl -qfsSL --max-time 25 --retry 3 --retry-all-errors \
    -o /dev/null -w '%{http_code} %{url_effective}\n' "$link"
done
~~~
