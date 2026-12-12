"""Check the excluded single-center links by building their literal witnesses."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import subprocess
import sys
from catalogue import GROUP, MISSING


def singletons(high, retained, work, compiler):
    sys.path.insert(0, str(high))
    from exterior_sites import site_domain
    sys.path.insert(0, str(high / 'adaptive-missing-paw/review'))
    import geometry
    from site_domain import decompose
    geometry.SHAPES['k23'] = tuple(sorted(MISSING))
    domain = set(site_domain(MISSING, GROUP))
    keep = set(retained)
    assert len(keep) == len(retained) == 35392 and keep <= domain and len(domain) == 73032
    omitted = sorted(domain - keep)
    checker = work / 'review-singletons'
    subprocess.run([compiler, '-std=c++20', '-O3', str(high / 'missing-fork/review/singletons.cpp'),
                    '-o', str(checker)], check=True)
    found = Counter()
    for start in range(0, len(omitted), 1000):
        cases = [geometry.full_link('k23', r[0], r[1:]) for r in omitted[start:start + 1000]]
        data = ''.join(code + '\n' for *_, code in cases)
        result = subprocess.run([str(checker)], input=data, capture_output=True, text=True, check=True)
        lines = result.stdout.splitlines()
        assert len(lines) == len(cases)
        for (n, link, order, expected), row in zip(cases, lines):
            code, tag, r, m, q = row.split()
            assert code == expected and tag == 'S'
            r, m, q = map(int, (r, m, q))
            assert min(r, m, q) >= 0 and (r | m) < (1 << len(order)) and q < (1 << n)
            bases = frozenset(e for j, e in enumerate(order) if r >> j & 1)
            match = {e for j, e in enumerate(order) if m >> j & 1}
            packed = decompose(bases)
            assert packed is not None and not bases & match
            assert len({v for edge in match for v in edge}) == 2 * len(match)
            selected = bases | match | {(a, n) for a in range(n) if q >> a & 1}
            triangles = list(packed) + [(a, b, n) for a, b in match]
            assert len(selected) <= 2 * len(triangles)
            used = set()
            for t in triangles:
                edges = set(combinations(sorted(t), 2))
                assert all((b == n or (a, b) in link) for a, b in edges) and used.isdisjoint(edges)
                used.update(edges)
            assert all((a, b) in selected or b == n for a, b in used)
            assert all(selected.intersection({(a, b), (a, n), (b, n)}) for a, b in link)
            found[len(packed)] += 1
    return dict(canonical=len(domain), retained=len(keep), eliminated=len(omitted), link_packing_sizes=dict(found))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('high', type=Path)
    ap.add_argument('sites', type=Path)
    ap.add_argument('work', type=Path)
    ap.add_argument('--cxx', default='c++')
    args = ap.parse_args()
    if not __debug__:
        ap.error('enable assertions')
    import json
    result = singletons(args.high, [tuple(map(int, l.split())) for l in args.sites.open()], args.work, args.cxx)
    print(json.dumps(result, sort_keys=True))
