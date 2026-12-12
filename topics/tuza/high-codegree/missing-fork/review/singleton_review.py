"""Exhaust fork sites by contact multisets and expand singleton witnesses."""
from collections import Counter
from itertools import combinations
import subprocess
import sys


def check_domain(paw_review, retained, checker):
    sys.path.insert(0, str(paw_review))
    import geometry
    import site_domain

    geometry.SHAPES['fork'] = ((0, 1), (0, 2), (0, 3), (3, 4))
    domain, counts = geometry.column_domain('fork')
    kept = set(retained)
    assert len(kept) == len(retained) == 82242 and kept <= set(domain)
    omitted = [site for site in domain if site not in kept]
    assert len(omitted) == 149359
    found = Counter()
    step = 1000
    for start in range(0, len(omitted), step):
        cases = [geometry.full_link('fork', graph, parents)
                 for graph, *parents in omitted[start:start + step]]
        codes = ''.join(code + '\n' for *_, code in cases)
        result = subprocess.run([str(checker)], input=codes, capture_output=True,
                                text=True, check=True)
        lines = result.stdout.splitlines()
        assert len(lines) == len(cases)
        for (n, link, ordered, code), line in zip(cases, lines):
            echo, word, *masks = line.split()
            assert word == 'S' and echo == code
            r, m, q = map(int, masks)
            assert min(r, m, q) >= 0 and (r | m) < (1 << len(ordered)) and q < (1 << n)
            bases = frozenset(e for j, e in enumerate(ordered) if r >> j & 1)
            matching = {e for j, e in enumerate(ordered) if m >> j & 1}
            triangles = site_domain.decompose(bases)
            assert triangles is not None and bases.isdisjoint(matching)
            assert len({v for e in matching for v in e}) == 2 * len(matching)
            selected = bases | matching | {(a, n) for a in range(n) if q >> a & 1}
            packing = list(triangles) + [(a, b, n) for a, b in matching]
            assert len(selected) <= 2 * len(packing)
            used = set()
            for triangle in packing:
                boundary = set(combinations(triangle, 2))
                assert used.isdisjoint(boundary)
                used.update(boundary)
            assert all((a, b) in selected or b == n for a, b in used)
            assert all(selected.intersection({(a, b), (a, n), (b, n)}) for a, b in link)
            found[len(triangles)] += 1
    return dict(counts, interior_triangle_counts=dict(sorted(found.items())))
