"""Check stored core templates directly against the seven-vertex graph."""
from functools import lru_cache
from itertools import combinations
import gzip

ABSENT = {(2, 3), (2, 4), (2, 5), (5, 6)}


def check_templates(path, output, absent=ABSENT):
    ordered = [e for e in combinations(range(7), 2) if e not in absent]
    masks = {e: 1 << i for i, e in enumerate(ordered)}
    triangles = []
    for t in combinations(range(7), 3):
        edges = list(combinations(t, 2))
        if all(e in masks for e in edges):
            triangles.append(sum(masks[e] for e in edges))

    @lru_cache(None)
    def packing(mask):
        if mask == 0:
            return True
        first = mask & -mask
        return any(t & first and t & mask == t and packing(mask ^ t) for t in triangles)

    rims = sum(m for (a, b), m in masks.items() if a >= 2)
    count = 0
    with gzip.open(path, 'rt') as records, output.open('w') as out:
        for line in records:
            cost, selected, spent, left, right = map(int, line.split())
            if not (0 <= selected < 1 << len(ordered) and 0 <= spent < 1 << len(ordered)):
                raise ValueError('core edge mask out of range')
            if not all(t & selected for t in triangles) or not packing(spent) or spent & rims & ~selected:
                raise ValueError('invalid core cover or packing')
            if cost != selected.bit_count() - 2 * (spent.bit_count() // 3):
                raise ValueError('core budget mismatch')
            for i, boundary in enumerate((left, right)):
                available = sum(1 << b for b in range(5) if not spent & masks[i, b + 2])
                required = sum(1 << b for b in range(5) if not selected & masks[i, b + 2])
                if boundary != 32 * available + required:
                    raise ValueError('wrong boundary condition')
            out.write(f'{cost} {left} {right}\n')
            count += 1
    return count
