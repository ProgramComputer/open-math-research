"""Check every fixed-core template directly in the seven-vertex graph."""
from functools import cache
import gzip
from itertools import combinations
from third_star import core, edges


def check(path):
    ordered = sorted(core)
    index = {edge: 1 << i for i, edge in enumerate(ordered)}
    triangles = [sum(index[edge] for edge in edges(t)) for t in combinations(range(7), 3)
                 if edges(t) <= core]

    @cache
    def decomposition(mask):
        if not mask:
            return ()
        first = mask & -mask
        for triangle in triangles:
            if triangle & first and triangle & mask == triangle:
                partial = decomposition(mask ^ triangle)
                if partial is not None:
                    return partial + (triangle,)
        return None

    count = 0
    rim = sum(bit for edge, bit in index.items() if min(edge) > 1)
    with gzip.open(path, 'rt') as records:
        for line in records:
            cost, selected, spent, *roles = map(int, line.split())
            assert 0 <= selected < 1 << len(ordered) and 0 <= spent < 1 << len(ordered)
            packing = decomposition(spent)
            assert packing is not None and all(t & selected for t in triangles)
            assert not spent & rim & ~selected
            assert cost == selected.bit_count() - 2 * len(packing)
            assert len(roles) == 2
            for center, role in enumerate(roles):
                free = sum(1 << (tip - 2) for tip in range(2, 7)
                           if not spent & index[center, tip])
                unselected = sum(1 << (tip - 2) for tip in range(2, 7)
                                 if not selected & index[center, tip])
                assert role == 32 * free + unselected
            count += 1
    assert count == 40372
    return count
