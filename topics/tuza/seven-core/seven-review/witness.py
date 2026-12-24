"""Verify the two explicit graphs and all matching normal forms in the review."""
from itertools import combinations, permutations


def possible(vertices, size):
    if not size:
        yield set()
        return
    if len(vertices) < 2 * size:
        return
    i = min(vertices)
    yield from possible(vertices - {i}, size)
    for j in vertices - {i}:
        for rest in possible(vertices - {i, j}, size - 1):
            yield rest | {(i, j)}


def test(n, residual, packed, normal_forms):
    vertices = set(range(n))
    graph = {tuple(map(int, edge)) for edge in residual.split()}
    assert not any(set(combinations(t, 2)) <= graph for t in combinations(sorted(vertices), 3))
    assert not any(not set(combinations(t, 2)) & graph for t in combinations(sorted(vertices), 4))
    assert not set(combinations(range(3), 2)) & graph
    for t in combinations(sorted(vertices), 3):
        if not set(combinations(t, 2)) & graph:
            if n == 6:
                assert {0, 2} <= set(t)
            else:
                assert {0, 2} & set(t)
    forms = [{tuple(map(int, edge)) for edge in form.split()} for form in normal_forms]
    assert all(not form & graph for form in forms)
    choices = vertices - {0} if packed else vertices
    perms = [(0, 1, 2)] if packed else permutations(range(3))
    relabel = [a + b for a in perms for b in permutations(range(3, n))]
    expected = list(possible(choices, len(choices) // 2))
    for edges in expected:
        assert any({tuple(sorted((p[x], p[y]))) for x, y in edges} in forms for p in relabel)
    print(n, 'central' if packed else 'no central', len(expected))


left = '03 23 14 34 05 15 25'
right = '03 24 34 05 15 45 16 36'
test(6, left, True, ['12 35', '13 45', '24 35', '13 24'])
test(7, right, True, ['12 35 46', '14 26 35'])
test(7, right, False, ['12 35 46', '02 14 35', '14 26 35', '04 13 25'])
print('PASS')
