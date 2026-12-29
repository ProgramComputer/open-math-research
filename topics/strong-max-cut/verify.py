"""Exact finite checks for the three-color game. See proof.md for the reductions."""
from itertools import combinations, permutations

groups = dict(A=20, B=6, C=20, D=4, E=5, X=400, Y=400, Z=400)
parts = {k: [(k, i) for i in range(n)] for k, n in groups.items()}
core = [v for g in 'ABCDE' for v in parts[g]]
anchors = [v for g in 'XYZ' for v in parts[g]]
vertices = core + anchors
adj = {v: set() for v in vertices}


def edge(v, w):
    assert v != w and v not in adj[w] and w not in adj[v]
    adj[v].add(w)
    adj[w].add(v)


for g, h in ['XY', 'XZ', 'YZ', 'AC', 'AB', 'BC', 'AE', 'BE', 'AD', 'DE']:
    for v in parts[g]:
        for w in parts[h]:
            edge(v, w)
for c in parts['C']:
    edge(c, ('E', c[1] % 5))
for b in parts['B']:
    for d in parts['D']:
        if b[1] % 2 == d[1] % 2:
            edge(b, d)
for v in core:
    for w in parts['Z'][:dict(A=50, B=19, C=50, D=1, E=50)[v[0]]]:
        edge(v, w)

assert len(core) == 55 and len(vertices) == 1255
core_set = set(core)
for v in anchors:
    ext = len(adj[v] & core_set)
    assert len(adj[v]) - ext == 800
    assert ext <= (55 if v[0] == 'Z' else 0)
assert 400 > 200 and 400 - 2*55 > (400 + 2*55)//2
for v in core:
    g = v[0]
    counts = {k:len(adj[v].intersection(group)) for k, group in parts.items()}
    assert counts['Z'] == dict(A=50, B=19, C=50, D=1, E=50)[g]
    assert counts['X'] == counts['Y'] == counts[g] == 0
    deg = len(adj[v] & core_set)
    if g in 'ACE':
        assert deg == dict(A=35, C=27, E=34)[g] < counts['Z']
    if g in 'AC':
        other = 'A' if g == 'C' else 'C'
        assert counts[other] == 20 > deg - 20
    if g == 'E':
        assert counts['A'] > deg - counts['A'] == 14
    if g == 'D':
        assert counts['Z'] + counts['B'] < min(counts['A'], counts['E'])
    if g == 'B':
        assert counts['A'] < min(counts['Z']+counts['D'],counts['C']+counts['E'])

for v,w in combinations(parts['A'], 2):
    assert adj[v] == adj[w]
for v,w in combinations(parts['C'], 2):
    assert len(adj[v] ^ adj[w]) <= 2
assert groups['A']//2 >= 3 > 2


def conflicts(v, coloring):
    return sum(coloring[w[0]] == coloring[v[0]] for w in adj[v])


for red, green, blue in permutations(range(3)):
    for x, y in ((red, green), (green, red)):
        start = dict(X=x,Y=y,Z=blue,A=red,B=red,C=green,D=blue,E=green)
        after = dict(start, A=green, B=blue, C=red, D=red)
        movers = [v for v in vertices if start[v[0]] != after[v[0]]]
        assert len(movers) == 50
        for v in movers:
            old, new = conflicts(v,start), conflicts(v,after)
            assert (old,new) == dict(A=(6,5), B=(20,19), C=(1,0), D=(1,0))[v[0]]
            assert old-new == 1
print(len(adj), 'vertices and', sum(map(len,adj.values()))//2, 'edges')
print('Anchor, split and forced-color bounds passed.')
print('Each of 50 movers strictly gains one under every color renaming.')
