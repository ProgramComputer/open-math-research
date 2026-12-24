"""Check the eight-vertex obstruction to the specified hinge payments."""
from collections import Counter
from itertools import combinations

def edges(t):
    return {''.join(sorted(e)) for e in combinations(t, 2)}

def union(parts):
    return set().union(*(edges(t) for t in parts))

packed = ['vzt','szd','xva','xsb']
pages = ['xzt','xzd','sva','vsb']
vertices = sorted(set(''.join(packed)))
blue = union(packed)
assert len(blue) == 3*len(packed)
G = blue | union(pages)
triangles = [''.join(t) for t in combinations(vertices,3) if edges(t) <= G]
sizes = [sum(len(union(S)) == 3*n for S in combinations(triangles,n)) for n in range(6)]
assert sizes == [1,16,70,100,38,0]
assert {t for t in triangles if len(edges(t)&blue)==1} == {''.join(sorted(t)) for t in pages}
bases = {''.join(sorted(t[1:])) for t in packed}
hinges = Counter(''.join(sorted((t[0],p[0]))) for t,p in zip(packed,pages))
assert hinges == {'vx':2,'sx':2} and set(hinges) <= blue-bases
assert 'ab' not in G
missed = [t for t in triangles if not (edges(t) & (bases | set(hinges)))]
assert missed == ['svz']
assert 'vz' in blue-bases
print('Packing counts for sizes 0 to 5', sizes)
print('Chosen hinges',hinges,'miss',missed)
