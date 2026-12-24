"""Ranks over F_2 for inclusions of edge-deleted matching complexes."""
from itertools import combinations
from math import comb

edges = [e for e in combinations(range(13), 2) if (e[1]-e[0]) % 13 in {1, 5, 8, 12}]
assert len(edges) == 26
faces = [[()]]
for k in range(5):
    faces.append([m + (i,) for m in faces[k]
                  for i in range(m[-1]+1 if m else 0, len(edges))
                  if all(set(edges[i]).isdisjoint(edges[j]) for j in m)])
print("face counts", list(map(len, faces)))


def boundary(k):
    """One vector per k-matching. Coordinates are (k-1)-matchings."""
    ix = {face:i for i, face in enumerate(faces[k-1])}
    return [sum(1 << ix[f[:j]+f[j+1:]] for j in range(k)) for f in faces[k]]


def reduce_vector(a, rows):
    while a:
        p = a.bit_length()-1
        if p not in rows:
            break
        a ^= rows[p]
    return a


def basis(vectors):
    rows = {}
    for x in vectors:
        a = reduce_vector(x, rows)
        if a:
            rows[a.bit_length()-1] = a
    return rows


def set_bits(v):
    while v:
        yield (v & -v).bit_length()-1
        v &= v-1


d4, d5 = boundary(4), boundary(5)
coboundaries = [0]*len(faces[3])
for i, v in enumerate(d4):
    for j in set_bits(v):
        coboundaries[j] |= 1 << i
pivots = basis(d5)
trivial = basis(coboundaries)
assert len(trivial) == len(basis(d4)) == 844
assert len(pivots) == 1261
assert len(faces[4]) - len(trivial) - len(pivots) == 1
print("boundary ranks", len(trivial), len(pivots))


def generator():
    # Solve the equations dual to d5 by setting a single free coordinate.
    for i in range(len(faces[4])):
        if i in pivots:
            continue
        a = 1 << i
        for j in sorted(pivots):
            if (a & pivots[j]).bit_count() % 2:
                a |= 1 << j
        if reduce_vector(a, trivial):
            return a
    raise AssertionError("No nontrivial cohomology class")


alpha = generator()
assert all((alpha & v).bit_count() % 2 == 0 for v in d5)
assert reduce_vector(alpha, trivial)
avoids = [sum(1 << i for i,m in enumerate(faces[4]) if j not in m)
          for j in range(len(edges))]


def survives(deletion):
    keep = (1 << len(faces[4]))-1
    for j in deletion:
        keep &= avoids[j]
    # Rows for absent triples restrict to zero, so we can retain all rows.
    return bool(reduce_vector(alpha & keep, basis(a & keep for a in coboundaries)))


group = []
for s in (1, 5, 8, 12):
    for t in range(13):
        perm = [edges.index(tuple(sorted((s*x+t) % 13 for x in e))) for e in edges]
        assert sorted(perm) == list(range(26))
        group.append(perm)
seen = set()
count = 0
for deletion in combinations(range(26), 5):
    if deletion in seen:
        continue
    orbit = {tuple(sorted(g[i] for i in deletion)) for g in group}
    assert deletion in orbit and seen.isdisjoint(orbit)
    seen.update(orbit)
    count += 1
    assert survives(deletion)
assert count == 1298 and len(seen) == comb(26,5) == 65780
print("five deletions", len(seen), "orbits", count)
cut = [(1,2),(2,3),(2,7),(5,10),(9,10),(10,11)]
remaining = set(edges) - set(cut)
assert {e for e in remaining if {2,10}.intersection(e)} == {(2,10)}
assert not survives([edges.index(e) for e in cut])
def independent(k):
    return any(remaining.isdisjoint(combinations(U,2))
               for U in combinations(range(13),k))
assert independent(5) and not independent(6)
print("six deletions can kill the class at cover number eight")
