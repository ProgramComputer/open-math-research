"""Exact finite cyclic example, using translation symmetry. Python 3.10+."""

from collections import Counter
from itertools import combinations, product

P = 8191
D = [0, 1, 4944, 3289, 221, 7326, 5564, 6123, 203, 771, 2399, 1381, 6825, 7762, 6439, 500]
C = [1, 2, -3]
I = range(16)
R = range(3)
L = {j: {k for k in I if (j ^ k).bit_count() in (1, 4)} for j in I}
A = {j: j ^ 1 for j in I}
missing = [L[0], L[1], L[0]]


def check_labels():
    assert len(D) == len(set(D)) == 16
    assert all(len(L[j]) == 5 and A[j] in L[j] for j in I)
    assert all(L[j].isdisjoint(L[k]) for j in I for k in L[j])
    assert not missing[0] & missing[1]
    assert all(any(k in L[j] for j, k in combinations(S, 2)) for S in combinations(I, 6))
    # A block with label j and initial point x uses x + h D[j] at h=0,1,3.
    # Sharing two points forces the same block.
    assert all((h * (D[j] - D[k])) % P for h in (1, 2, 3) for j,k in combinations(I, 2))
    # A six-cycle would give a triangle across distinct blocks.
    assert all(
        i == j == k or (D[i] + 2 * D[j] - 3 * D[k]) % P
        for i, j, k in product(I, repeat=3)
    )


def shift(x, d):
    r, u, a, b = x
    return (r, (u + d) % P, a, b)


def check(t):
    T = range(t)
    # Make the entire graph modulo translation of the point coordinate.
    # Vertices are (type, residue, first clone coordinate, second clone coordinate).
    reps = [(r, 0, a, b) for r, a, b in product(R, T, T)]
    nbr = {x: {} for x in reps}

    def edge(x, y, description):
        for u, v in ((x, y), (y, x)):
            u0, v0 = shift(u, -u[1]), shift(v, -u[1])
            assert v0 not in nbr[u0] and u0 != v0
            nbr[u0][v0] = description

    for r in R:
        for j in I:
            for a, b, c in product(T, repeat=3):
                edge((r, 0, a, b), ((r + 1) % 3, (C[r] * D[j]) % P, b, c), ('old', r, j))
            for k in L[j]:
                if j < k:
                    for b, c, f in product(T, repeat=3):
                        edge(((r + 1) % 3, (C[r] * D[j]) % P, b, c),
                             ((r + 1) % 3, (C[r] * D[k]) % P, b, f), ('new', r, j, k))

    def desc(x, y):
        return nbr[shift(x, -x[1])].get(shift(y, -x[1]))

    def incident(x):
        return [shift(y, x[1]) for y in nbr[shift(x, -x[1])]]

    def classify(x, y, z):
        vertices = [x, y, z]
        descriptions = [desc(u, v) for u, v in combinations(vertices, 2)]
        old = [d for d in descriptions if d[0] == 'old']
        new = [d for d in descriptions if d[0] == 'new']
        assert any(j not in missing[r] for _, r, j in old)  # Proposed cover.
        if not new:
            assert {d[1] for d in old} == set(R) and len({d[2] for d in old}) == 1
            return 1, 0
        assert len(new) == 1 and len(old) == 2
        _, r, j, k = new[0]
        assert set(old) == {('old', r, j), ('old', r, k)}
        root, = [v for v in vertices if v[0] == r]
        ends = [v for v in vertices if v != root]
        assert len(ends) == 2 and all(v[2] == root[3] for v in ends)
        left, = [v for v in ends if desc(root, v)[2] == j]
        right, = [v for v in ends if desc(root, v)[2] == k]
        # For each matched label pair, use the root coordinate as a cyclic shift.
        return 0, int(A[j] == k and (left[3] + root[2]) % t == right[3])

    counts = Counter()
    for x in reps:
        assert len(nbr[x]) == 112 * t
        for y, d in nbr[x].items():
            common = set(nbr[x]) & set(incident(y))
            triples = [classify(x, y, z) for z in common]
            old_count = sum(z[0] for z in triples)
            global_count = sum(z[1] for z in triples)
            assert old_count == int(d[0] == 'old')
            assert global_count <= 1
            if d[0] == 'old':
                assert global_count == 1
            assert len(common) == (1 + 5 * t if d[0] == 'old' else t)
            counts['directions'] += 1
            counts['triangle_arcs'] += len(common)
            counts['old_arcs'] += old_count
            counts['opt_arcs'] += global_count
            counts['cover_arcs'] += int(d[0] == 'old' and d[2] not in missing[d[1]])

    M = counts['old_arcs'] * P // 6
    nu = counts['opt_arcs'] * P // 6
    tau = counts['cover_arcs'] * P // 2
    assert M == 16 * P * t**3 and 2 * nu == 3 * M and 16 * tau == 33 * M
    assert counts['triangle_arcs'] * P == 6 * (M + 3 * P * 40 * t**4)
    print(f"t={t} vertices={P * len(reps)} edges={counts['directions']*P//2} "
          f"triangles={counts['triangle_arcs']*P//6} M={M} nu={nu} tau={tau} tau-2M={tau-2*M}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for these checks.')
    check_labels()
    for multiplicity in [1, 2, 3]:
        check(multiplicity)
