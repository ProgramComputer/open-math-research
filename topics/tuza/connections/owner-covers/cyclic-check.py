"""Tests of the cyclic release and Hall count. Python 3.10+, standard library."""

from collections import Counter
from itertools import combinations, product


def edge(i, j):
    assert i != j
    return tuple(sorted((i, j)))


def triangle(i, j, k):
    return frozenset([edge(i, j), edge(i, k), edge(j, k)])


def triangles(graph):
    nbrs = {}
    for i, j in graph:
        nbrs.setdefault(i, set()).add(j)
        nbrs.setdefault(j, set()).add(i)
    return {triangle(i, j, k) for i, j in graph for k in nbrs[i] & nbrs[j] if j < k}


def roots(prime):
    r = prime
    line = r**2
    graph = {edge(x * r + ((a * x + b) % r), line + a * r + b)
             for a, b, x in product(range(r), repeat=3)}
    base = sorted(graph)
    packed = set()
    nbrs = {}
    for p, q in base:
        nbrs.setdefault(p, set()).add(q)
        nbrs.setdefault(q, set()).add(p)
    assert all(len(s) == r for s in nbrs.values())
    for i, (p, q) in enumerate(base):
        apex = 2 * line + i
        face = triangle(p, q, apex)
        assert not packed & face
        packed.update(face)
        graph.update(edge(apex, x) for x in {p, q} | nbrs[p] | nbrs[q])
    faces = triangles(graph)
    assert all(len(f & packed) >= 2 for f in faces)
    bases = set(base)
    loads, row, anchor = Counter(), Counter(), Counter()
    for f in faces:
        b, = f & bases
        if f <= packed:
            continue
        t, = (f & packed) - bases
        a, = f - packed
        loads[t] += 1
        row[b] += 1
        anchor[a] += 1
    assert len(row) == len(base) and len(loads) == 2 * len(base)
    assert set(loads.values()) == {r - 1}
    assert set(row.values()) == {2 * (r - 1)}
    assert set(anchor.values()) == {1}
    print("prime", r, "owners", len(base), "triangles", len(faces),
          "options", min(row.values()), "load", max(loads.values()))


def match(rows):
    taken = {}

    def extend(i, tried):
        for t in rows[i]:
            if t in tried:
                continue
            tried.add(t)
            if t not in taken or extend(taken[t], tried):
                taken[t] = i
                return True
        return False

    return all(extend(i, set()) for i in range(len(rows)))


def incidences():
    # 3 or 4 rows, d = 3. After any one target loss at each row,
    # remove another one occurrence. Anchor effects can do no worse.
    for size, cols in [(3, 5), (4, 6)]:
        before = after = 0
        options = list(combinations(range(cols), 3))
        for rows in product(options, repeat=size):
            if max(Counter(t for row in rows for t in row).values()) > 2:
                continue
            before += 1
            # The additional occurrence loss can always be taken to be
            # distinct from the first loss in that row.
            for single in range(size):
                for choices in product(range(3), repeat=size):
                    final = [tuple(t for j, t in enumerate(row)
                                   if (j == selected) == (i == single))
                             for i, (row, selected) in enumerate(zip(rows, choices))]
                    assert match(final)
                    after += 1
        print("incidences", size, cols, "load-feasible", before,
              "after losses", after)


def walks():
    # All functional walks on n rows into n internal owners or two external
    # targets. This includes more internal patterns than a matching can supply.
    for size in range(1, 6):
        count = 0
        for target in product(range(size + 2), repeat=size):
            if any(t == i for i, t in enumerate(target)):
                continue
            for requests in range(1, 1 << size):
                active = {i for i in range(size) if requests >> i & 1}
                while True:
                    updated = active | {target[i] for i in active if target[i] < size}
                    if updated == active:
                        break
                    active = updated
                assert sum(target[i] >= size for i in active) <= requests.bit_count()
                count += 1
        print("closure size", size, "tests", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for p in (3, 5, 7, 11):
        roots(p)
    incidences()
    walks()
