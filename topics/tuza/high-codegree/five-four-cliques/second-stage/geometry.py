from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json, sys
from pathlib import Path

P4 = tuple(combinations(range(4), 2))
P3 = tuple(combinations(range(3), 2))
E11 = tuple(combinations(range(11), 2))
# x,y,z,C1,C2,O1,O2,p1,p2,q1,q2
anchor = ((3, 4, 5, 6, 7, 8), (3, 4, 5, 6, 9, 10), (3, 4, 7, 8, 9, 10))


def edge(a, b):
    return tuple(sorted((a, b)))


@cache
def wing(m, inside):
    return min(
        sum(m[t] << (6 * i) for i, t in enumerate(v))
        | sum(
            1 << (18 + j) for j, (a, b) in enumerate(P3) if edge(v[a], v[b]) in inside
        )
        for v in permutations(range(3))
    )


@cache
def projection(s, z, permC, permO, reverse):
    m, *r = s
    pair = tuple(j for j in range(5) if r[z] >> j & 1)
    if len(pair) != 2:
        return
    if reverse:
        pair = pair[::-1]
    other = tuple(j for j in range(5) if j not in pair)
    inside = {e for j, e in enumerate(combinations(range(5), 2)) if m >> j & 1}
    anc = permC + permO
    contact = tuple(
        sum(1 << k for k, i in enumerate(anc) if r[i] >> a & 1) for a in pair
    )
    ints = edge(*pair) in inside
    masks = tuple(
        sum(1 << k for k, i in enumerate(anc) if r[i] >> t & 1)
        + sum(1 << (4 + k) for k, a in enumerate(pair) if edge(t, a) in inside)
        for t in other
    )
    sub = tuple((a, b) for a, b in P3 if edge(other[a], other[b]) in inside)
    return (contact, ints), wing(masks, sub)


def core(L, R, cross):
    e = {(0, 1)} | {(u, v) for u in (0, 1) for v in range(2, 7)}
    e.update(edge(u, v) for u in (3, 4) for v in (2, 5, 6))
    for c, (contact, internal) in enumerate((L, R)):
        a = 7 + 2 * c
        e.update((c, j) for j in (a, a + 1))
        e.update((2, j) for j in (a, a + 1))
        for t, m in enumerate(contact):
            e.update((j + 3, t + a) for j in range(4) if m >> j & 1)
        if internal:
            e.add((a, a + 1))
    e.update(
        (7 + i, 9 + j) for i in range(2) for j in range(2) if cross >> (2 * i + j) & 1
    )
    return e


def over_book_bound(edges):
    neighbors = [set() for _ in range(11)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return any(len(neighbors[u] & neighbors[v]) > 5 for u, v in edges)


def build(original, remaining, directory):
    occ = []
    for i in sorted(remaining):
        rs = original[i]
        for z in range(3):
            opts = []
            for pc, po, u, v in product(
                permutations((3, 4)),
                permutations([t for t in range(3) if t != z]),
                range(2),
                range(2),
            ):
                A = projection(tuple(rs[0]), z, pc, po, u)
                B = projection(tuple(rs[1]), z, pc, po, v)
                if not A or not B:
                    continue
                opts.extend(((A, B), (B, A)))
            if not opts:
                continue
            (L, a), (R, b) = min(
                opts, key=lambda q: (q[0][0], q[1][0], q[0][1], q[1][1])
            )
            occ.append([i, z, L, R, a, b])
    all_cores = {}
    rows = []
    counts = Counter()
    for i, z, L, R, a, b in occ:
        for cross in range(16):
            e = core(L, R, cross)
            m = sum(1 << j for j, c in enumerate(E11) if c in e)
            if over_book_bound(e):
                counts["book"] += 1
                continue
            counts["admitted"] += 1
            if m not in all_cores:
                all_cores[m] = len(all_cores)
            rows.append((i, z, cross, all_cores[m], a, b))
    print(
        "candidate pairs",
        len(remaining),
        "saturated rootings",
        len(occ),
        "strata",
        counts,
        "core graphs",
        len(all_cores),
        "distinct endpoint joins",
        len({r[3:] for r in rows}),
        flush=True,
    )
    print("core edges", Counter(m.bit_count() for m in all_cores))
    (directory / "cores.txt").write_text("".join(str(m) + "\n" for m in all_cores))
    (directory / "cases.txt").write_text(
        "".join(" ".join(map(str, r)) + "\n" for r in rows)
    )
    if (len(remaining), len(occ), len(all_cores), len(rows), counts["book"]) != (
        186,
        544,
        1040,
        8676,
        28,
    ):
        raise ValueError("Second-stage domain differs")
    if {r[0] for r in occ} != set(remaining):
        raise ValueError("Some residual endpoint pair has no marked occurrence")
    return set(rows)
