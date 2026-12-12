"""Reconstruct the root orientations, validate the nine-vertex witnesses and price the three links."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import argparse, gzip, json, sys

HERE = Path(__file__).resolve().parent
FIVE = tuple(combinations(range(5), 2))
FOUR = tuple(combinations(range(4), 2))
ANCHORS = ((3, 4, 5, 6, 7), (3, 4, 5, 6, 8), (3, 4, 5, 7, 8))


def require(value, reason):
    if not value:
        raise ValueError(reason)


def bits(m):
    while m:
        x = m & -m
        yield x.bit_length() - 1
        m -= x


def edge(g, u, v):
    g[u] |= 1 << v
    g[v] |= 1 << u


def inside(g, q):
    return sum((g[x] & q).bit_count() for x in bits(q)) // 2


@cache
def site(S, c):
    g = [0] * 17
    edge(g, 0, 1)
    for t in range(2, 7):
        edge(g, 0, t)
        edge(g, 1, t)
    for i in (2, 3, 4):
        for j in (5, 6):
            edge(g, i, j)
    off = 7 + 5 * c
    for k, (a, b) in enumerate(FIVE):
        if S[0] >> k & 1:
            edge(g, off + a, off + b)
    for t, inc in enumerate(S[1:], 2):
        for j in bits(inc):
            edge(g, t, off + j)
    for i in range(off, off + 5):
        if g[i]:
            edge(g, c, i)
    extra = any(inside(g, g[c] & g[u]) == 6 for u in bits(g[c] & ~(1 << (1 - c))))
    return g, g[c].bit_count(), extra


def induced_edges(G, V):
    return {(a, b) for a, b in combinations(range(len(V)), 2) if G[V[a]] >> V[b] & 1}


def wing_code(g, core, c):
    x = core[c]
    private = sorted(set(bits(g[x])) - set(core))
    require(len(private) == 4, "incorrect endpoint degree")
    anchors = tuple(core[a] for a in ANCHORS[c])
    q = []
    for vs in permutations(private):
        val = 0
        for i, w in enumerate(vs):
            # The actual center has seven neighbors on the core. Among these
            # a private vertex of this root can touch only the five anchors.
            require(
                not set(bits(g[w])).intersection(set(core[:3]) - {x}),
                "private vertex sees two centers",
            )
            val |= sum((g[w] >> a & 1) << (5 * i + j) for j, a in enumerate(anchors))
        val |= sum((g[vs[a]] >> vs[b] & 1) << (20 + h) for h, (a, b) in enumerate(FOUR))
        q.append(val)
    return min(q)


def core_edges(r, o):
    e = {(0, 1)} | {(c, t) for c in (0, 1) for t in range(2, 7)}
    e.update(tuple(sorted((c, a))) for c in (2, 6) for a in (3, 4, 5))
    e.update(((0, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 8)))
    if r:
        e.add((7, 8))
    if o & 1:
        e.add((6, 7))
    if o & 2:
        e.add((6, 8))
    return e


def inspect_geometry(g):
    roots = {}
    for z in bits(g[0] & g[1]):
        common = g[0] & g[1] & g[z]
        if common.bit_count() != 3 or inside(g, common):
            continue
        left = g[z] & g[0] & ~(common | 2)
        right = g[z] & g[1] & ~(common | 1)
        if left.bit_count() != 1 or right.bit_count() != 1:
            continue
        p, q = next(bits(left)), next(bits(right))
        p0, q0 = g[p] & common, g[q] & common
        if sorted((p0.bit_count(), q0.bit_count())) != [0, 2]:
            continue
        x, y = 0, 1
        if p0:
            p, q = q, p
            x, y = 1, 0
            q0 = p0
        ds = tuple(bits(q0))
        remainder = next(bits(common ^ q0))
        other = next(bits((g[0] & g[1]) & ~(common | (1 << z))))
        roots[z] = [
            (x, y, z, *order, remainder, other, p, q) for order in permutations(ds)
        ]
    return roots


def known_reduction(G, P, X):
    selected = set(map(tuple, X))
    used = set()
    require(P and len(X) == len(selected) <= 2 * len(P), "invalid predecessor budget")
    require(all(G[a] >> b & 1 for a, b in selected), "selected nonedge")
    for t in P:
        es = set(combinations(sorted(t), 2))
        require(
            len(t) == len(set(t)) == len(es) == 3
            and all(G[a] >> b & 1 for a, b in es)
            and not es & used,
            "predecessor packing",
        )
        used |= es
    for a, b in used - selected:
        require(a in (0, 1), "unsafe earlier mark")
        for v in bits(G[a] & G[b]):
            require(
                selected.intersection(combinations(sorted((a, b, v)), 2)),
                "uncovered old triangle",
            )


def select(pairs, high):
    dictionary = json.loads(
        (high / "tight-page-expansion/review/signatures.json").read_text()
    )
    require(
        len(dictionary) == 92
        and dictionary[85] == [3, [[1, [0, [0, 0, 0]]], [1, [0, [0, 1, 1]]]]],
        "public signature 85",
    )
    candidates = {}
    rooted = {}
    hist = Counter()
    for i, pair in enumerate(pairs):
        a, b = (site(tuple(s), c) for c, s in enumerate(pair))
        if a[1] != 11 or b[1] != 11:
            continue
        g = tuple(map(int.__or__, a[0], b[0]))
        roles = inspect_geometry(g)
        if not roles:
            continue
        hist["raw"] += 1
        if a[2] or b[2]:
            hist["other tight"] += 1
            continue
        candidates[i] = g, roles
    halls = high / "four-clique-diamonds/certificates/tight-exclusions.json"
    old = high / "tight-page-expansion/two-paths/data/reductions.jsonl.gz"
    past = json.loads(halls.read_text())
    with gzip.open(old, "rt") as f:
        for line in f:
            r = json.loads(line)
            if r[0] in candidates:
                past.append(r)
    for i, p, P, X in past:
        if i not in candidates:
            continue
        require(list(map(list, pairs[i])) == p, "predecessor key")
        known_reduction(candidates[i][0], P, X)
        del candidates[i]
        hist["two-center literal"] += 1
    for i, (g, roles) in candidates.items():
        for z, options in roles.items():
            choices = [
                ((wing_code(g, core, 0), wing_code(g, core, 1)), core)
                for core in options
            ]
            (a, b), v = min(choices)
            o = (g[v[6]] >> v[7] & 1) + 2 * (g[v[6]] >> v[8] & 1)
            require(induced_edges(g, v) == core_edges(0, o), "normalized core mismatch")
            rooted[i, z] = (a, b, o)
    require(
        len(pairs) == 100119 and len(candidates) == 482 and len(rooted) == 515,
        "85 domain",
    )
    print(
        "selection",
        dict(hist),
        "retained pairs",
        len(candidates),
        "roots",
        len(rooted),
        "other-page masks",
        dict(sorted(Counter(o for a, b, o in rooted.values()).items())),
        flush=True,
    )
    return rooted


def audit_template(core, P, X):
    es = set(map(tuple, X))
    used = set()
    require(len(es) == len(X) and es <= core, "core selection")
    for t in P:
        e = set(combinations(sorted(t), 2))
        require(
            len(t) == len(set(t)) == len(e) == 3 and e <= core and not e & used,
            "core packing",
        )
        used |= e
    require(all(a < 3 for a, b in used - es), "unselected core rim")
    for t in combinations(range(9), 3):
        e = set(combinations(t, 2))
        if t[0] < 3 and e <= core:
            require(e & es, "uncovered centered core triangle")
    out = []
    for c, aa in enumerate(ANCHORS):
        out.extend(
            [sum(((c, a) in S) << j for j, a in enumerate(aa)) for S in (used, es)]
        )
    return (*out, len(es) - 2 * len(P))


def verify(pairs, args):
    roots = select(pairs, args.high)
    inputs = []
    with gzip.open(args.data / "cores.json.gz", "rt") as f:
        cores = json.load(f)
    with gzip.open(args.data / "assignments.json.gz", "rt") as f:
        assignments = json.load(f)
    require(len(cores) == len(assignments) == 2, "cross choices")
    report = []
    for r in (0, 1):
        require(len(cores[r]) == 4, "other-page choices")
        for o in range(4):
            core = core_edges(r, o)
            z_neighbors = {u for u in range(9) if (min(u, 2), max(u, 2)) in core}
            degrees = [
                sum((min(t, a), max(t, a)) in core for t in z_neighbors)
                for a in ANCHORS[2]
            ]
            require(degrees == [3, 3, 2, 1 + r, 3 + r], "pivot degrees")
        sig = [
            [audit_template(core_edges(r, o), p, x) for p, x in group]
            for o, group in enumerate(cores[r])
        ]
        total = 0
        seen = set()
        inputs.append(f"{r} {len(roots)}")
        for i, z, entries in assignments[r]:
            key = i, z
            require(key in roots and key not in seen, "root assignment")
            seen.add(key)
            a, b, o = roots[key]
            require(
                entries
                and len(set(entries)) == len(entries)
                and min(entries) >= 0
                and max(entries) < len(sig[o]),
                "template indices",
            )
            row = [i, z, a, b, len(entries)]
            for h in entries:
                row.extend(sig[o][h])
            inputs.append(" ".join(map(str, row)))
            total += len(entries)
        require(seen == set(roots), "omitted occurrence")
        report.append(sum(map(len, sig)))
        print(
            "cross",
            r,
            "core witnesses",
            sum(map(len, sig)),
            "assignments",
            total,
            flush=True,
        )
    print("all literal core witnesses", sum(report), flush=True)
    with TemporaryDirectory() as d:
        exe = Path(d) / "price"
        run([args.cxx, "-O3", "-std=c++20", HERE / "price.cpp", "-o", exe], check=True)
        result = run(
            [exe], input="\n".join(inputs) + "\n", text=True, stdout=-1, check=True
        )
        print(result.stdout, flush=True)
        rows = [list(map(int, l.split())) for l in result.stdout.splitlines()]
        require(
            len(rows) == 2
            and [r[0] for r in rows] == [0, 1]
            and [r[3] for r in rows] == [491441, 239781]
            and [r[5] for r in rows] == [492028, 240438]
            and all(r[1] == 515 and r[4] == 0 and sum(r[6:]) == r[3] for r in rows),
            "coverage",
        )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("data", type=Path)
    ap.add_argument("--high", type=Path, required=True)
    ap.add_argument(
        "--survivors",
        type=Path,
        help="sorted 100119-row predecessor output; otherwise regenerate",
    )
    ap.add_argument("--cxx", default="c++")
    a = ap.parse_args()
    a.high = a.high.resolve()
    if a.survivors:
        verify(json.loads(a.survivors.read_text()), a)
    else:
        root = a.high / "tight-edge-matching"
        sys.path.insert(0, str(root / "review"))
        sys.path.insert(0, str(a.high / "missing-fork"))
        from catalogue import MISSING, check
        from replay import compare_sites

        with TemporaryDirectory() as tmp:
            t = Path(tmp)
            _, _, exc = compare_sites(
                a.cxx,
                t,
                "k23",
                sorted(MISSING),
                root / "certificates/core-templates.txt.gz",
            )
            check(
                t / "sites.txt", exc, None, inspect_survivors=lambda ps: verify(ps, a)
            )


if __name__ == "__main__":
    main()
