"""Independent two-target tests for fund.md and a boundary example for shared.md.

Use Python 3.10 or newer. Only the rank routine from the earlier independent
audit is reused. No proposed graph or cover constructor is imported.
"""
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit import rank

if not __debug__:
    raise SystemExit("Enable assertions.")


def e(*vs):
    return tuple(sorted(vs))


def edges(t):
    return set(combinations(t, 2))


def faces(g):
    vertices = sorted(set().union(*g))
    return {(a, b, c): edges((a, b, c))
            for a, b in g for c in vertices
            if b < c and (a, c) in g and (b, c) in g}


def exact(g, matching, heads, owners):
    spokes = {e(a, "x") for a in heads}
    assert len(set().union(*matching)) == 2 * len(matching)
    fixed = set().union(*map(edges, owners))
    assert fixed <= g - matching and len(fixed) == 3 * len(owners)
    counts = [rank(faces(t)) for t in (g, g - matching, (g - matching) | spokes)]
    assert counts == [len(owners)] * 3
    return faces(g | spokes)


def expanding(vertices, labels):
    vertices = set(vertices)
    for k in range(1, len(vertices) + 1):
        for parts in combinations(sorted(vertices), k):
            chosen = set(parts)
            if any(set(edge) <= chosen for edge in labels):
                continue
            neighbors = set().union(*(l for l in labels if set(l) & chosen)) - chosen
            if len(neighbors) <= k:
                return False
    return True


def test(kind):
    common = kind == "common"
    owners, matching, ordinary, rows = set(), set(), set(), {}

    def cycle(row, columns, tips=None):
        places = tips or [row.upper() + str(j) for j in range(len(columns))]
        for col, t in zip(columns, places):
            owners.add(e(row, col, t))
        ordinary.update(e(u, v) for u, v in zip(places, places[1:] + places[:1]))
        rows[row] = places
        return places

    initial = set()

    def live(row, partner, col):
        cols = [col] + [row + "q" + str(i) for i in range(4)]
        t, u = cycle(row, cols), cycle(partner, cols)
        matching.update({e(t[j], u[j]) for j in (0, 1)})
        initial.update((row, partner))

    if common:
        live("c", "g", "s")
    for i in "01":
        a, c, s = "a"+i, "c"+i, "s"+i
        if common:
            c, s = "c", "s"
        live(a, "d"+i, s)
        if kind == "both" or (kind in ("joint", "chord") and i == "0"):
            live(c, "g"+i, s)
        t, u = "T"+i, "U"+i
        owners.add(e(a, c, t))
        matching.add(e(t, u))
        cycle("z"+i, [c] + ["v"+i+str(j) for j in range(4)],
              [u] + ["V"+i+str(j) for j in range(4)])
        if common:
            cycle("y"+i, [s] + ["w"+i+str(j) for j in range(4)],
                  [t] + ["W"+i+str(j) for j in range(4)])
    if kind == "chord":
        for y, cols in [("y", ["s0","m","n","s1","o","p","r"]),
                        ("z", ["i","j","k","l","v","w","u"])]:
            v = y.upper()
            cycle(y, cols, ["T0", v+"1", v+"2", "T1", v+"4", v+"5", v+"6"])
        ordinary.add(e("T0", "T1"))
    elif not common:
        cycle("y", ["s0","s1","m","n","o"], ["T0","T1","Y2","Y3","Y4"])

    g = set().union(*map(edges, owners)) | ordinary | matching
    heads = {u for u in set().union(*g) if u.islower()}
    q = len(owners)
    full = exact(g, matching, heads, owners)
    old = faces(g)
    contacts = {tri for tri in old if len(heads.intersection(tri)) == 1}
    support = {e(row, t, u) for row, places in rows.items()
               for t, u in zip(places, places[1:] + places[:1])}
    assert len({tri[:2] for tri in support}) == len(support)
    for row, places in rows.items():
        assert expanding(places, {tri[:2] for tri in support if row in tri})
    active = {e(row, z) for row, places in rows.items() for z in places}
    assert all(len(active & edges(t)) <= 1 for t in owners)
    extra = {e(r, "T0", "T1") for r in "yz"} if kind == "chord" else set()
    assert {t for t in contacts if t[:2] in ordinary} == support | extra
    des = contacts - support - extra
    assert {t[:2] for t in des} == matching and len(des) == len(matching)
    taken = set().union(*map(edges, des))
    assert not active & taken
    blocked = {t for t in owners if edges(t) & taken}
    D = len(blocked) - len(des)
    acts = {t for t in owners if active & edges(t)}
    assert owners - acts == {e("a"+i, "c" if common else "c"+i, "T"+i) for i in "01"}
    alts = {t for t in old.keys() - owners if len(heads.intersection(t)) == 2}
    steps, pending, receiver = set(), set(), set()
    for i in "01":
        a, c, s, t = "a"+i, ("c" if common else "c"+i), ("s" if common else "s"+i), "T"+i
        steps.add(e(a, s, t))
        if c in initial:
            pending.add(e(c, s, t))
        receiver.add(e(t, s if c in initial else a))
    assert alts == steps | pending
    displaced = {t for t in owners if t[0] in ("T0","T1") and t[1].startswith("s")}
    assert len(displaced) == 2
    # No temporary entry meets a permanent entry. Exactly one new edge
    # appears between the two temporary entries, except in the common case.
    L = set().union(*(edges(t) & active for t in blocked))
    temp = L | set().union(*(edges(t) & active for t in displaced))
    listed = lambda legs: {t for t in support | extra if edges(t) & active <= legs}
    assert listed(L) == {e(r, *rows[r][:2]) for r in initial}
    rise = set() if common else {e("y", "T0", "T1")}
    assert listed(temp) == listed(L) | rise
    row_matching = listed(temp)
    assert len(set().union(*map(edges, row_matching))) == 3 * len(row_matching)
    k = len(initial) + len(rise)
    m = len(row_matching)
    assert k == m

    bases = {t[1:] for t in owners}
    allowed = set().union(*(edges(t) & active for t in owners - blocked))
    base = bases | matching | (allowed - temp) | {e(t[2], t[0]) for t in row_matching}
    assert all(f & base for f in full.values())
    active_rows = initial | (set() if common else {"y"})
    dropped = {t[1:] for t in blocked & acts if (edges(t) & active).pop()[1] in initial}
    dropped -= {t[1:] for t in steps}
    if not common:
        dropped |= {t[1:] for t in displaced}
    live_legs = {v for v in L if v[1] in active_rows}
    spoke = (bases - dropped) | matching | allowed | live_legs | {e("x", h) for h in active_rows}
    if not common:
        spoke |= receiver
    missing = {t for t, face in full.items() if not face & spoke}
    assert missing == (pending if common else set())
    J = set(dropped)
    if common:
        J |= {t[1:] for t in steps | (owners - acts)}
        assert set(faces(J)) == {e("a"+i, "c", "s") for i in "01"}
        spoke.add(e("c","s"))
    else:
        assert not faces(J)
    assert all(f & spoke for f in full.values())
    compare = (owners - blocked) | des | row_matching
    if not common:
        compare = (compare - displaced) | steps
    assert len(compare) == q - D + m
    assert not J & set().union(*map(edges, compare))
    augmented = compare | ({e("a0", "c", "s")} if common else set())
    assert augmented <= old.keys()
    assert len(set().union(*map(edges, augmented))) == 3 * len(augmented)
    assert len(base) + len(spoke) <= 4*q - 2*D + 2*m + int(common) <= 4*q - int(common)
    print(kind, q, D, k, m, len(base), len(spoke), len(compare), len(faces(J)))


def boundary():
    # Two edge-disjoint pentagons can fail strict expansion.
    cycles = ["UXVZY", "UPVQR"]
    labels = {e(a,b) for w in cycles for a,b in zip(w,w[1:]+w[:1])}
    tips = sorted(set("".join(cycles)))
    owners = {e("a", h, t) for h,t in zip("bcdefghi", tips)}
    heads = set("abcdefghi")
    assert len(labels) == 10 and not expanding(tips, labels)
    I = set("XYPR")
    assert not any(set(l)<=I for l in labels)
    assert len(set().union(*(l for l in labels if set(l)&I))-I) == len(I)
    exact(set().union(*map(edges, owners)) | labels, set(), heads, owners)
    print("two pentagons", len(owners), len(labels), len(I))
    # Full expansion and a non-idle receiver with active rows a and c.
    owners = {e("a", h, t) for h,t in zip("cbdef", "TRSJK")}
    owners |= {e("c",h,t) for h,t in zip("ghijl", "PLQWY")}
    labels = {e(a,b) for w in ["TRSJK","PLQWY"] for a,b in zip(w,w[1:]+w[:1])}
    g = set().union(*map(edges, owners)) | labels
    heads = {h for h in set().union(*g) if h.islower()}
    exact(g, set(), heads, owners)
    assert e("a","c","T") in owners and e("a","R","T") in faces(g)
    assert not any(e("T",h) in g for h in "ghijl")
    print("non-idle receiver", len(owners))


for name in ["both", "joint", "provisional", "chord", "common"]:
    test(name)
boundary()
