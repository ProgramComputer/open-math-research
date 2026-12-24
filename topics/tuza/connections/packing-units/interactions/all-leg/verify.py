"""Check the finite local implications used by the two-cover proof.

One word abcd means owner abc, apex a and page bcd. Edge names are
sorted. Assertions are part of the checker. No graph order bound is used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from string import ascii_letters

if not __debug__:
    raise SystemExit("Use Python without -O")

stats = Counter()


def edge(a, b):
    assert a != b
    return a + b if a < b else b + a


def boundary(tri):
    return frozenset(edge(u, v) for u, v in combinations(tri, 2))


@lru_cache(None)
def hinge(p):
    return edge(p[0], p[3])


@lru_cache(None)
def legs(p):
    return frozenset((edge(p[0], p[1]), edge(p[0], p[2])))


@lru_cache(None)
def packed(p):
    return boundary(p[:3])


@lru_cache(None)
def red(p):
    return frozenset((edge(p[1], p[3]), edge(p[2], p[3])))


@lru_cache(maxsize=10000)
def improves(edges, target):
    """Any pruning needs a witness. Recheck each returned packing directly."""
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    faces = [boundary(a + b + c) for a, b in sorted(edges)
             for c in sorted(adj[a] & adj[b]) if b < c]
    if len(edges) < 3 * target:
        return False
    masks = {e: 0 for e in edges}
    for i, face in enumerate(faces):
        for e in face:
            masks[e] |= 1 << i
    full = (1 << len(faces)) - 1
    link = [full ^ (masks[a] | masks[b] | masks[c]) for a, b, c in faces]

    def seek(choices, need):
        if not need:
            return []
        if choices.bit_count() < need:
            return None
        # A coloring of the graph whose edges mean compatibility.
        # This is only a search optimization. Missing a packing is safe.
        left, order, colors = choices, [], []
        color = 0
        while left:
            color += 1
            group = left
            while group:
                i = (group & -group).bit_length() - 1
                order.append(i)
                colors.append(color)
                left ^= 1 << i
                group &= left & ~link[i]
        while order:
            if colors.pop() < need:
                return None
            i = order.pop()
            options = seek(choices & link[i], need - 1)
            if options is not None:
                return options + [i]
            choices ^= 1 << i
        return None

    picked = seek(full, target)
    if picked is None:
        return False
    used = set()
    assert len(picked) == target
    for i in picked:
        f = faces[i]
        assert len(f) == 3 and f == boundary(set("".join(f)))
        assert f <= edges and not (used & f)
        used.update(f)
    stats["verified augmentations"] += 1
    return True


def valid(P, R):
    """Only necessary restrictions, also for initial segments of a configuration."""
    stats["trials"] += 1
    B, L, H = set(), set(), set()
    R = set(R)
    for p in P:
        assert len(set(p)) == 4
        if B & packed(p):
            return False
        B.update(packed(p))
        L.update(legs(p))
        R.update(red(p))
        H.add(hinge(p))
    if R & (B | H) or H & (B - L):
        return False
    nbr = {x: set() for x in "".join(P) + "".join(R)}
    for a, b in R:
        nbr[a].add(b)
        nbr[b].add(a)
    if any(nbr[a] & nbr[b] for a, b in R | L | H):
        return False
    return not improves(frozenset(B | R), len(P) + 1)


def labels(P, R, extra=""):
    names = set("".join(P) + "".join(R) + extra)
    return sorted(names | {next(x for x in ascii_letters if x not in names)})


def owner(P, h):
    return next((q for q in P if h in legs(q)), None)


def add(P, R, h, tail=None, tip=None):
    """Complete a required leg. Its already assigned owner must be reused."""
    old = owner(P, h)
    if old:
        if tail in (None, old[0]) and tip in (None, old[3]):
            yield P, old
        return
    for a, b in (h, h[::-1]):
        if tail not in (None, a):
            continue
        for c in labels(P, R, h + (tip or "")):
            if c in h:
                continue
            for d in ([tip] if tip else labels(P, R, h + c)):
                if d in h + c:
                    continue
                p = a + b + c + d
                if valid(P + (p,), R):
                    yield P + (p,), p


def complete(P, R, edges):
    if not edges:
        yield P
        return
    for Q, _ in add(P, R, edges[0]):
        yield from complete(Q, R, edges[1:])


def layer(P, R):
    yield from complete(P, R, [hinge(q) for q in P])


def mate(P, p):
    q = owner(P, hinge(p))
    return q if q and hinge(q) in legs(p) else None


def compulsory(P):
    # Unassigned targets are deliberately not treated as nonreciprocal.
    return {hinge(q) for q in P if owner(P, hinge(q)) and not mate(P, q)}


def fringe(P, p):
    h, = legs(p) - {hinge(mate(P, p))}
    return h


def other(h, x):
    assert x in h
    return h.replace(x, "")


def fourth(P, p):
    q = mate(P, p)
    return edge(other(fringe(P, p), p[0]), other(fringe(P, q), p[0]))


def dead(P, R, p):
    h = fourth(P, p)
    return not valid(P, R | {h}) and not any(add(P, R, h))


def atlas():
    start = ("vztx", "szdx")
    for r in (1, 0):
        R = frozenset(["sv"] if r else [])
        for P in complete(start, R, ["vx", "sx"] if r else ["sv", "vx", "sx"]):
            if not r and P[2][0] != "s":
                continue
            if r and P[2][0] == "x" and P[3][0] != "x":
                continue
            for Q in layer(P, R):
                yield Q, R


def rows():
    names = Path(__file__).with_name("atlas.txt").read_text().splitlines()
    found = list(atlas())
    assert names == [" ".join([str(int(bool(R))), *P]) for P, R in found]
    assert len(found) == 40
    return dict(enumerate(found, 1))


TRI = boundary("vsz")


def mandates(P, R, p, protected):
    """The side p is mandated by a contact on its fringe as connector.

    For p = s:va[b] the mate is E = s:xb[a]. Require two legs at
    the same head, with tails s,v and common tip x.
    """
    s = p[0]
    h = fringe(P, p)
    v = other(h, s)
    x = other(fringe(P, mate(P, p)), s)
    for j in labels(P, R):
        if j in p or j == x:
            continue
        T = boundary(s + v + j)
        for Q, _ in add(P, R, edge(v, j), v, x):
            for U, _ in add(Q, R, edge(s, j), s, x):
                for B in complete(U, R, [edge(v, x)]):
                    if not (compulsory(B) & (protected | T)):
                        yield B, R, T


def possible(P, R, p, protected):
    """Overapproximate switches to both legs of p. The fourth is dead."""
    for Q, Y, T in mandates(P, R, p, protected):
        yield Q, Y, protected | T, ("mandate", None)
    s, x = p[0], p[3]
    z = other(fringe(P, p), s)
    for v in labels(P, R):
        if v in {s, z, x, mate(P, p)[3]}:
            continue
        T = boundary(s + v + z)
        keep = protected | T
        if compulsory(P) & keep:
            continue
        for Q, partner in add(P, R, edge(v, z), v, x):
            for A in complete(Q, R, [hinge(partner)]):
                if compulsory(A) & keep:
                    continue
                h = edge(s, v)
                if valid(A, R | {h}):
                    yield A, R | {h}, keep, ("red", h)
                for U, F in add(A, R, h):
                    if compulsory(U) & keep:
                        continue
                    tag = ("out" if F[0] == s else "in", h)
                    for V in complete(U, R, [hinge(F)]):
                        if eligible(V, R, keep, [tag]):
                            yield V, R, keep, tag


def central(P, h):
    p = owner(P, h)
    return bool(p and mate(P, p) and h == hinge(mate(P, p)))


def is_special(P, tag):
    direction, h = tag
    if direction != "out":
        return False
    p = owner(P, h)
    return bool(mate(P, p) and h == fringe(P, p))


def eligible(P, R, keep, tags):
    """A request with a central connector needs a mandate dropping it."""
    if compulsory(P) & keep:
        return False
    for _, h in tags:
        if h is not None and central(P, h):
            dropped = mate(P, owner(P, h))
            if not any(mandates(P, R, dropped, keep)):
                return False
    return True


def switch_sets(P, R, dropped, keep=TRI, tags=()):
    if not dropped:
        yield P, R, keep, tags
        return
    q = mate(P, owner(P, dropped[0]))
    for U, Y, T, tag in possible(P, R, q, keep):
        yield from switch_sets(U, Y, dropped[1:], T, tags + (tag,))


def released(P, R, edges):
    """Test each required release, preserving all earlier relevant contacts."""
    for Q, Y, keep, tags in switch_sets(P, R, edges):
        if eligible(Q, Y, keep, tags):
            yield Q, Y, keep, tags


def check_dropped_heads(i, P, R):
    heads = [h for h in ("vz", "sz") if central(P, h)]
    if not heads:
        return
    for U, Y, keep, tags in released(P, R, heads):
        # Complete the mates of new targets, as well as any previously
        # pending hinges. The overlap in row 36 dies here.
        for V in layer(U, Y):
            if not eligible(V, Y, keep, tags):
                continue
            assert i == 22, (i, P, V, Y, tags)
            assert tags[0][0] == "in" and is_special(V, tags[1])
            stats["opposite cover indices"] += 1


def funds(i, P, R):
    """The main O or I and any secondary owner in the accounting table."""
    A, C = P[:2]
    if i == 6:
        return [A, C]
    if i in {1, 2, 8, 9, 10, 11, 12}:
        return [A, P[3]] if i == 2 else [A]
    if i in {3, 13, 14, 15, 16, 17, 18, 19}:
        return [C]
    if i in {29, 30}:
        return [C, P[3]]
    if i == 32:
        return [C, P[2]]
    return []


def verify_funds(i, P, R):
    for p in funds(i, P, R):
        h = hinge(p)
        assert not mate(P, p) and central(P, h)
        q = owner(P, h)
        assert dead(P, R, q)
        for U, Y, keep, tags in released(P, R, [h]):
            for V in layer(U, Y):
                assert not eligible(V, Y, keep, tags), (i, p, U, V, tags)
        stats["funding owners"] += 1


def check(i, P, R):
    assert not (compulsory(P) & TRI)
    for p in P[:2]:
        if mate(P, p):
            assert dead(P, R, p)
            stats["paired heads"] += 1
    if i in {7, 20}:
        p = P[2]
        assert fringe(P, p) == "sv"
        assert not any(possible(P, R, mate(P, p), TRI))
        stats["mandatory"] += 1
    if i in {27, 28, 33, 34}:
        assert central(P, "sv") and dead(P, R, P[2])
        assert not any(possible(P, R, mate(P, P[2]), TRI))
        stats["fixed connectors"] += 1
    if i == 9:
        # A request on the other side cannot have an inward connector.
        p = mate(P, P[1])
        for U, Y, keep, tag in possible(P, R, p, TRI):
            assert tag[0] != "in", (P, U, tag)
            stats["opposite side tests"] += 1
    check_dropped_heads(i, P, R)
    if 29 <= i <= 32:
        configs = list(layer(P, R))
        extra = {29: ["btix"], 30: ["xaib"], 31: [], 32: ["scib"]}
        assert configs == [P + (u,) for u in extra[i]]
        print("further closure at row", i, extra[i])
        for U in configs:
            verify_funds(i, U, R)
    else:
        verify_funds(i, P, R)


if __name__ == "__main__":
    for i, (P, R) in rows().items():
        check(i, P, R)
    expected = {"paired heads": 38, "mandatory": 2, "opposite side tests": 6,
                "fixed connectors": 4, "opposite cover indices": 18, "funding owners": 24}
    print("40 local rows")
    for key, n in expected.items():
        assert stats[key] == n, (key, stats[key])
        print(key, n)
    print("PASS")
